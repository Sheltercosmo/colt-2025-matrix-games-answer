"""Validate and replay the noisy matrix-game proofs with the pinned Lean 4 kernel."""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parent
PROJECT = ROOT / "proofs" / "matrix-games"
EVIDENCE = ROOT / "verification" / "matrix-games"
PUBLIC_IMPORT = "MatrixGames.EquilibriumCertificates"
PAPER = ROOT / "paper" / "equilibrium-certificates-and-the-price-of-confidence.tex"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def imports(path):
    return re.findall(r"^import\s+([\w.]+)\s*(?:--.*)?$", path.read_text(encoding="utf-8-sig"), re.M)


def verify_sources():
    manifest = json.loads((ROOT / "verification/source-checksums.json").read_text("utf-8"))
    for relative, expected in manifest.items():
        path = ROOT / relative
        require(path.is_file() and hashlib.sha256(path.read_bytes()).hexdigest() == expected,
                f"Source digest mismatch: {relative}")
    paths = {}
    for folder in ["MatrixGames", "Extensions"]:
        for path in (PROJECT / folder).rglob("*.lean"):
            relative = path.relative_to(PROJECT if folder == "MatrixGames" else path.parent)
            name = ".".join(relative.with_suffix("").parts)
            require(name not in paths, f"Duplicate module: {name}")
            paths[name] = path
    sources = set()
    external = set()
    pending = [PUBLIC_IMPORT]
    while pending:
        name = pending.pop()
        if name not in paths:
            external.add(name)
        elif name not in sources:
            sources.add(name)
            pending.extend(imports(paths[name]))
    require(sources == set(paths), "Unreachable local Lean modules")
    for filename, names in [("theorem-modules.txt", sources), ("external-imports.txt", external)]:
        require((PROJECT / filename).read_text().splitlines() == sorted(names),
                f"Import inventory mismatch: {filename}")
    print(f"Checked {len(manifest)} source digests and the import closure of {len(sources)} modules.", flush=True)
    return sources


def theorem_index(path):
    with path.open(encoding="utf-8-sig", newline="") as stream:
        reader = csv.reader(stream, delimiter="\t", quoting=csv.QUOTE_NONE)
        require(next(reader) == ["module", "declaration", "proposition"], f"Invalid theorem index: {path}")
        rows = list(reader)
    require(rows and all(len(row) == 3 and all(row) for row in rows), f"Invalid theorem in {path}")
    require(len({r[1] for r in rows}) == len(rows), f"Duplicate declarations in {path}")
    return rows


def verify_manuscript(rows):
    text = re.sub(r"(?<!\\)%[^\n]*", "", PAPER.read_text(encoding="utf-8"))
    labels = re.findall(r"\\label\{([^}]+)\}", text)
    refs = set(re.findall(r"\\(?:ref|eqref|pageref)\{([^}]+)\}", text))
    require(len(labels) == len(set(labels)) and refs <= set(labels), "Missing or duplicate manuscript labels")
    bibliography = set(re.findall(r"\\bibitem\{([^}]+)\}", text))
    citations = {key.strip() for group in re.findall(r"\\cite\{([^}]+)\}", text) for key in group.split(",")}
    require(citations <= bibliography, "Missing bibliography key")
    statement = r"\\begin\{(?:theorem|lemma|corollary|proposition)\}"
    markers = re.findall(statement + r"(?:\[[^]]*\])?\s*\\label\{([^}]+)\}", text)
    require(len(markers) == len(re.findall(statement, text)), "A numbered statement has no label")
    require(r"\tag{F1}" in text, "Missing formula F1")
    public = {(mod.split(".")[-1], name.split(".")[-1]) for mod, name, _ in rows if not name.startswith("_private.")}
    with (ROOT / "review/certificate-paper-theorems.tsv").open(encoding="utf-8", newline="") as stream:
        mapping = list(csv.DictReader(stream, delimiter="\t"))
    require({r["manuscript_locator"] for r in mapping} == set(markers) | {"F1"},
            "The manuscript and the claim map disagree")
    for row in mapping:
        require((row["lean_module"], row["declaration"]) in public, f"Missing Lean declaration: {row}")
    print(f"Matched {len(markers)} numbered statements and F1 to {len(mapping)} declaration references.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-only", action="store_true", help="check digests, imports, and manuscript references")
    parser.add_argument("--fetch", action="store_true", help="fetch the official pinned mathlib cache before building")
    parser.add_argument("--lake", default="lake", help="Lake executable for the pinned Lean toolchain")
    args = parser.parse_args()
    sources = verify_sources()
    baseline = theorem_index(EVIDENCE / "theorem-statements.tsv")
    verify_manuscript(baseline)
    if args.source_only:
        return
    output = ROOT / "check-results"
    output.mkdir(exist_ok=True)
    index = output / "theorem-statements.tsv"
    env = os.environ.copy()
    lake = args.lake
    if lake != "lake":
        lake = str(Path(lake).resolve())
        env["PATH"] = str(Path(lake).parent) + os.pathsep + env.get("PATH", "")
    env["GAME_REPLAY_INPUT"] = str(PROJECT)
    env["GAME_THEOREM_INDEX"] = str(index)

    def command(logname, *arguments):
        print("lake " + " ".join(arguments), flush=True)
        path = output / logname
        with path.open("wb") as log:
            result = subprocess.run([lake, *arguments], stdout=log, stderr=subprocess.STDOUT, cwd=PROJECT, env=env)
        log = path.read_text(encoding="utf-8-sig", errors="replace")
        require(result.returncode == 0 and "PANIC at " not in log,
                f"Command failed. See {path}\n" + "\n".join(log.splitlines()[-8:]))
        return log

    version = command("version.log", "env", "lean", "--version")
    require(re.search(r"version 4\.19\.0(?![\d.])", version), "Expected Lean 4.19.0")
    if args.fetch:
        command("cache.log", "exe", "cache", "get")
    command("module-ownership.log", "env", "lean", "--run", "../../review/LakeModuleOwnership.lean")
    command("build.log", "build")
    command("rational-experiments.log", "env", "lean", "../../review/RationalExperimentExamples.lean")
    audit = command("axiom-audit.log", "env", "lean", "CertificateAxiomAudit.lean")
    require(f"Verified {len(baseline)} theorem declarations" in audit, "Axiom audit count mismatch")
    replay = command("kernel-replay.log", "env", "lean", "KernelReplay.lean")
    require(f"Kernel replay passed for {len(baseline)} theorems in {len(sources)} source modules." in replay,
            "Unexpected kernel replay count")
    require(theorem_index(index) == baseline, "The replayed propositions differ from the published index")
    print(f"Kernel replay verified all {len(baseline)} theorem declarations in {len(sources)} modules.", flush=True)


if __name__ == "__main__":
    main()
