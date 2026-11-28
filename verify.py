"""Validate and replay the noisy matrix-game proofs with the pinned Lean 4 kernel."""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
PROJECT = ROOT / "proofs" / "matrix-games"
EVIDENCE = ROOT / "verification" / "matrix-games"
PUBLIC_IMPORT = "MatrixGames.EquilibriumCertificates"
PAPER = ROOT / "paper" / "equilibrium-certificates-and-the-price-of-confidence.tex"
TECHNICAL_PAPER = ROOT / "paper" / "technical-proofs.tex"
LEAN_SOURCE_REVISION = "b78201c7c2492f8132b33028308b014ff4bce6c7"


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


def manuscript_references(path):
    text = re.sub(r"(?<!\\)%[^\n]*", "", path.read_text(encoding="utf-8"))
    labels = re.findall(r"\\label\{([^}]+)\}", text)
    refs = set(re.findall(r"\\(?:ref|eqref|pageref)\{([^}]+)\}", text))
    require(len(labels) == len(set(labels)), f"Duplicate labels in {path.name}")
    require(refs <= set(labels), f"Missing labels in {path.name}: {sorted(refs - set(labels))}")
    bibliography = set(re.findall(r"\\bibitem\{([^}]+)\}", text))
    citations = {key.strip() for group in re.findall(r"\\cite(?:\[[^\]]*\])*\{([^}]+)\}", text)
                 for key in group.split(",")}
    require(citations == bibliography,
            f"Citation and bibliography keys differ in {path.name}: {sorted(citations ^ bibliography)}")
    require(not re.search(r"colt-2025-matrix-games-answer/(?:blob|raw)/[^}]+?/paper/", text),
            f"Link to another edition of the paper in {path.name}")
    statement = r"\\begin\{(?:theorem|lemma|corollary|proposition)\}"
    markers = re.findall(statement + r"(?:\[[^]]*\])?\s*\\label\{([^}]+)\}", text)
    require(len(markers) == len(re.findall(statement, text)), f"Unlabeled numbered statement in {path.name}")
    require(text.count(r"\tag{F1}") == 1, f"Expected a single formula F1 in {path.name}")
    return text, set(labels) | {"F1"}, set(markers) | {"F1"}


def claim_map(filename, public):
    with (ROOT / "review" / filename).open(encoding="utf-8", newline="") as stream:
        reader = csv.reader(stream, delimiter="\t")
        require(next(reader) == ["manuscript_locator", "lean_module", "declaration"],
                f"Invalid claim map header in {filename}")
        mapping = [tuple(row) for row in reader]
    require(mapping and len(mapping) == len(set(mapping)), f"Empty or duplicate claim map rows in {filename}")
    for row in mapping:
        require(len(row) == 3 and row[0] and row[1:] in public, f"Invalid Lean declaration in {filename}: {row}")
    return mapping


def verify_declaration_links(text, public):
    """Check that the line highlighted by every proof link declares the named symbol."""
    url = ("https://github.com/Sheltercosmo/colt-2025-matrix-games-answer/blob/"
           + LEAN_SOURCE_REVISION + r"/proofs/matrix-games/MatrixGames/EquilibriumCertificates/#1.lean\#L#3")
    require(r"\newcommand{\declref}[4]{\href{" + url + "}{#4}}" in text,
            "Unexpected declaration link template")
    anchors = re.findall(r"\\declref\{(\w+)\}\{(\w+)\}\{([1-9]\d*)\}\{", text)
    require(anchors and len(anchors) == len(re.findall(r"\\declref\b(?!\})", text)),
            "A declaration link is missing its module, symbol, line number, or caption")
    for module, name, line in anchors:
        path = PROJECT / "MatrixGames/EquilibriumCertificates" / (module + ".lean")
        lines = path.read_text(encoding="utf-8-sig").splitlines()
        pos = int(line) - 1
        require(pos < len(lines), f"Line outside {module}.lean: {line}")
        decl = re.match(r"^\s*(?:noncomputable\s+)?(theorem|lemma|def|structure|abbrev)\s+"
                        + re.escape(name) + r"(?=\s|$)", lines[pos])
        require(decl, f"Expected {module}.{name} at line {line}")
        if decl.group(1) in {"theorem", "lemma"}:
            require((module, name) in public, f"Source anchor missing from the theorem index: {module}.{name}")
    return len(anchors)


def verify_manuscript(rows):
    public = {(mod.split(".")[-1], name.split(".")[-1]) for mod, name, _ in rows if not name.startswith("_private.")}
    _, _, reader_statements = manuscript_references(PAPER)
    reader_map = claim_map("certificate-paper-theorems.tsv", public)
    require({locator for locator, _, _ in reader_map} == reader_statements, "The reader paper and its claim map disagree")
    print(f"Matched {len(reader_statements) - 1} numbered statements and F1 to {len(reader_map)} declaration references.",
          flush=True)

    text, labels, statements = manuscript_references(TECHNICAL_PAPER)
    technical_map = claim_map("technical-proof-theorems.tsv", public)
    locators = {locator for locator, _, _ in technical_map}
    require(locators <= labels, f"Technical claim map refers to missing labels: {sorted(locators - labels)}")
    require(statements <= locators, f"Unmapped technical statements: {sorted(statements - locators)}")
    require(set(reader_map) <= set(technical_map), "Technical map is missing reader-paper endpoints")

    # Of the extended edition's 52 locator/declaration associations, the reader
    # map already accounts for 29. Retain the other 23 exact associations.
    technical_only_legacy = {
        "lem:integrated-radius": ["CommonAnswerRadius.pointwise_radius_lower"],
        "thm:confidence": ["MinimaxConfidenceTheorem.minimax_confidence_decomposition"],
        "lem:valid": ["CandidateValidation.validation_risk", "ValidationEpisode.endTime_budget",
                      "ValidationByDualityGap.fixed_candidate_validation", "ValidationByDualityGap.validation_by_duality_gap"],
        "thm:thin": ["ShortSideMinimax.short_side_procedure", "ShortSideMinimax.fixed_short_side_minimax"],
        "thm:high": ["RectangularCompetitiveUpper.rectangular_competitive_bounds"],
        "lem:paired-coverage": ["PairedActionCoverage.pointwise_ge_paired_action_coverage"],
        "thm:weak-search": ["AllConfidenceDiscovery.competitive_discovery_all_confidences"],
        "thm:iw-thin": ["RareSuccessMinimaxLower.rare_success_minimax_lower",
                        "ShortSideAllConfidences.two_column_minimax_all_confidences"],
        "thm:weak-two-by-two-profile": ["BinaryRareSuccessTheorem.binary_rare_success_bounds",
                                       "BinaryQuarticProfile.profile_at_quarticRoot", "BinaryCycleClosure.distance_to_mixed_closure"],
        "lem:noise": ["EffectiveSubgaussianNoiseNet.effective_noise_net"],
        "lem:outputs": ["ComputableLotterySize.uniform_outputs_rational_size"],
        "th:profile": ["LocalAdaptationTheorem.local_profile_characterization", "LocalAdaptationTheorem.competitive_order_of_profile",
                       "ComputableAdaptationProfile.adaptationBracket_correct", "ComputedAdaptationLearner.adaptationLearner_correct",
                       "ComputedAdaptationLearner.localDigits_correct"],
    }
    for locator, endpoints in technical_only_legacy.items():
        for endpoint in endpoints:
            require((locator, *endpoint.split(".")) in technical_map, f"Missing {endpoint} at {locator}")
    refinements = {"th:additive", "eq:weighted-squares", "th:sharp", "eq:stopped-charge",
                   "eq:hit-aggregation", "eq:binary-cutoffs", "lem:public-history-duality"}
    require(refinements <= locators, f"Unmapped technical refinements: {sorted(refinements - locators)}")

    prefix = "https://github.com/Sheltercosmo/colt-2025-matrix-games-answer/blob/main/proofs/matrix-games/"
    link = prefix + "MatrixGames/EquilibriumCertificates/#1.lean"
    require(r"\newcommand{\leanref}[2]{\href{" + link + "}{#2}}" in text, "Unexpected technical Lean link target")
    links = re.findall(r"\\leanref\{([^{}]+)\}\{", text)
    require(links and len(links) == len(re.findall(r"\\leanref\b(?!\})", text)), "Malformed technical Lean links")
    for module in set(links):
        require(re.fullmatch(r"[A-Za-z]\w*", module) and
                (PROJECT / "MatrixGames/EquilibriumCertificates" / (module + ".lean")).is_file(),
                f"Missing technical proof module: {module}")
    anchor_count = verify_declaration_links(text, public)
    print(f"Matched {len(locators)} technical results to {len(technical_map)} declaration references. "
          f"Checked {len(links)} module links and {anchor_count} declaration-line links.", flush=True)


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
    subprocess.run([sys.executable, str(ROOT / "review" / "algorithm_examples.py")], check=True)
    command("model-semantics.log", "env", "lean", "../../review/ModelSemantics.lean")
    command("rational-experiments.log", "env", "lean", "../../review/RationalExperimentExamples.lean")
    command("posterior-dependency.log", "env", "lean", "../../review/PosteriorProofDependencies.lean")
    command("random-board-dependencies.log", "env", "lean", "../../review/RandomBoardProofDependencies.lean")
    audit = command("axiom-audit.log", "env", "lean", "CertificateAxiomAudit.lean")
    require(f"Verified {len(baseline)} theorem declarations" in audit, "Axiom audit count mismatch")
    replay = command("kernel-replay.log", "env", "lean", "KernelReplay.lean")
    require(f"Kernel replay passed for {len(baseline)} theorems in {len(sources)} source modules." in replay,
            "Unexpected kernel replay count")
    require(theorem_index(index) == baseline, "The replayed propositions differ from the published index")
    print(f"Kernel replay verified all {len(baseline)} theorem declarations in {len(sources)} modules.", flush=True)


if __name__ == "__main__":
    main()
