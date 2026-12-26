#!/usr/bin/env python3
"""Offline static source, metadata, license, and manifest audit."""
import argparse
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
AX = ["propext", "Classical.choice", "Quot.sound"]
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
LICENSE_SHA256 = "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30"
PERSON = {"name": "Kou Misaki", "github": "takkyu2", "orcid": "0009-0002-7439-7066"}
SUPPORT = [
    Path(".github/workflows/palomar-preflight.yml"),
    Path("CITATION.cff"),
    Path("LICENSE"),
    Path("NOTICE"),
    Path("lean-toolchain"),
    Path("lake-manifest.json"),
    Path("lakefile.toml"),
    Path("formalization.yaml"),
    Path("comparator.json"),
    Path("scripts/check.py"),
    Path("scripts/verify.sh"),
    Path("scripts/compare.sh"),
]
BAN = re.compile(
    r"\b(?:admit|axiom|sorryAx|native_decide|implemented_by|extern|"
    r"ofReduceBool|ofReduceNat|unsafe|run_tac|run_cmd|elab|opaque|"
    r"partial\s+def|set_heartbeats|compiler_ignore|trustCompiler|debug_skipKernelTC)\b"
)


def digest_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def load_unique_json(path: Path):
    def unique(pairs):
        obj = dict(pairs)
        assert len(obj) == len(pairs), f"Duplicate key in {path}"
        return obj
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique)


def manifest_text(files: list[Path]) -> str:
    return "".join(
        f"{digest_bytes((ROOT / p).read_bytes())}  {p.as_posix()}\n"
        for p in sorted(files, key=lambda p: p.as_posix())
    )


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--palomar", type=Path, help="local checkout of PalomarSubmission")
    parser.add_argument("--manifest", action="store_true", help="verify docs/verification/sources.sha256")
    parser.add_argument("--write-manifest", action="store_true", help="write docs/verification/sources.sha256")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Do not run python -O for this check")

    files = []
    for path in sorted(ROOT.rglob("*")):
        rel = path.relative_to(ROOT)
        if rel.parts[0] in {".git", ".lake", ".scratch"} or "__pycache__" in rel.parts:
            continue
        assert not path.is_symlink(), rel
        if path.is_file():
            files.append(rel)

    size = sum((ROOT / p).stat().st_size for p in files)
    assert 0 < size <= 500 * 2**20, size
    print(f"Checkout: {len(files)} files, {size:,} bytes ({size / 2**20:.2f} MiB)")

    for req in [
        "lean-toolchain", "lakefile.toml", "lake-manifest.json", "formalization.yaml",
        "CITATION.cff", "LICENSE", "NOTICE", "Challenge.lean", "Solution.lean",
        "Spec.lean", "README.md", "comparator.json",
    ]:
        assert Path(req) in files, f"Missing required file {req}"

    assert digest_bytes((ROOT / "LICENSE").read_bytes()) == LICENSE_SHA256, "Non-canonical Apache-2.0 LICENSE"
    toolchain = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    assert toolchain == "leanprover/lean4:v4.36.0", toolchain

    manifest = load_unique_json(ROOT / "lake-manifest.json")
    for dep in manifest["packages"]:
        assert dep["type"] == "git" and dep["url"].startswith("https://github.com/"), dep
        assert re.fullmatch(r"[0-9a-f]{40}", dep["rev"]), dep
    revs = {dep["name"]: dep["rev"] for dep in manifest["packages"]}
    assert revs["mathlib"] == MATHLIB, revs["mathlib"]

    cfg = load_unique_json(ROOT / "comparator.json")
    assert set(cfg) == {"challenge_module", "solution_module", "theorem_names", "permitted_axioms"}
    assert "external_kernels" not in cfg
    assert (cfg["challenge_module"], cfg["solution_module"]) == ("Challenge", "Solution")
    assert cfg["permitted_axioms"] == AX
    targets = cfg["theorem_names"]
    assert len(targets) == 8 and len(set(targets)) == 8

    lean_files = sorted(p for p in files if p.suffix == ".lean")
    lean = {".".join(p.with_suffix("").parts): (ROOT / p).read_text(encoding="utf-8") for p in lean_files}
    graph: dict[str, list[str]] = {}
    for mod, src in lean.items():
        assert re.match(r"^module\s", src), f"Missing module header: {mod}"
        assert len(src.splitlines()) <= 10000, f"Over 10,000 lines: {mod}"
        assert not BAN.search(src), f"Prohibited token in {mod}"
        if mod != "Challenge":
            assert not re.search(r"\bsorry\b", src), f"Unexpected sorry in {mod}"
        graph[mod] = re.findall(r"^(?:public )?import (\S+)", src, re.M)
        for dep in graph[mod]:
            assert dep in lean or dep == "Mathlib" or dep.startswith("Mathlib."), (mod, dep)

    chal = lean["Challenge"]
    assert all(dep.startswith("Mathlib.") for dep in graph["Challenge"]), graph["Challenge"]
    chal_lines = len(chal.splitlines())
    chal_bytes = len(chal.encode("utf-8"))
    assert chal_lines <= 1000 and chal_bytes <= 100 * 1024, (chal_lines, chal_bytes)
    chal_targets = ["Moat." + n for n in re.findall(r"^theorem ([\w.]+)", chal, re.M) if "Moat." + n in targets]
    assert chal_targets == targets, (chal_targets, targets)
    assert len(re.findall(r"\bsorry\b", chal)) == len(targets)
    assert len(re.findall(r":=\s+by\s+sorry$", chal, re.M)) == len(targets)

    closure: set[str] = set()
    def visit(mod: str) -> None:
        if mod not in lean or mod in closure:
            return
        closure.add(mod)
        for dep in graph[mod]:
            visit(dep)
    visit("Solution")
    assert "Challenge" not in closure
    unused = sorted(set(lean) - closure - {"Challenge"})
    assert not unused, f"Unused Lean modules: {unused}"

    h_lean = hashlib.sha256()
    for mod in sorted(closure | {"Challenge"}):
        h_lean.update((mod + "\0" + lean[mod] + "\0").encode("utf-8"))
    print(
        f"Lean: {len(lean)} module files ({len(closure)} in Solution closure, 0 unused), "
        f"Challenge {chal_lines} lines / {chal_bytes:,} bytes, {len(targets)} targets"
    )
    print(f"Lean SHA256: {h_lean.hexdigest()}")

    meta = load_unique_json(ROOT / "formalization.yaml")
    assert meta["version"] == "v0.4"
    project = meta["project"]
    assert 0 < len(project["name"].strip()) <= 300
    assert 0 < len(project["description"].strip()) <= 10000
    assert project["license"] == "Apache-2.0"
    assert project["authors"] == [PERSON]
    assert project["responsible_maintainers"] == [PERSON["name"]]
    assert meta["repository"] == {"role": "substantive-development"}
    assert meta["status"]["axioms"] == AX
    assert meta["status"]["sorry_count"] == 0 and meta["status"]["sorry_in_definitions"] == 0
    assert [r["declaration"] for r in meta["status"]["main_results"]] == targets
    assert meta["alignment"]["targets"] == targets
    assert meta["review"]["status"] == "self-assessed"
    assert meta["fidelity"]["divergences"].strip()
    assert meta["sources"] and meta["sources"][0]["type"] == "original-proof"
    assert meta["sources"][0]["authors"] == [PERSON]
    assert meta["sources"][0]["title"] == project["name"]

    cff_text = (ROOT / "CITATION.cff").read_text(encoding="utf-8")
    assert f'title: "{project["name"].replace("–", "-")} (Lean 4 Formalization)"' in cff_text or project["name"] in cff_text
    assert "license: Apache-2.0" in cff_text
    assert 'orcid: "https://orcid.org/0009-0002-7439-7066"' in cff_text

    for key, filename in [("arxiv", "arxiv-categories.json"), ("msc2020", "msc2020-codes.json")]:
        codes = meta["classification"][key]
        assert (key != "arxiv" or codes) and len(set(codes)) == len(codes) <= 8
        if args.palomar:
            taxonomy = json.loads((args.palomar / "taxonomies" / filename).read_text(encoding="utf-8"))
            assert set(codes) <= set(taxonomy), codes

    inputs = sorted(set(lean_files) | set(SUPPORT), key=lambda p: p.as_posix())
    m_text = manifest_text(inputs)
    m_path = ROOT / "docs/verification/sources.sha256"
    if args.write_manifest:
        m_path.parent.mkdir(parents=True, exist_ok=True)
        m_path.write_text(m_text, encoding="utf-8")
        print(f"Wrote manifest ({len(inputs)} inputs), Inputs SHA256: {digest_bytes(m_text.encode('utf-8'))}")
    if args.manifest:
        assert m_path.exists(), f"Missing {m_path}"
        recorded = m_path.read_text(encoding="utf-8")
        assert recorded == m_text, "Manifest mismatch against docs/verification/sources.sha256"
        print(f"Manifest OK ({len(inputs)} inputs), Inputs SHA256: {digest_bytes(m_text.encode('utf-8'))}")


if __name__ == "__main__":
    main()
