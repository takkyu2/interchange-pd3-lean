#!/usr/bin/env python3
"""Offline static contract, source hygiene, and SHA-256 manifest checker."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
THEOREM = "Interchange3D.ranked_paths_and_winding"
AX = ["propext", "Classical.choice", "Quot.sound"]
PERSON = {"name": "Kou Misaki", "github": "takkyu2", "orcid": "0009-0002-7439-7066"}
APACHE_SHA = "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30"
CHALLENGE_SHA = "dfa176e5cad715522248f7e97258f29cf952130cddb8fefe60273aa89c48afb6"
STATEMENT_SHA = "4c127d5dab7aa7c349f8e5d991c7d2a5029def6b6bf5ba0c5239b562d1a2df18"
CODE_SHA = "793c3e77c19e7511b995069be5bd9e1bc3fcb43e2f337e4cf912afdb4dccc2d4"

SUPPORT = [
    Path(".github/workflows/palomar-preflight.yml"),
    Path("CITATION.cff"),
    Path("LICENSE"),
    Path("NOTICE.md"),
    Path("lean-toolchain"),
    Path("lake-manifest.json"),
    Path("lakefile.toml"),
    Path("formalization.yaml"),
    Path("comparator.json"),
    Path("docs/upstream.sha256"),
    Path("scripts/check.py"),
    Path("scripts/compare-palomar"),
    Path("scripts/check-kernel"),
]

BAN = re.compile(
    r"\b(sorry|admit|axiom|axioms|native_decide|implemented_by|extern|sorryAx|"
    r"ofReduceBool|ofReduceNat|unsafe|run_tac|run_cmd|elab|macro|opaque|"
    r"partial\s+def|set_heartbeats|compiler_ignore|trustCompiler|debug_skipKernelTC)\b"
)


def require(ok: bool, msg: str) -> None:
    if not ok:
        raise SystemExit(msg)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def strip_lean_comments(text: str) -> str:
    out: list[str] = []
    i, n = 0, len(text)
    depth = 0
    in_str = False
    while i < n:
        if depth > 0:
            if text[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif text[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            out.append(text[i])
            if text[i] == "\\" and i + 1 < n:
                out.append(text[i + 1])
                i += 2
            elif text[i] == '"':
                in_str = False
                i += 1
            else:
                i += 1
        else:
            if text[i : i + 2] == "/-":
                depth = 1
                i += 2
            elif text[i : i + 2] == "--":
                while i < n and text[i] != "\n":
                    i += 1
            elif text[i] == '"':
                in_str = True
                out.append(text[i])
                i += 1
            else:
                out.append(text[i])
                i += 1
    require(depth == 0 and not in_str, "Unclosed comment or string in Lean source")
    return "".join(out)


def load_unique_json(path: Path) -> dict:
    def hook(pairs):
        obj = dict(pairs)
        require(len(obj) == len(pairs), f"Duplicate JSON key in {path}")
        return obj

    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=hook)


def lean_files() -> list[Path]:
    files = (
        [Path("Challenge.lean"), Path("Solution.lean"), Path("Specification.lean"),
         Path("Upstream.lean"), Path("scripts/PalomarCheck.lean")]
        + sorted(p.relative_to(ROOT) for p in (ROOT / "PD3").glob("*.lean"))
        + sorted(p.relative_to(ROOT) for p in (ROOT / "Toth34").glob("*.lean"))
    )
    return sorted(files, key=lambda p: p.as_posix())


def check_all(write_manifest: bool = False) -> None:
    # License & toolchain
    require(sha256_bytes((ROOT / "LICENSE").read_bytes()) == APACHE_SHA, "LICENSE SHA-256 mismatch")
    require((ROOT / "lean-toolchain").read_text(encoding="utf-8").strip() == "leanprover/lean4:v4.36.0",
            "Unexpected lean-toolchain")

    # Upstream fingerprints
    for line in (ROOT / "docs/upstream.sha256").read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        expected, rel = line.split()
        actual = sha256_bytes((ROOT / rel).read_bytes())
        require(actual == expected, f"Upstream digest mismatch at {rel}")

    # Comparator & metadata
    cfg = load_unique_json(ROOT / "comparator.json")
    require(
        cfg == {
            "challenge_module": "Challenge",
            "solution_module": "Solution",
            "theorem_names": [THEOREM],
            "permitted_axioms": AX,
        },
        "Unexpected comparator.json",
    )
    meta = load_unique_json(ROOT / "formalization.yaml")
    project = meta["project"]
    require(
        meta["version"] == "v0.4"
        and project["license"] == "Apache-2.0"
        and project["authors"] == [PERSON]
        and project["responsible_maintainers"] == [PERSON["name"]]
        and 0 < len(project["name"]) <= 300
        and 0 < len(project["description"]) <= 10_000,
        "Invalid project block in formalization.yaml",
    )
    require(meta["repository"] == {"role": "substantive-development"}, "Unexpected repository role")
    require(meta["alignment"] == {"targets": [THEOREM]}, "Unexpected alignment targets")
    require(meta["status"]["axioms"] == AX and meta["status"]["sorry_count"] == 0, "Unexpected status block")
    require(
        all(s.get("type") != "original-proof" for s in meta["sources"])
        and any(s.get("relationship") == "adapts" for s in meta["sources"]),
        "Expected source-based adapts provenance in formalization.yaml",
    )

    # CITATION.cff alignment
    cff = (ROOT / "CITATION.cff").read_text(encoding="utf-8")
    require(
        f'title: "{project["name"]} (Lean 4 Formalization)"' in cff
        and 'repository-code: "https://github.com/takkyu2/interchange-pd3-lean"' in cff
        and 'orcid: "https://orcid.org/0009-0002-7439-7066"' in cff,
        "CITATION.cff mismatch",
    )

    # Challenge & PalomarStatement exact checks
    ch_bytes = (ROOT / "Challenge.lean").read_bytes()
    st_bytes = (ROOT / "PD3/PalomarStatement.lean").read_bytes()
    require(sha256_bytes(ch_bytes) == CHALLENGE_SHA, "Challenge.lean SHA-256 changed")
    require(sha256_bytes(st_bytes) == STATEMENT_SHA, "PD3/PalomarStatement.lean SHA-256 changed")
    require(len(ch_bytes) <= 100 * 1024 and len(ch_bytes.splitlines()) <= 1000, "Challenge size limit exceeded")
    start = ch_bytes.index(b"/-! ## Main theorem -/")
    require(ch_bytes[:start] + b"end Interchange3D\n" == st_bytes, "Challenge/PalomarStatement drift")

    # All Lean files
    lfiles = lean_files()
    require(len(lfiles) == 1267, f"Expected 1267 Lean files, found {len(lfiles)}")
    h_code = hashlib.sha256()
    h_lean = hashlib.sha256()
    for rel in lfiles:
        raw = (ROOT / rel).read_bytes()
        text = raw.decode("utf-8")
        lines = text.splitlines()
        require(bool(re.match(r"^module\s", text)), f"Missing module header: {rel}")
        require(len(lines) <= 10_000, f"File exceeds 10,000 lines: {rel}")
        stripped = strip_lean_comments(text)
        h_code.update(rel.as_posix().encode() + b"\0" + stripped.encode())
        h_lean.update(f"{sha256_bytes(raw)}  {rel.as_posix()}\n".encode())
        if rel == Path("Challenge.lean"):
            for line in stripped.splitlines():
                if re.match(r"^(?:public\s+)?import\s+", line):
                    require(line.startswith("public import Mathlib."), f"Unexpected Challenge import: {line}")
            sorry_hits = re.findall(r"\bsorry\b", stripped)
            require(len(sorry_hits) == 1, f"Expected exactly 1 sorry in Challenge.lean, found {len(sorry_hits)}")
        else:
            for line in stripped.splitlines():
                require(not re.match(r"^(?:public\s+)?import\s+Challenge\b", line), f"Proof imports Challenge: {rel}")
            if rel != Path("scripts/PalomarCheck.lean"):
                m = BAN.search(stripped)
                if m is not None:
                    raise SystemExit(f"Prohibited token {m.group(0)!r} in {rel}")

    require(h_code.hexdigest() == CODE_SHA, f"Comment-stripped Code SHA-256 mismatch: {h_code.hexdigest()}")

    # Manifest of verification inputs
    inputs = sorted(set(lfiles + SUPPORT), key=lambda p: p.as_posix())
    manifest_text = "".join(f"{sha256_bytes((ROOT / p).read_bytes())}  {p.as_posix()}\n" for p in inputs)
    manifest_path = ROOT / "docs/verification/sources.sha256"
    if write_manifest:
        manifest_path.write_text(manifest_text, encoding="utf-8")
    else:
        require(manifest_path.is_file(), "Missing docs/verification/sources.sha256")
        require(manifest_path.read_text(encoding="utf-8") == manifest_text, "Manifest mismatch")

    total_files = sum(
        1 for p in ROOT.rglob("*")
        if p.is_file() and ".git" not in p.parts and ".lake" not in p.parts
    )
    total_bytes = sum(
        p.stat().st_size for p in ROOT.rglob("*")
        if p.is_file() and ".git" not in p.parts and ".lake" not in p.parts
    )
    require(total_bytes <= 500 * 1024 * 1024, "Repository exceeds 500 MiB Palomar limit")
    print(f"OK: {len(lfiles)} Lean files, {len(inputs)} manifest inputs, {total_files} repo files ({total_bytes:,} bytes)")
    print(f"Code SHA256  : {h_code.hexdigest()}")
    print(f"Lean SHA256  : {h_lean.hexdigest()}")
    print(f"Inputs SHA256: {sha256_bytes(manifest_text.encode())}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", action="store_true", help="Verify docs/verification/sources.sha256")
    parser.add_argument("--write-manifest", action="store_true", help="Write docs/verification/sources.sha256")
    args = parser.parse_args()
    check_all(write_manifest=args.write_manifest)


if __name__ == "__main__":
    main()
