#!/usr/bin/env python3
"""Offline preflight for a source checkout. Requires Python 3.11 or later."""

import json
import os
from pathlib import Path
import re
import tomllib
import unicodedata

ROOT = Path(__file__).resolve().parents[1]
LIBRARIES = {"NHBandPoisson", "CircularLawProof", "BernoulliLinearAlgebra",
             "EllipticLaw", "PeriodicBands"}
EXTERNAL = {"Init", "Lean", "Std", "Mathlib", "Aesop", "Batteries", "Qq", "Cli",
            "LeanSearchClient", "ImportGraph", "Plausible", "ProofWidgets"}


def require(ok, message):
    if not ok:
        raise SystemExit(f"Source check failed: {message}")


def check_pins(config):
    toolchain = (ROOT / "lean-toolchain").read_text().strip()
    require(re.fullmatch(r"leanprover/lean4:v\d+\.\d+\.\d+", toolchain), toolchain)
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    require(manifest["name"] == config["name"] and manifest["fixedToolchain"],
            "manifest does not match the package and fixed toolchain")
    pins = {p["name"]: p for p in manifest["packages"]}
    for name, pin in pins.items():
        require(pin["type"] == "git" and re.fullmatch("[0-9a-f]{40}", pin["rev"]),
                f"{name} requires a pinned Git commit")
    deps = {p["name"]: p for p in config["require"]}
    require(deps.get("mathlib", {}).get("rev") == toolchain.split(":")[1],
            "Mathlib and Lean versions differ")
    for name, dep in deps.items():
        require(name in pins and dep["git"] == pins[name]["url"]
                and dep["rev"] == pins[name]["inputRev"], f"manifest mismatch for {name}")


def imports(path):
    """Read the Lean header only, skipping line comments and nested block comments."""
    text = path.read_text(encoding="utf-8-sig")
    token = re.compile(r"\s+|--[^\n]*|/-|(?:«[^»]+»|[\w'.]+)+|\S")
    delimiters = re.compile(r"/-|-/")
    pos = 0
    pending = False
    while pos < len(text):
        match = token.match(text, pos)
        word, pos = match.group(), match.end()
        if word == "/-":
            depth = 1
            for marker in delimiters.finditer(text, pos):
                depth += 1 if marker.group() == "/-" else -1
                if not depth:
                    pos = marker.end()
                    break
            require(not depth, f"unclosed header comment in {path}")
        elif word.isspace() or word.startswith("--"):
            continue
        elif pending and word != "all":
            yield word
            pending = False
        elif word == "import":
            pending = True
        elif word not in {"module", "prelude", "public", "meta", "all"}:
            break
    require(not pending, f"missing import name in {path}")


def check_graph(libs):
    dirs = sorted({Path(lib.get("srcDir", ".")) for lib in libs},
                  key=lambda p: len(p.parts), reverse=True)
    paths, modules_by_case, sources, edges = {}, {}, {}, {}
    checks = set()
    for parent, folders, files in os.walk(ROOT):
        folders[:] = [d for d in folders if d not in {".git", ".lake", ".venv", "__pycache__"}]
        for item in folders + files:
            path = Path(parent).relative_to(ROOT) / item
            key = unicodedata.normalize("NFC", str(path)).casefold()
            require(key not in paths, f"path collision between {paths.get(key)} and {path}")
            paths[key] = path
            if path.suffix != ".lean":
                continue
            rel = next(path.relative_to(d) for d in dirs if path.is_relative_to(d))
            module = ".".join(rel.with_suffix("").parts)
            key = unicodedata.normalize("NFC", module).casefold()
            require(key not in modules_by_case,
                    f"module collision between {modules_by_case.get(key)} and {path}")
            modules_by_case[key] = path
            sources[module] = path
            edges[module] = {m for m in imports(ROOT / path) if m.split(".")[0] not in EXTERNAL}
            if len(rel.parts) == 1 and module.startswith("Check"):
                checks.add(module)

    roots = set()
    for lib in libs:
        for name in lib.get("roots", [lib["name"]]):
            path = Path(lib.get("srcDir", "."), *name.split(".")).with_suffix(".lean")
            require(sources.get(name) == path, f"missing Lake root {path}")
            roots.add(name)
    for name, deps in edges.items():
        for dep in deps:
            require(dep in sources, f"{sources[name]} imports missing or miscapitalized module {dep}")
    require("CheckProject" in checks, "missing CheckProject.lean")
    modules = set(edges) - checks
    for label, start in [("Lake roots", roots), ("CheckProject", {"CheckProject"})]:
        seen, todo = set(), set(start)
        while todo:
            name = todo.pop()
            seen.add(name)
            todo.update(edges[name] - seen)
        missing = sorted(modules - seen)
        require(not missing, f"{len(missing)} modules unreachable from {label}: {missing[:8]}")
    print(f"Verified pins, paths and imports for {len(modules)} modules and {len(checks)} check files.")


if __name__ == "__main__":
    config = tomllib.loads((ROOT / "lakefile.toml").read_text())
    libs = config["lean_lib"]
    targets = {lib["name"] for lib in libs}
    require(LIBRARIES <= targets <= set(config["defaultTargets"]),
            "declare all five libraries and include all libraries in defaultTargets")
    check_pins(config)
    check_graph(libs)
