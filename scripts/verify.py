#!/usr/bin/env python3
"""Run the checks and publish one consistent, dated verification snapshot."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
EVIDENCE = ROOT / "verification"
MANIFEST = "verification/source-sha256.json"
GENERATED = {
    "verification/" + name for name in (
        "build.txt", "axioms.txt", "source-audit.txt", "modules.json",
        "summary.json", "source-sha256.json",
    )
}
EXCLUDED_DIRS = {".git", ".lake", ".verification-runs", "__pycache__", ".pytest_cache"}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def utc_now():
    return datetime.now(timezone.utc).isoformat(timespec="seconds").replace("+00:00", "Z")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def hashes(include_generated=True):
    """Include new source/configuration files, not just a fixed list of names."""
    result = {}
    for directory, dirs, files in os.walk(ROOT):
        dirs[:] = sorted(d for d in dirs if d not in EXCLUDED_DIRS)
        for name in sorted(files):
            if name == ".DS_Store" or name.endswith((".olean", ".ilean", ".pyc")):
                continue
            path = Path(directory) / name
            relative = path.relative_to(ROOT).as_posix()
            if relative == MANIFEST or (not include_generated and relative in GENERATED):
                continue
            result[relative] = digest(path)
    return dict(sorted(result.items()))


def differences(expected, actual):
    messages = []
    for name in sorted(expected.keys() - actual.keys()):
        messages.append("missing: " + name)
    for name in sorted(actual.keys() - expected.keys()):
        messages.append("unlisted: " + name)
    for name in sorted(expected.keys() & actual.keys()):
        if expected[name] != actual[name]:
            messages.append("changed: " + name)
    return messages


def check_snapshot():
    try:
        expected = json.loads((ROOT / MANIFEST).read_text())
        if not isinstance(expected, dict) or not all(
            isinstance(k, str) and isinstance(v, str) and re.fullmatch(r"[0-9a-f]{64}", v)
            for k, v in expected.items()
        ):
            raise ValueError("invalid SHA-256 manifest")
        problems = differences(expected, hashes())
        if problems:
            print("FAIL: verification snapshot does not match the current files.")
            print("\n".join(problems))
            return 1
        print(f"PASS: all {len(expected)} snapshot files match; no unlisted project files.")
        return 0
    except (OSError, ValueError) as error:
        print(f"FAIL: cannot check verification snapshot: {error}", file=sys.stderr)
        return 1


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def run_command(command, log, environment):
    print("Running: " + " ".join(command), flush=True)
    with log.open("w", encoding="utf-8") as output:
        process = subprocess.Popen(
            command, cwd=ROOT, env=environment, stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="replace",
        )
        try:
            for line in process.stdout:
                output.write(line)
                output.flush()
                print(line, end="", flush=True)
            return process.wait()
        except BaseException:
            process.terminate()
            process.wait()
            raise


def make_summary(run_dir, started, statuses):
    source = (run_dir / "source-audit.txt").read_text()
    counts = re.search(r"PASS: (\d+) Lean source files; (\d+) theorem declarations;", source)
    reachable = re.search(r"PASS: all (\d+) project modules are reachable", source)
    audit = (run_dir / "axioms.txt").read_text()
    checked = re.search(
        r"PASS: all (\d+) imported project theorem constants audited; axioms: \[([^]]*)\]",
        audit,
    )
    if not (counts and reachable and checked):
        raise ValueError("a check exited successfully without its expected PASS record")
    axioms = {name.strip() for name in checked[2].split(",") if name.strip()}
    if not axioms <= ALLOWED_AXIOMS or int(checked[1]) == 0:
        raise ValueError("invalid theorem count or unexpected dependency axioms")
    modules = sorted(
        ["BourgadeHuang"] + [
            ".".join(path.relative_to(ROOT).with_suffix("").parts)
            for path in (ROOT / "BourgadeHuang").rglob("*.lean")
        ]
    )
    if len(modules) != int(reachable[1]):
        raise ValueError("module inventory differs from the source audit")
    lake_manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    mathlib = next(p for p in lake_manifest["packages"] if p["name"] == "mathlib")
    version = re.search(r'^version\s*=\s*"([^"]+)"', (ROOT / "lakefile.toml").read_text(), re.M)
    summary = {
        "title": "Loop Equations Characterize Random Matrix Statistics — Lean formalization",
        "package": lake_manifest["name"],
        "library": "BourgadeHuang",
        "version": version[1] if version else None,
        "theorems": ["1.5", "1.9", "1.11", "1.12"],
        "beta_scope": "Every positive rational beta",
        "started_at_utc": started,
        "verified_at_utc": utc_now(),
        "lean_toolchain": (ROOT / "lean-toolchain").read_text().strip(),
        "mathlib_version": mathlib.get("inputRev"),
        "mathlib_revision": mathlib["rev"],
        "build": "passed", "source_audit": "passed", "axiom_audit": "passed",
        "exit_codes": statuses,
        "project_modules": len(modules),
        "lean_source_files_including_audit": int(counts[1]),
        "source_theorem_declarations": int(counts[2]),
        "audited_theorem_constants": int(checked[1]),
        "permitted_axioms": sorted(ALLOWED_AXIOMS),
        "observed_axioms": sorted(axioms),
        "verification_command": "bash scripts/check.sh",
        "verification_note": (
            "This is a dated successful snapshot, not the status of future runs. "
            "Run python3 scripts/verify.py --check-snapshot to compare current files. "
            "Kernel and axiom checks establish the encoded statements; mathematical "
            "correspondence additionally requires reviewing definitions and hypotheses."
        ),
    }
    return summary, modules


def verify():
    runs = ROOT / ".verification-runs"
    runs.mkdir(exist_ok=True)
    lock = runs / "active.lock"
    try:
        descriptor = os.open(lock, os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o600)
    except FileExistsError:
        print("FAIL: another verification run holds .verification-runs/active.lock.", file=sys.stderr)
        return 1
    with os.fdopen(descriptor, "w") as handle:
        handle.write(str(os.getpid()) + "\n")
    run_dir = Path(tempfile.mkdtemp(prefix="run-", dir=runs))
    started = utc_now()
    statuses = {}
    try:
        before = hashes(include_generated=False)
        environment = dict(os.environ, LC_ALL="C", LANG="C")
        for name, command, filename in (
            ("source_audit", [sys.executable, "scripts/check_sources.py"], "source-audit.txt"),
            ("build", ["lake", "build"], "build.txt"),
            ("axiom_audit", ["lake", "env", "lean", "Audit.lean"], "axioms.txt"),
        ):
            statuses[name] = run_command(command, run_dir / filename, environment)
            if statuses[name] != 0:
                raise RuntimeError(f"{name} failed with exit code {statuses[name]}")
        summary, modules = make_summary(run_dir, started, statuses)
        stage = run_dir / "snapshot"
        if EVIDENCE.exists():
            shutil.copytree(EVIDENCE, stage)
        else:
            stage.mkdir()
        for name in ("build.txt", "axioms.txt", "source-audit.txt"):
            shutil.copy2(run_dir / name, stage / name)
        write_json(stage / "summary.json", summary)
        write_json(stage / "modules.json", modules)
        after = hashes(include_generated=False)
        changes = differences(before, after)
        if changes:
            raise RuntimeError("project files changed during verification:\n" + "\n".join(changes))
        manifest = dict(after)
        for path in sorted(stage.rglob("*")):
            if path.is_file() and path.name not in {"source-sha256.json", ".DS_Store"}:
                manifest["verification/" + path.relative_to(stage).as_posix()] = digest(path)
        write_json(stage / "source-sha256.json", dict(sorted(manifest.items())))
        previous = run_dir / "previous-verification"
        if EVIDENCE.exists():
            EVIDENCE.rename(previous)
        try:
            stage.rename(EVIDENCE)
        except BaseException:
            if previous.exists():
                previous.rename(EVIDENCE)
            raise
        print(f"PASS: published complete verification snapshot at {summary['verified_at_utc']}.")
        return 0
    except (OSError, ValueError, KeyError, TypeError, RuntimeError, StopIteration, KeyboardInterrupt) as error:
        write_json(run_dir / "failure.json", {
            "status": "failed", "started_at_utc": started,
            "failed_at_utc": utc_now(), "exit_codes": statuses, "reason": str(error),
        })
        print(f"FAIL: {error}\nLogs: {run_dir}", file=sys.stderr)
        print("The previous successful snapshot was preserved; it does not certify this run.", file=sys.stderr)
        return 1
    finally:
        lock.unlink()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-snapshot", action="store_true", help="check hashes without building or writing")
    args = parser.parse_args()
    return check_snapshot() if args.check_snapshot else verify()


if __name__ == "__main__":
    sys.exit(main())
