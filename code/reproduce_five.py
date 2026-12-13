"""Rebuild and independently check the five-letter certificate."""
from argparse import ArgumentParser
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
EXPECTED = "7a5d369470a11892aceaaef6495191e06509b84a4a064d06363527588935c10f"
STATES = 1394


def generate(work):
    compiler = os.environ.get("CXX", "c++")
    for name in ("make_certificate", "verify_five"):
        subprocess.run([compiler, "-O3", "-std=c++17", "-Wall", "-Wextra",
                        HERE / (name + ".cpp"), "-o", work / name], check=True)
    with (work / "short.table").open("wb") as out:
        subprocess.run([sys.executable, HERE / "short_table.py"],
                       stdout=out, check=True)
    with (work / "short.table").open("rb") as inp:
        subprocess.run([work / "make_certificate", work / "proof.bin"],
                       stdin=inp, check=True)


def controls(check, cert):
    """Require each damaged copy to fail for the intended reason."""
    mutations = []
    with TemporaryDirectory(prefix="shuffle-controls-") as td:
        copy = Path(td) / "mutant.bin"
        shutil.copyfile(cert, copy)

        def reject(expected):
            run = subprocess.run([check, copy], capture_output=True, text=True)
            if run.returncode != 1 or expected not in run.stderr:
                raise RuntimeError(f"expected rejection for {expected!r}, got {run!r}")
            mutations.append(run.stderr.strip())

        with copy.open("r+b", buffering=0) as f:
            # Budgets, first queue charge, and the first capped queue.
            for index, value, expected in (
                (0, 0, "nonpositive suffix weight"),
                (1, 2**32 - 1, "start weight is not maximal"),
                (0, 2**32 - 1, "outer inequality"),
                (STATES, 0, "queue inequality, h=1 "),
                (STATES * (3906 + 6 * 625), 0, "queue inequality, h=12 "),
            ):
                f.seek(4 * index)
                old = f.read(4)
                f.seek(4 * index)
                f.write(value.to_bytes(4, "little"))
                reject(expected)
                f.seek(4 * index)
                f.write(old)
            f.seek(0, os.SEEK_END)
            f.write(b"\0")
            reject("extra certificate bytes")
            f.truncate(cert.stat().st_size - 1)
            reject("short certificate")
    return mutations


def verify(work):
    check, cert = work / "verify_five", work / "proof.bin"
    good = subprocess.run([check, cert], stdout=subprocess.PIPE, text=True, check=True)
    checksum = sha256(cert.read_bytes()).hexdigest()
    if checksum != EXPECTED:
        raise RuntimeError("valid certificate differs from the paper's specified witness")
    return {"certificate_sha256": checksum, "bytes": cert.stat().st_size,
            "verification": good.stdout.splitlines(),
            "negative_controls_rejected": controls(check, cert)}


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--verify-dir", type=Path,
                        help="reuse an existing proof.bin and compiled verifier")
    args = parser.parse_args()
    if args.verify_dir is None:
        with TemporaryDirectory(prefix="shuffle-five-") as tmp:
            generate(Path(tmp))
            result = verify(Path(tmp))
    else:
        result = verify(args.verify_dir.resolve())
    print(json.dumps(result, indent=2))
