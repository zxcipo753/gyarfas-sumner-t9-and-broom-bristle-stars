#!/usr/bin/env python3
"""Replay the finite proofs and graph checks and atomically replace the summary."""
import json
from pathlib import Path
import subprocess
import sys

from verify_constructions_and_bounds import write_summary


def main():
    here = Path(__file__).resolve().parent
    results = {}
    for section, script, options in (
            ("rup_certificates", "verify_rup_certificates.py", []),
            ("constructions", "verify_constructions_and_bounds.py", ["--json"])):
        data = subprocess.check_output([sys.executable, "-B", "-W", "error",
                                        str(here / script)] + options)
        results[section] = json.loads(data)
    write_summary(here.parent / "verification_summary.json", results)
    proofs = list(results["rup_certificates"].values())
    print("Verified %d refutations (%s inferences) and all construction checks." %
          (len(proofs), format(sum(p["inferences"] for p in proofs), ",")))


if __name__ == "__main__":
    main()
