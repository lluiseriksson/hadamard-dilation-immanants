"""Strict AST zero-float audit for verify/verify_zero_float.py.

Checks that the target file contains:
  (0) float literals,
  (0) calls to float() / complex(),
  (0) calls to math.isclose() / cmath.isclose().
"""

import ast
import pathlib
import sys


def audit_file(path: pathlib.Path) -> tuple[int, int, int]:
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    float_lits = 0
    float_calls = 0
    isclose_calls = 0

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_lits += 1
        elif isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name) and fn.id in {"float", "complex"}:
                float_calls += 1
            elif isinstance(fn, ast.Attribute) and fn.attr in {"isclose", "allclose"}:
                isclose_calls += 1
    return float_lits, float_calls, isclose_calls


def main() -> None:
    target = pathlib.Path(__file__).resolve().parent / "verify_zero_float.py"
    counts = audit_file(target)
    print(f"AST_ZERO_FLOAT_AUDIT {target.name}: {counts}")
    if counts != (0, 0, 0):
        sys.exit(f"FAIL: non-zero floating-point usage detected: {counts}")
    print("AST_ZERO_FLOAT_PASS")


if __name__ == "__main__":
    main()
