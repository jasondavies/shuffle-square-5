module
public meta import Lean.Expr

/-!
## Literal input for the kernel check

This code runs only at elaboration time. It converts a local byte string to a
balanced tree of natural number literals. It produces data, never a proof.
-/

public meta section

open Lean

namespace ShuffleSquare.ReadRows

private partial def number (b : ByteArray) (k n : Nat) : Nat := Id.run do
  if n ≤ 7 then
    let mut z := 0
    for i in [:n] do
      z := z * 256 + b[k + n - 1 - i]!.toNat
    return z
  let m := n / 2
  return number b k m + (number b (k+m) (n-m) <<< (8*m))

private partial def tree (rows : Array Expr) (branch : Name) (lo hi : Nat) : Expr :=
  if hi ≤ lo + 1 then rows[lo]!
  else
    let m := (lo + hi) / 2
    mkApp3 (mkConst branch) (mkRawNatLit m)
      (tree rows branch lo m) (tree rows branch m hi)

/-- The two edge fields occupy 7 and 10 bytes. Each weight field uses
11 bytes per pair of 44-bit digits, rounding up to a whole pair. -/
def literals (b : ByteArray) (row leaf branch : Name) : Except String Expr := do
  let sizes := #[7, 10, 11, 33, 143, 693, 3443, 17193, 24068, 24068]
  if b.size != 1395 * sizes.foldl (· + ·) 0 then
    throw "unexpected packed data size"
  let mut k := 0
  let mut rows := #[]
  for _ in [:1395] do
    let mut fields := #[]
    for n in sizes do
      fields := fields.push (mkRawNatLit (number b k n))
      k := k + n
    rows := rows.push (mkApp (mkConst leaf) (mkAppN (mkConst row) fields))
  return tree rows branch 0 rows.size

end ShuffleSquare.ReadRows
