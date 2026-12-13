module

public import ShuffleSquare.Packed.Check
public meta import ReadRows
public meta import Lean.Elab.Term

/-!
# Kernel check of the witness

ReadRows builds only the expression for a tree of natural numbers.
Each leaf contains ten literal fields. The interval lemmas below force
the kernel to verify every state of these data.
-/

namespace ShuffleSquare.Packed

public inductive Tree where
  | leaf (r : Row)
  | branch (pivot : Nat) (l r : Tree)

private def Tree.lookup (s : Nat) : Tree → Row
  | .leaf r => r
  | .branch pivot l r => if s < pivot then l.lookup s else r.lookup s

open Lean in
local elab "packedData%" : term => do
  let path := (System.FilePath.mk (← getFileName)).parent.get! /
    ".." / "build" / "packed.bin"
  let buf ← IO.FS.readBinFile path
  match ReadRows.literals buf ``Row.mk ``Tree.leaf ``Tree.branch with
  | .ok e => return e
  | .error msg => throwError msg

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

private noncomputable def data : Tree := packedData%
private noncomputable def witness (s : State) := data.lookup s.val

private def sectionOK (w : Rows) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => sectionOK w lo n && checkAt w (Fin.ofNat 1395 (lo+n))

private def Segment (w : Rows) (lo hi : ℕ) : Prop :=
  ∀ s : State, lo ≤ s.val → s.val < hi → checkAt w s = true

private theorem sectionOK_sound {w : Rows} {lo hi : ℕ}
    (ok : sectionOK w lo (hi-lo) = true) : Segment w lo hi := by
  intro s hl hh
  have hb : s.val < lo + (hi-lo) := by omega
  generalize hi-lo = k at ok hb
  induction k with
  | zero => omega
  | succ k ih =>
    rw [sectionOK, Bool.and_eq_true] at ok
    by_cases he : s.val = lo+k
    · have eq : Fin.ofNat 1395 (lo+k) = s := by
        rw [← he]
        ext
        exact Nat.mod_eq_of_lt s.isLt
      rw [eq] at ok
      exact ok.2
    · exact ih ok.1 (by omega)

private theorem halve {w : Rows} {lo hi : ℕ}
    (a : Segment w lo ((lo+hi)/2)) (b : Segment w ((lo+hi)/2) hi) :
    Segment w lo hi := by
  intro s h₁ h₂
  rcases lt_or_ge s.val ((lo+hi)/2) with h | h
  · exact a s h₁ h
  · exact b s h h₂


-- Split into 256 batches, each containing at most six states. This bounds
-- the size of the kernel's reduction cache for each auxiliary lemma.
private theorem checked : Segment witness 0 1395 := by
  iterate 8 all_goals apply halve
  all_goals apply sectionOK_sound; decide +kernel

/-- Every state, including the implicit rejecting sink, passes the test. -/
public theorem exists_checked : ∃ w : Rows, ∀ s, checkAt w s = true :=
  ⟨witness, fun s => checked s (Nat.zero_le _) s.isLt⟩

end ShuffleSquare.Packed
