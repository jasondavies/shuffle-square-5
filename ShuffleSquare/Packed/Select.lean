module

public import ShuffleSquare.Packed.Masks
public import ShuffleSquare.View
public import Mathlib.Data.Fintype.Fin

@[expose] public section

/-! Select among five packed integers by one base-five digit of the address. -/

namespace ShuffleSquare.Packed

abbrev Source := Letter → ℕ × ℕ

def part (s : ℕ) (g : Source) (a : Letter) :=
  left (right (g a).1 (g a).2) (s*a.val) &&& mask s a

def select (s : ℕ) (g : Source) :=
  part s g 0 ||| part s g 1 ||| part s g 2 ||| part s g 3 ||| part s g 4

def axis (s : ℕ) (p : Letter → ℕ) (x : ℕ) :=
  select s (fun a => (x, p a))

private theorem part_at (s l h : ℕ) (a b : Letter) (g : Source)
    (hl : l < s) (hh : h < 6250 / (5*s)) :
    cell (part s g b) (l + s*a.val + 5*s*h) =
       if a = b then cell (g a).1 (l + 5*s*h + (g a).2) else 0 := by
  rw [part, cell_and, cell_mask_at _ _ _ _ _ hl hh]
  by_cases he : a = b
  · subst b
    rw [ite_eq_left rfl, ite_eq_left rfl, cell_mask, cell_left _ _ _ (by omega), cell_right]
    congr 1
    omega
  · rw [ite_eq_right he, ite_eq_right he, Nat.and_zero]

theorem select_at (s l h : ℕ) (a : Letter) (g : Source)
    (hl : l < s) (hh : h < 6250 / (5*s)) :
    cell (select s g) (l + s*a.val + 5*s*h) = cell (g a).1 (l + 5*s*h + (g a).2) := by
  simp only [select, cell_or, part_at _ _ _ _ _ _ hl hh]
  fin_cases a <;> simp

/-- Rewrite a digit of the address, leaving the other digits untouched.
The offset may shift that digit to a different position. -/
theorem axis_at (a : Letter) (l h : ℕ) {s i : ℕ} {p : Letter → ℕ} {x : ℕ}
    (he : i = l + s*a.val + 5*s*h) (hl : l < s) (hh : h < 6250 / (5*s)) :
    cell (axis s p x) i = cell x (l + 5*s*h + p a) := by
  subst i
  exact select_at s l h a _ hl hh

theorem source_at (a : Letter) (l h : ℕ) {s i : ℕ} {g : Source}
    (he : i = l + s*a.val + 5*s*h) (hl : l < s) (hh : h < 6250 / (5*s)) :
    cell (select s g) i = cell (g a).1 (l + 5*s*h + (g a).2) := by
  subst i
  exact select_at s l h a g hl hh

/-- Use the next height for each block of 625, duplicating the last
block since 12 is the cap. Only the first 4375 cells are used. -/
def higher (x : ℕ) := right (low 4375 x) 625 ||| left (right x 3750) 3750

private theorem cell_low_high (x n i : ℕ) (h : n ≤ i) : cell (low n x) i = 0 := by
  apply cell_zero
  rw [low_eq]
  exact (Nat.mod_lt _ (pow_pos B_pos n)).trans_le (Nat.pow_le_pow_right B_pos h)

theorem higher_at (x i : ℕ) (h : Fin 7) (hi : i < 625) :
    cell (higher x) (i + 625*h.val) = cell x (i + 625*(cap (h.val+1)).val) := by
  rw [higher, cell_or, cell_right]
  by_cases he : h.val < 6
  · rw [cell_low _ _ _ (by omega), cell_left_zero _ _ _ (by omega), Nat.or_zero]
    apply congrArg (cell x)
    simp only [cap]
    omega
  · rw [cell_left _ _ _ (by omega), cell_right]
    rw [cell_low_high _ _ _ (by omega), Nat.zero_or]
    apply congrArg (cell x)
    simp only [cap]
    omega

end ShuffleSquare.Packed
