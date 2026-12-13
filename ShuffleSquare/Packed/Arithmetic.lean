module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Parallel arithmetic in the kernel

One natural number holds a vector of base-2^44 digits. An input weight fits
in 32 bits. We prove that the 12 spare bits prevent carries in every linear
combination used by the checker. Only natural number operations reduce when
a concrete batch is checked by the kernel.
-/

namespace ShuffleSquare.Packed

def B : ℕ := 2 ^ 44

def scale (n : ℕ) := (1 : ℕ) <<< (44 * n)
def left (x n : ℕ) := x <<< (44 * n)
def right (x n : ℕ) := x >>> (44 * n)
def low (n x : ℕ) := x &&& (scale n - 1)
def cell (x i : ℕ) := right x i &&& (B - 1)

theorem B_pos : 0 < B := by decide

theorem scale_eq (n : ℕ) : scale n = B ^ n := by
  rw [scale, Nat.shiftLeft_eq, one_mul, Nat.pow_mul, B]

theorem left_eq (x n : ℕ) : left x n = x * B ^ n := by
  rw [left, Nat.shiftLeft_eq, Nat.pow_mul, B]

theorem right_eq (x n : ℕ) : right x n = x / B ^ n := by
  rw [right, Nat.shiftRight_eq_div_pow, Nat.pow_mul, B]

theorem low_eq (n x : ℕ) : low n x = x % B ^ n := by
  unfold low scale
  rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.pow_mul, B]

theorem cell_eq (x i : ℕ) : cell x i = x / B ^ i % B := by
  rw [cell, right_eq, B, Nat.and_two_pow_sub_one_eq_mod]

theorem cell_lt (x i : ℕ) : cell x i < B := by
  rw [cell_eq]
  exact Nat.mod_lt _ B_pos

theorem cell_mask (x i : ℕ) : cell x i &&& (B - 1) = cell x i :=
  Nat.and_two_pow_sub_one_of_lt_two_pow (cell_lt _ _)

theorem cell_and (x y i : ℕ) : cell (x &&& y) i = cell x i &&& cell y i := by
  unfold cell right
  rw [Nat.shiftRight_and_distrib, Nat.and_assoc, Nat.and_assoc,
    Nat.and_comm (B - 1), Nat.and_assoc (y >>> (44*i)), Nat.and_self]

theorem cell_or (x y i : ℕ) : cell (x ||| y) i = cell x i ||| cell y i := by
  unfold cell right
  rw [Nat.shiftRight_or_distrib, Nat.and_comm, Nat.and_or_distrib_left,
    Nat.and_comm (B - 1), Nat.and_comm (B - 1)]

theorem cell_xor (x y i : ℕ) : cell (x ^^^ y) i = cell x i ^^^ cell y i := by
  unfold cell right
  rw [Nat.shiftRight_xor_distrib, Nat.and_comm, Nat.and_xor_distrib_left,
    Nat.and_comm (B - 1), Nat.and_comm (B - 1)]

theorem cell_right (x s i : ℕ) : cell (right x s) i = cell x (i + s) := by
  rw [cell_eq, right_eq, Nat.div_div_eq_div_mul, cell_eq, Nat.add_comm i, pow_add]

theorem cell_left (x s i : ℕ) (h : s ≤ i) : cell (left x s) i = cell x (i - s) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [cell_eq, left_eq, pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _
    (pow_pos B_pos _), Nat.add_sub_cancel_left, cell_eq]

theorem cell_low (n x i : ℕ) (hi : i < n) : cell (low n x) i = cell x i := by
  rw [cell_eq, low_eq, ← Nat.mod_mul_right_div_self, ← pow_succ, Nat.mod_mod_of_dvd _
    (Nat.pow_dvd_pow B hi), pow_succ, Nat.mod_mul_right_div_self, cell_eq]

/-- No carry into digit `i` when every lower sum fits in a digit. -/
private theorem split_add (x y i : ℕ) (h : ∀ j < i, cell x j + cell y j < B) :
    (x + y) / B ^ i = x / B ^ i + y / B ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hi := h i (Nat.lt_succ_self _)
    rw [cell_eq, cell_eq] at hi
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), Nat.add_div B_pos,
      ite_eq_right (not_le.mpr hi), add_zero]

theorem cell_add (x y i : ℕ) (h : ∀ j ≤ i, cell x j + cell y j < B) :
    cell (x + y) i = cell x i + cell y i := by
  have hi := h i le_rfl
  rw [cell_eq, cell_eq] at hi
  rw [cell_eq, split_add _ _ _ (fun j hj => h j hj.le), Nat.add_mod, Nat.mod_eq_of_lt hi,
    cell_eq, cell_eq]

theorem cell_mul (c x i : ℕ) (h : ∀ j ≤ i, c * cell x j < B) :
    cell (c * x) i = c * cell x i := by
  induction c generalizing i with
  | zero => simp [cell_eq]
  | succ c ih =>
    simp only [Nat.succ_mul] at h ⊢
    have hm : ∀ j ≤ i, cell (c * x) j = c * cell x j := by
      intro j hj
      exact ih j (fun k hk => (Nat.le_add_right _ _).trans_lt (h k (hk.trans hj)))
    rw [cell_add, hm i le_rfl]
    intro j hj
    rw [hm j hj]
    exact h j hj

/-- A vector with a uniform bound on its individual digits. -/
def Vector (x limit : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ i < 6250, cell x i = f i ∧ f i ≤ limit

namespace Vector

variable {x y m n : ℕ} {f g : ℕ → ℕ}

theorem add (a : Vector x m f) (b : Vector y n g) (h : m+n < B := by decide) :
    Vector (x+y) (m+n) (fun i => f i + g i) := by
  intro i hi
  constructor
  · rw [cell_add, (a i hi).1, (b i hi).1]
    intro j hj
    obtain ⟨ea, ha⟩ := a j (hj.trans_lt hi)
    obtain ⟨eb, hb⟩ := b j (hj.trans_lt hi)
    rw [ea, eb]
    exact (Nat.add_le_add ha hb).trans_lt h
  · exact Nat.add_le_add (a i hi).2 (b i hi).2

theorem mul (a : Vector x m f) (c : ℕ) (h : c*m < B := by decide) :
    Vector (c*x) (c*m) (fun i => c * f i) := by
  intro i hi
  constructor
  · rw [cell_mul, (a i hi).1]
    intro j hj
    obtain ⟨ea, ha⟩ := a j (hj.trans_lt hi)
    rw [ea]
    exact (Nat.mul_le_mul_left c ha).trans_lt h
  · exact Nat.mul_le_mul_left c (a i hi).2

theorem mask (a : Vector x m f) (y : ℕ) :
    Vector (x &&& y) m (fun i => f i &&& cell y i) := by
  intro i hi
  rw [cell_and, (a i hi).1]
  exact ⟨rfl, Nat.and_le_left.trans (a i hi).2⟩

end Vector

end ShuffleSquare.Packed
