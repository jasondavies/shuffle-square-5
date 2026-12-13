module

public import ShuffleSquare.View
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
## The scale of the full queue

Each letter costs a factor of two and each equal adjacent pair another
factor of two. Only the ratios at the two ends are needed in the table.
-/

namespace ShuffleSquare

def factor (a : Letter) (t : Word) : ℚ :=
  if t.head? = some a then 4 else 2

def phi : Word → ℚ
  | [] => 1
  | a :: t => phi t / factor a t

@[simp] theorem phi_one (a : Letter) : phi [a] = 1/2 := by simp [phi, factor]

theorem phi_nonneg (q : Word) : 0 ≤ phi q := by
  induction q with
  | nil => exact zero_le_one
  | cons a t ih =>
    rw [phi]
    exact div_nonneg ih (by unfold factor; split <;> norm_num)

theorem phi_map (f : Letter → Letter) (hf : Function.Injective f) (q : Word) :
    phi (q.map f) = phi q := by
  induction q with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons, phi, phi, ih]
    cases t <;> simp [factor, hf.eq_iff]

theorem phi_pop (a : Letter) (t : Word) :
    200 * phi t = phi (a :: t) * ((view (a :: t)).popCost : ℚ) := by
  rw [phi]
  cases t with
  | nil => norm_num [factor, view, View.popCost, phi]
  | cons b t =>
    rw [view_popCost]
    by_cases he : a = b <;> simp [factor, he, Ne.symm, eq_comm] <;> ring

theorem phi_push (a : Letter) (t : Word) (x : Letter) :
    200 * phi ((a :: t) ++ [x]) =
      phi (a :: t) * ((view (a :: t)).pushCost x : ℚ) := by
  simp only [View.pushCost, view_last]
  induction t generalizing a with
  | nil =>
    by_cases he : x = a <;> norm_num [phi, factor, he]
  | cons b t ih =>
    rw [List.getLastD_cons, List.cons_append, phi]
    conv_rhs => rw [phi]
    have he : factor a ((b :: t) ++ [x]) = factor a (b :: t) := rfl
    rw [he, ← mul_div_assoc, ih b]
    ring

end ShuffleSquare
