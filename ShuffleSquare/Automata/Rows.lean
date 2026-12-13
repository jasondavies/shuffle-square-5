module

public import ShuffleSquare.Automata.Cuts

@[expose] public section

/-!
# The recurrence at successive cuts

Each row records the current generations just as they start. The letter
at cut t gives one fresh start in each phase. We postpone division by
the number of phases until the final summation.
-/

namespace ShuffleSquare.Automata
open Generations Finset
noncomputable section

def fresh (w : Word) : ℕ → Lang
  | 0 => 0
  | j+1 => single [(w.drop j).headD 0]

def block (w : Word) (j t : ℕ) := (w.drop j).take (t-j)

def transfer (w : Word) (j t : ℕ) (A : Lang) : Lang :=
  beta ^ (t-j) • finish (block w j t) A

def promote (c : Phase) : Lang →ₗ[ℚ] Lang :=
  if c = 0 then replaceAll else LinearMap.id

/-- All histories starting a generation at cut t in phase c, including
histories with an empty current generation that terminate at this cut. -/
def row (w : Word) (t : ℕ) (c : Phase) : Lang :=
  fresh w t + promote c (∑ j ∈ range t, if _h : j < t then
    transfer w j t (row w j (turn.symm c)) else 0)
termination_by t

def incoming (w : Word) (t : ℕ) (c : Phase) : Lang :=
  ∑ j ∈ range t, transfer w j t (row w j (turn.symm c))

theorem row_eq (w : Word) (t : ℕ) (c : Phase) :
    row w t c = fresh w t + promote c (incoming w t c) := by
  rw [row, incoming]
  congr 2
  exact sum_congr rfl fun j hj => dite_eq_left (mem_range.mp hj)

theorem promote_future (A : Lang) (P : Potential) (w u : Word) (c : Phase) :
    promote (turn c) A (future P w u (turn c)) = A (after P w u c) := by
  by_cases h : turn c = 0
  · simp only [promote, ite_eq_left h, replaceAll_apply]
    congr 1
    funext y
    exact (ite_eq_left h).symm
  · simp only [promote, ite_eq_right h, LinearMap.id_apply]
    congr 1
    funext y
    exact (ite_eq_right h).symm

/-- Contribution at the last boundary. An empty queue is charged only
when the boundary coincides with the end of the input. -/
def finalPayoff (P : Potential) (w : Word) (j : ℕ) : Value :=
  if j = w.length then P.fee w else trail P w (w.drop j) []

/-- Total contribution from a pair of consecutive boundaries. -/
def between (P : Potential) (w : Word) (j t : ℕ) (c : Phase) :=
  transfer w j t (row w j c) (after P w (w.drop t) c)

theorem part_eq (P : Potential) (w : Word) (j k : ℕ) (c : Phase) :
    part P w (w.drop j) [] c (row w j c) k = between P w j (j+(k+1)) c := by
  simp only [part, between, transfer, block, Nat.add_sub_cancel_left, List.drop_drop,
    List.nil_append, LinearMap.smul_apply, smul_eq_mul]

theorem contributions (P : Potential) (w : Word) (j : ℕ) (hj : j ≤ w.length)
    (c : Phase) :
    row w j c (future P w (w.drop j) c) = row w j c (finalPayoff P w j) +
      ∑ k ∈ range (w.length-j), between P w j (j+(k+1)) c := by
  by_cases he : j = w.length
  · subst j
    simp only [List.drop_length, finalPayoff, ↓reduceIte, Nat.sub_self, range_zero,
      sum_empty, add_zero]
    congr 1
    funext x
    simp [future, run]
  · have hd : w.drop j ≠ [] := by simp; omega
    have h : future P w (w.drop j) c = active P w (w.drop j) [] c := by
      generalize w.drop j = u at hd ⊢
      cases u with
      | nil => contradiction
      | cons a u =>
        funext x
        cases x <;> simp [future, active, run]
    rw [h, first_cut, List.length_drop, finalPayoff, ite_eq_right he]
    exact congrArg (_ + ·) (sum_congr rfl fun k _ => part_eq P w j k c)

theorem starts (P : Potential) (w u : Word) :
    (∑ j ∈ range u.length, ∑ c : Phase,
      fresh u (j+1) (future P w (u.drop (j+1)) c)) / K = cost P w u := by
  induction u with
  | nil => simp [cost]
  | cons a u ih =>
    rw [List.length_cons, sum_range_succ', add_comm, add_div, cost, ← ih]
    simp only [fresh, List.drop_succ_cons, List.drop_zero, List.headD_cons,
      single_apply, future]

end
end ShuffleSquare.Automata
