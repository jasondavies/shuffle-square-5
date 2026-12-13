module

public import ShuffleSquare.Generations.Reset

@[expose] public section

/-!
# Growth of the score with periodic queue replacements

The arguments x and y hold the remaining letters of the current generation
and the letters already pushed for the next one. A run evaluates all
descendants on a specified future word, charging the final queues at w.
-/

namespace ShuffleSquare.Generations
open Finset

noncomputable section

abbrev Payoff := Word → Word → Phase → ℚ

/-- A pop leaves a tail t. If the generation ends, promote y to the front. -/
def pop : Word → Word → Phase → Payoff → ℚ
  | [], y, c, f => handoff y c (fun r i => f r [] i)
  | b::t, y, c, f => f (b::t) y c

theorem pop_nonneg (t y : Word) (c : Phase) {f : Payoff} (h : ∀ x z i, 0 ≤ f x z i) :
    0 ≤ pop t y c f := by
  cases t with
  | nil => exact handoff_nonneg y c fun r i => h r [] i
  | cons => exact h _ _ _

theorem pop_sum (t y : Word) (c : Phase) (f : Letter → Payoff)
    (g : Payoff) (h : ∀ x z i, (∑ a, f a x z i) ≤ rate * g x z i) :
    (∑ a, pop t y c (f a)) ≤ rate * pop t y c g := by
  cases t with
  | nil =>
    exact handoff_sum y c (fun a r i => f a r [] i) (fun r i => g r [] i)
      fun r i => h r [] i
  | cons => exact h _ _ _

variable (P : Potential)

def run (w : Word) : Word → Payoff
  | [] => fun x y _ => P.fee w (x ++ y)
  | a::u => fun x y c => match x with
    | [] => 0
    | b::t => beta * (run w u (b::t) (y ++ [a]) c +
        if a = b then pop t y c (run w u) else 0)

theorem run_nonneg (w u x y : Word) (c : Phase) : 0 ≤ run P w u x y c := by
  induction u generalizing x y c with
  | nil => exact P.nonneg _ _
  | cons a u ih =>
    cases x with
    | nil => exact le_rfl
    | cons b t =>
      rw [run]
      refine mul_nonneg beta_pos.le (add_nonneg (ih _ _ _) ?_)
      split
      · exact pop_nonneg t y c ih
      · exact le_rfl

/-- This is exactly the condition needed at a replacement. -/
def Stable : Prop :=
  ∀ w q, reset q (P.fee w) ≤ P.fee w q

theorem stable_table {S : Type} {T : Table S} (h : T.Valid) : Stable h.potential :=
  reset_fee h

variable {P}

theorem pop_fee (h : Stable P) (t y w : Word) (c : Phase) :
    pop t y c (run P w []) ≤ P.fee w (t ++ y) := by
  cases t with
  | nil =>
    simp only [pop, run, List.append_nil, List.nil_append, handoff]
    split
    · exact h _ _
    · exact le_rfl
  | cons => exact le_rfl

theorem run_growth (h : Stable P) (w u x y : Word) (c : Phase) :
    (∑ a : Letter, run P (w ++ [a]) (u ++ [a]) x y c) ≤ rate * run P w u x y c := by
  induction u generalizing x y c with
  | nil =>
    cases x with
    | nil =>
      simp only [List.nil_append, run, sum_const_zero]
      exact mul_nonneg rate_pos.le (P.nonneg _ _)
    | cons b t =>
      simp only [List.nil_append, run, ← mul_sum, sum_add_distrib, sum_ite_eq',
        mem_univ, ite_eq_left, List.cons_append, ← List.append_assoc]
      rw [← rate_eq, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ beta_pos.le
      exact (add_le_add le_rfl (pop_fee h t y (w ++ [b]) c)).trans (P.inner w b (t ++ y))
  | cons a u ih =>
    cases x with
    | nil => simp [run]
    | cons b t =>
      simp only [List.cons_append, run, ← mul_sum, sum_add_distrib]
      rw [mul_left_comm rate beta, mul_add rate]
      apply mul_le_mul_of_nonneg_left _ beta_pos.le
      refine add_le_add (ih _ _ _) ?_
      by_cases he : a = b
      · simp only [ite_eq_left he]
        exact pop_sum t y c (fun z => run P (w ++ [z]) (u ++ [z])) (run P w u) ih
      · simp [he]

variable (P)

/-- Start at each position, averaging the K phases there. -/
def cost (w : Word) : Word → ℚ
  | [] => 0
  | a::u => (∑ c : Phase, run P w u [a] [] c) / K + cost w u

def score (w : Word) := P.budget w - cost P w w

theorem cost_nonneg (w u : Word) : 0 ≤ cost P w u := by
  induction u with
  | nil => exact le_rfl
  | cons a u ih =>
    rw [cost]
    exact add_nonneg (div_nonneg (sum_nonneg fun c _ => run_nonneg P _ _ _ _ c)
      (by positivity)) ih

variable {P}

theorem cost_growth (h : Stable P) (w u : Word) :
    (∑ a : Letter, cost P (w ++ [a]) (u ++ [a])) ≤
      (∑ a : Letter, P.fee (w ++ [a]) [a]) + rate * cost P w u := by
  induction u with
  | nil => simp [cost, run, Phase, K]
  | cons b u ih =>
    simp only [List.cons_append, cost, sum_add_distrib, div_eq_mul_inv, ← sum_mul]
    rw [mul_add rate, ← add_assoc, add_comm (∑ _ : Letter, _), add_assoc]
    refine add_le_add ?_ ih
    rw [sum_comm, ← mul_assoc, mul_sum]
    exact mul_le_mul_of_nonneg_right (sum_le_sum fun c _ => run_growth h w u [b] [] c)
      (by positivity)

theorem growth (h : Stable P) (w : Word) :
    rate * score P w ≤ ∑ a : Letter, score P (w ++ [a]) := by
  have ho := P.outer w
  rw [sum_sub_distrib] at ho
  rw [score, mul_sub]
  simp only [score, sum_sub_distrib]
  linarith [cost_growth h w w]

end
end ShuffleSquare.Generations
