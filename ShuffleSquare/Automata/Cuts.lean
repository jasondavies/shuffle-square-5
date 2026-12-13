module

public import ShuffleSquare.Automata.Language

@[expose] public section

/-!
# Partitioning a run at the first promotion

The unfinished contribution requires a nonempty old generation at the
end of the input. All other paths have a unique first promotion. Its
cut is the final position assigned to the old generation.
-/

namespace ShuffleSquare.Automata
open Generations Finset
noncomputable section

/-- Start with a full generation, possibly empty at the final cut. -/
def future (P : Potential) (w u : Word) (c : Phase) : Value :=
  fun x => run P w u x [] c

def after (P : Potential) (w u : Word) (c : Phase) : Value :=
  fun y => handoff y c (fun r i => future P w u i r)

def active (P : Potential) (w u y : Word) (c : Phase) : Value :=
  fun x => if x = [] then 0 else run P w u x y c

/-- The payoff from runs that have no promotion during the given block. -/
def trail (P : Potential) (w : Word) : Word → Word → Value
  | [], y => fun x => if x = [] then 0 else P.fee w (x ++ y)
  | a::u, y => beta • (trail P w u (y ++ [a]) + read a (trail P w u y))

variable (P : Potential) (w : Word)

theorem active_cons (a : Letter) (u y : Word) (c : Phase) :
    active P w (a::u) y c = beta •
      (active P w u (y ++ [a]) c + read a (active P w u y c) +
       after P w u c y • test [a]) := by
  funext x
  match x with
  | [] => simp [active, read, test]
  | [b] =>
    by_cases h : a = b
    · subst b
      simp [active, after, future, read, test, run, pop]
    · simp [active, read, test, run, h, Ne.symm h]
  | b::d::t => simp [active, read, test, run, pop]

/-- Payoff for a first promotion after k+1 letters. -/
def part (u y : Word) (c : Phase) (A : Lang) (k : ℕ) :=
  beta ^ (k+1) * finish (u.take (k+1)) A
    (fun z => after P w (u.drop (k+1)) c (y ++ z))

theorem part_cons (a : Letter) (u y : Word) (c : Phase) (A : Lang)
    (k : ℕ) (hk : k < u.length) :
    part P w (a::u) y c A (k+1) =
      beta * (part P w u (y ++ [a]) c A k + part P w u y c (step a A) k) := by
  cases u with
  | nil => simp at hk
  | cons b t =>
    simp only [part, List.take_succ_cons, List.drop_succ_cons, finish_cons,
      LinearMap.add_apply, emit_apply, List.append_assoc, List.singleton_append]
    ring

theorem first_cut (u y : Word) (c : Phase) (A : Lang) :
    A (active P w u y c) = A (trail P w u y) +
      ∑ k ∈ range u.length, part P w u y c A k := by
  induction u generalizing y A with
  | nil => simp only [List.length_nil, range_zero, sum_empty, add_zero]; rfl
  | cons a u ih =>
    rw [active_cons, trail, map_smul, map_smul, map_add, map_add, map_add,
      ← step_apply, ← step_apply, ih, ih, map_smul, List.length_cons, sum_range_succ']
    have he : (∑ k ∈ range u.length, part P w (a::u) y c A (k+1)) =
        beta * ((∑ k ∈ range u.length, part P w u (y ++ [a]) c A k) +
          ∑ k ∈ range u.length, part P w u y c (step a A) k) := by
      rw [← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun k hk => part_cons P w a u y c A k (mem_range.mp hk)
    rw [he]
    simp only [part, List.take_succ_cons, List.drop_succ_cons, List.take_zero,
      List.drop_zero, finish_one, LinearMap.smul_apply, single_apply, List.append_nil,
      smul_eq_mul]
    ring

end
end ShuffleSquare.Automata
