module

public import ShuffleSquare.Generations.Product

@[expose] public section

/-!
# Every actual completion still exhausts the budget

A push transfers one factor of gain to the next generation. A pop pays
one factor for the old generation. At a handoff the product estimate
combines the two factors and compensates for forgetting the queue.
-/

namespace ShuffleSquare.Generations
open Finset
noncomputable section

/-- A true path from q back to the empty queue, with no replacements. -/
def Closes (q : Word) : Word → Prop
  | [] => q = []
  | a::u => ∃ r ∈ moves a q, Closes r u

variable (P : Potential) (w : Word)

theorem pays (u x y : Word) (hn : x = [] → y = []) (hc : Closes (x ++ y) u) :
    (P.budget w)^K * gain^x.length ≤ amount P w u x y * gain^y.length := by
  induction u generalizing x y with
  | nil =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hc
    simp [amount, run, P.terminal, Phase]
  | cons a u ih =>
    cases x with
    | nil =>
      rw [hn rfl] at hc
      simp [Closes, moves] at hc
    | cons b t =>
      rw [Closes, List.cons_append] at hc
      obtain ⟨q, hq, hc⟩ := hc
      rw [moves, List.mem_cons] at hq
      rcases hq with rfl | hq
      · rw [List.cons_append, List.append_assoc] at hc
        have hl := ih (b::t) (y ++ [a]) (by simp) hc
        rw [List.length_append, List.length_singleton, pow_succ' gain, ← mul_assoc,
          mul_comm _ gain] at hl
        exact hl.trans (mul_le_mul_of_nonneg_right (push_prod P w u t y b a)
          (pow_nonneg gain_pos.le _))
      · have he : a = b := by by_contra h; simp [h] at hq
        subst a
        simp at hq
        subst q
        have hpop := mul_le_mul_of_nonneg_right (pop_prod P w u t y b)
          (pow_nonneg gain_pos.le y.length)
        rw [mul_assoc] at hpop
        rw [List.length_cons, pow_succ' gain, ← mul_assoc, mul_comm _ gain, mul_assoc gain]
        refine le_trans (mul_le_mul_of_nonneg_left ?_ gain_pos.le) hpop
        cases t with
        | nil =>
          rw [List.length_nil, pow_zero, mul_one]
          apply exchange
          have hh := ih y [] (by simp) (by simpa using hc)
          simpa using hh
        | cons x xs => exact ih (x::xs) y (by simp) hc

theorem seed_pays (a : Letter) (u : Word) (hc : Closes [a] u) :
    P.budget w ≤ (∑ c : Phase, run P w u [a] [] c) / K := by
  have hv := (P.nonneg w []).trans_eq (P.terminal w)
  have hp : (P.budget w)^K ≤ amount P w u [a] [] := by
    have h := pays P w u [a] [] (by simp) hc
    rw [List.length_nil, pow_zero, mul_one, List.length_singleton, pow_one] at h
    exact (le_mul_of_one_le_right (pow_nonneg hv _) one_le_gain).trans h
  rw [le_div_iff₀ (by positivity), mul_comm]
  have hm := lower_mean univ (run P w u [a] []) (m := P.budget w)
    (fun c _ => run_nonneg P _ _ _ _ c)
  rw [card_univ, Fintype.card_fin] at hm
  exact hm hp

theorem cost_suffix (p u : Word) : cost P w u ≤ cost P w (p ++ u) := by
  induction p with
  | nil => exact le_rfl
  | cons a t ih =>
    simp only [List.cons_append, cost]
    exact ih.trans (le_add_of_nonneg_left (div_nonneg
      (sum_nonneg fun c _ => run_nonneg P _ _ _ _ c) (by positivity)))

theorem pending_pays (z u q : Word) (hq : q ∈ pending z) (hc : Closes q u) :
    P.budget w ≤ cost P w (z ++ u) := by
  induction z using List.reverseRecOn generalizing q u with
  | nil => simp at hq
  | append_singleton t a ih =>
    rw [pending_snoc, extend, List.mem_cons, List.mem_flatMap] at hq
    rw [List.append_assoc, List.singleton_append]
    rcases hq with rfl | ⟨r, hr, hm⟩
    · refine le_trans ?_ (cost_suffix P w t (a::u))
      rw [cost]
      exact (seed_pays P w a u hc).trans (le_add_of_nonneg_right (cost_nonneg P w u))
    · exact ih (a::u) r hr ⟨q, hm, hc⟩

theorem no_return (h : 0 < score P w) : [] ∉ pending w := by
  intro hm
  have hc := pending_pays P w w [] [] hm rfl
  rw [List.append_nil] at hc
  exact hc.not_gt (sub_pos.mp h)

end
end ShuffleSquare.Generations

namespace ShuffleSquare.Generations

/-- The letter-by-letter choice with periodic replacements is safe. -/
public theorem avoids {S : Type} {T : Table S} (h : T.Valid) :
    Avoids (Greedy.stream (score h.potential)) := by
  refine Greedy.avoids _ ?_ (fun w _ => growth (stable_table h) w)
    (fun w => no_return h.potential w)
  simpa [score, cost] using h.potential.start

end ShuffleSquare.Generations
