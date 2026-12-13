module

public import ShuffleSquare.Automata.Rows

@[expose] public section

/-!
# Correctness of the automaton recurrence

Sum the cost of a full future at every generation boundary in two ways.
Splitting at the next boundary gives a sum of final charges and transfers.
The row recurrence gives a sum of starting charges and the same transfers.
After cancellation, the final charges give exactly the history score.
-/

namespace ShuffleSquare.Automata
open Generations Finset
noncomputable section

private theorem triangle (n : ℕ) (f : ℕ → ℕ → ℚ) :
    (∑ t ∈ range (n+1), ∑ j ∈ range t, f j t) =
    ∑ j ∈ range (n+1), ∑ k ∈ range (n-j), f j (j+(k+1)) := by
  have hi (t) (ht : t ∈ range (n+1)) :
      range t = (range (n+1)).filter fun j => j < t := by
    ext j
    simp only [mem_filter, mem_range] at *
    omega
  rw [sum_congr rfl (fun t ht => show (∑ j ∈ range t, f j t) = _
    from congrArg (fun s => ∑ j ∈ s, f j t) (hi t ht))]
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have hj : ((range (n+1)).filter fun t => j < t) = Ico (j+1) (n+1) := by
    ext t
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [← sum_filter, hj, sum_Ico_eq_sum_range, Nat.succ_sub_succ_eq_sub]
  refine sum_congr rfl fun k _ => ?_
  rw [show j + 1 + k = j + (k + 1) by omega]

variable (P : Potential) (w : Word)

def evalCost :=
  (∑ j ∈ range (w.length+1), ∑ c : Phase, row w j c (finalPayoff P w j)) / K

def evalScore := P.budget w - evalCost P w

private theorem arrivals (t : ℕ) :
    (∑ c : Phase, row w t c (future P w (w.drop t) c)) =
      (∑ c : Phase, fresh w t (future P w (w.drop t) c)) +
        ∑ j ∈ range t, ∑ c : Phase, between P w j t c := by
  simp only [row_eq, LinearMap.add_apply, sum_add_distrib]
  simp only [incoming, map_sum, LinearMap.sum_apply]
  refine congrArg ((∑ c : Phase, fresh w t (future P w (w.drop t) c)) + ·) ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp turn]
  simp only [Equiv.symm_apply_apply, promote_future, between]

private theorem departures (j : ℕ) (hj : j ∈ range (w.length+1)) :
    (∑ c : Phase, row w j c (future P w (w.drop j) c)) =
      (∑ c : Phase, row w j c (finalPayoff P w j)) +
        ∑ k ∈ range (w.length-j), ∑ c : Phase, between P w j (j+(k+1)) c := by
  have hl := Nat.le_of_lt_succ (mem_range.mp hj)
  simp only [contributions P w j hl, sum_add_distrib]
  rw [sum_comm (s := univ) (t := range (w.length-j))]

theorem evalCost_eq : evalCost P w = cost P w w := by
  have h := (sum_congr (s₁ := range (w.length+1)) rfl
    (fun t _ => arrivals P w t)).symm.trans (sum_congr rfl (departures P w))
  simp only [sum_add_distrib] at h
  rw [triangle w.length (fun j t => ∑ c : Phase, between P w j t c)] at h
  rw [evalCost, ← add_right_cancel h, sum_range_succ']
  simp only [fresh, LinearMap.zero_apply, sum_const_zero, add_zero]
  exact starts P w w

theorem evalScore_eq : evalScore P w = Generations.score P w := by
  rw [evalScore, evalCost_eq, Generations.score]

end
end ShuffleSquare.Automata
