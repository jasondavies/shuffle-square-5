module

public import ShuffleSquare.Packed.Check

@[expose] public section

/-! Bounds for an actual pop, including every choice of hidden letters. -/

namespace ShuffleSquare.Packed

theorem value_of_cell {x i y j : ℕ} (hi : i < 6250) (hj : j < 6250)
    (h : cell x i = cell y j) : value x i = value y j := by
  rw [value_eq x hi, value_eq y hj, h]

namespace Row

variable {r : Row}

theorem bound_five (ok : r.majorizes = true) (a b c d e : Letter) :
    r.weight (.five a b c d e) ≤ r.bound 0 a b e := by
  obtain ⟨h, _⟩ := Bool.and_eq_true_iff.mp ok
  unfold weight bound
  refine (covers_at h (by decide) (by omega)).trans_eq ?_
  apply value_of_cell (by omega) (by simp; omega)
  simpa using lift₅_at r.upper a b c d e

theorem bound_long (ok : r.majorizes = true) (h : Fin 7) (a b c d : Letter) :
    r.weight (.many h a b c d) ≤ r.bound (cap (h.val + 1)) a b d := by
  obtain ⟨_, hg⟩ := Bool.and_eq_true_iff.mp ok
  unfold weight bound
  refine (covers_at hg (by decide) (by omega)).trans_eq ?_
  apply value_of_cell (by omega) (by omega)
  rw [lift₄_at, higher_at _ _ h (by omega)]

theorem bound_pop (ok : r.majorizes = true) (p : Ren) (h : Fin 7) (a b c z : Letter)
    (u : View) (hu : u ∈ (View.many h a b c z).pops) :
    r.weight (u.map p) ≤ r.bound h (p b) (p c) (p z) := by
  rw [View.pops] at hu
  split at hu
  · rename_i he
    subst h
    obtain ⟨d, _, hm⟩ := List.mem_flatMap.mp hu
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hm
    exact bound_five ok _ _ _ _ _
  · rename_i he
    rcases List.mem_append.mp hu with hlow | hcap
    · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hlow
      have hh : cap ((cap (h.val - 1)).val + 1) = h := by
        ext; simp only [cap]; omega
      have ht := bound_long ok (cap (h.val - 1)) (p b) (p c) (p d) (p z)
      rw [hh] at ht
      exact ht
    · split at hcap
      · rename_i eq
        subst h
        obtain ⟨d, _, rfl⟩ := List.mem_map.mp hcap
        exact bound_long ok 6 _ _ _ _
      · simp at hcap

end Row
end ShuffleSquare.Packed
