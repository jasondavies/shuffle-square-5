module

public import ShuffleSquare.Packed.Transitions

@[expose] public section

/-! The packed integer comparison implies every unpacked inequality. -/

namespace ShuffleSquare.Packed

theorem Row.inner_sound {r : Row} {t : Letter → Row}
    (ok : r.inner t = true) (maj : ∀ a, (t a).majorizes = true) (d : View) (u : View)
    (hu : u ∈ d.pops) : r.Inequality t d (r.after t d.front u) := by
  simp only [inner, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, hm⟩ := ok
  cases d with
  | empty => simp [View.pops] at hu
  | one a =>
    simp [View.pops] at hu
    subst u
    exact one_ok h₁ a
  | two a b =>
    simp [View.pops] at hu
    subst u
    exact two_ok h₂ a b
  | three a b c =>
    simp [View.pops] at hu
    subst u
    exact three_ok h₃ a b c
  | four a b c d =>
    simp [View.pops] at hu
    subst u
    exact four_ok h₄ a b c d
  | five a b c d e =>
    simp [View.pops] at hu
    subst u
    exact five_ok h₅ a b c d e
  | many h a b c z =>
    have hpop := bound_pop (maj a) (r.perm a) h a b c z u hu
    exact le_trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ hpop))
      (many_ok hm h a b c z)

private theorem perm_ok {p : Ren} (h : injectiveCheck p = true) :
    Function.Bijective p := by
  simp only [injectiveCheck, List.all_eq_true, List.mem_finRange, forall_const,
    decide_eq_true_eq] at h
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b => h a b, rfl⟩

/-- The encoder is free to supply arbitrary naturals. This theorem uses
only the inequalities verified on those naturals. -/
theorem valid {w : Rows} (ok : ∀ s, checkAt w s = true) : (table w).Valid := by
  simp only [checkAt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, forall_const] at ok
  refine ⟨(ok 0).1.1.1.1.1, fun s => (ok s).1.1.1.1.2,
    fun s a => perm_ok ((ok s).1.1.1.2 a), ?_, ?_⟩
  · intro s
    have ho := (ok s).1.1.2
    simp only [Row.initial, decide_eq_true_eq, plusFive_eq] at ho
    exact ho
  · intro s d u hu
    exact Row.inner_sound (ok s).2 (fun a => (ok ((w s).next a)).1.2) d u hu

end ShuffleSquare.Packed
