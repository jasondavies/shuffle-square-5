module

public import ShuffleSquare.Automata.Support
public import Mathlib.Data.Fintype.Prod
public import ShuffleSquare.Finite

@[expose] public section

/-!
# Profiles of queues

All queues in one replacement bucket have the same length, view and
scale. This equivalence is respected by concatenation. After a replacement
it also determines the remaining language at a vertex.
-/

namespace ShuffleSquare.Automata
open Generations Finset
noncomputable section

open scoped Classical

def Same (x y : Word) : Prop :=
  x.length = y.length ∧ view x = view y ∧ phi x = phi y

variable {x y z : Word}

theorem Same.symm (h : Same x y) : Same y x :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem Same.trans (h : Same x y) (k : Same y z) : Same x z :=
  ⟨h.1.trans k.1, h.2.1.trans k.2.1, h.2.2.trans k.2.2⟩

theorem Same.snoc (h : Same x y) (a : Letter) : Same (x ++ [a]) (y ++ [a]) := by
  refine ⟨by simp [h.1], by rw [view_push, view_push, h.2.1], ?_⟩
  match x, y with
  | [], [] => rfl
  | [], _::_ | _::_, [] => simp [Same] at h
  | b::s, c::t =>
    have he := phi_push b s a
    rw [h.2.1, h.2.2, ← phi_push c t a] at he
    exact mul_left_cancel₀ (by norm_num : (200 : ℚ) ≠ 0) he

theorem Same.append (h : Same x y) (z : Word) : Same (x ++ z) (y ++ z) := by
  induction z using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton z a ih =>
    rw [← List.append_assoc, ← List.append_assoc]
    exact ih.snoc a

private def prepend (a : Letter) : View → View
  | .empty => .one a
  | .one b => .two a b
  | .two b c => .three a b c
  | .three b c d => .four a b c d
  | .four b c d e => .five a b c d e
  | .five b c _ _ z => .many 0 a b c z
  | .many k b c _ z => .many (cap (k.val+1)) a b c z

private theorem view_cons (a : Letter) (x : Word) : view (a::x) = prepend a (view x) := by
  match x with
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] => rfl
  | b::c::d::e::f::g::t =>
    simp only [view, prepend, List.getLastD_cons, List.length_cons]
    have he : cap (t.length+1) = cap ((cap t.length).val + 1) := by
      ext
      simp only [cap]
      omega
    rw [he]

theorem Same.cons (h : Same x y) (a : Letter) : Same (a::x) (a::y) := by
  refine ⟨by simp [h.1], by rw [view_cons, view_cons, h.2.1], ?_⟩
  rw [phi, phi, h.2.2]
  match x, y with
  | [], [] => rfl
  | [], _::_ | _::_, [] => simp [Same] at h
  | b::s, c::t =>
    have he := congrArg View.front h.2.1
    rw [view_front, view_front] at he
    rw [he]
    rfl

theorem Same.prepend (h : Same x y) (z : Word) : Same (z ++ x) (z ++ y) := by
  induction z with
  | nil => exact h
  | cons a z ih => exact ih.cons a

theorem Same.fee (h : Same x y) {S : Type} {T : Table S} (hv : T.Valid) (w : Word) :
    hv.potential.fee w x = hv.potential.fee w y := by
  change T.fee w x = T.fee w y
  simp only [Table.fee, Table.value, phi_map _ (hv.names w).injective, view_map, h.2.1, h.2.2]

theorem reset_test (q x : Word) :
    reset q (test x) = if Same x q then 1 / 5^q.length else 0 := by
  by_cases h : Same x q
  · rw [ite_eq_left h, reset]
    obtain ⟨r, hr⟩ : ∃ r : Fin q.length → Letter, List.ofFn r = x := by
      rw [← h.1]
      exact ⟨x.get, List.ofFn_get _⟩
    have hm : r ∈ bucket q := mem_filter.mpr ⟨mem_univ _, by rw [hr]; exact h.2⟩
    rw [sum_eq_single_of_mem r hm, hr]
    · simp [test]
    · intro s _ hs
      simp [test, ← hr, List.ofFn_injective.eq_iff, hs]
  · rw [ite_eq_right h, reset]
    have he (r) (hr : r ∈ bucket q) : test x (List.ofFn r) = 0 := by
      refine ite_eq_right fun he => h ?_
      rw [← he]
      exact ⟨List.length_ofFn, (mem_filter.mp hr).2⟩
    rw [sum_eq_zero he, zero_div]

theorem Same.walk_replace (h : Same x y) {n : ℕ} {A : Lang} (ha : Short n A) :
    walk x (replaceAll A) = walk y (replaceAll A) := by
  refine (ha.replace.walk x).ext (ha.replace.walk y) fun z => ?_
  rw [walk_test, walk_test, replaceAll_apply, replaceAll_apply]
  congr 1
  funext q
  have eq : Same (x ++ z) q ↔ Same (y ++ z) q :=
    ⟨fun e => (h.append z).symm.trans e, fun e => (h.append z).trans e⟩
  simp only [reset_test, eq]

/-- The number of equal adjacent pairs, recording the extra power of 2. -/
def ties : Word → ℕ
  | [] => 0
  | a::t => ties t + if t.head? = some a then 1 else 0

theorem ties_le (x : Word) : ties x ≤ x.length := by
  induction x with
  | nil => exact le_rfl
  | cons a t ih =>
    rw [ties, List.length_cons]
    split <;> omega

theorem phi_eq (x : Word) : phi x = 1 / 2^(x.length + ties x) := by
  induction x with
  | nil => simp [phi, ties]
  | cons a t ih =>
    rw [ties, List.length_cons, phi, ih, factor, div_div]
    split
    · rw [show t.length + 1 + (ties t + 1) = t.length + ties t + 2 by omega,
        pow_add (2 : ℚ) _ 2]
      norm_num
    · rw [show t.length + 1 + (ties t + 0) = t.length + ties t + 1 by omega,
        pow_succ]

abbrev Profile := ℕ × View × ℕ
def profile (x : Word) : Profile := (x.length, view x, ties x)

theorem same_iff : Same x y ↔ profile x = profile y := by
  simp only [Same, profile, Prod.mk.injEq, phi_eq]
  refine ⟨fun h => ⟨h.1, h.2.1, ?_⟩, fun h => ⟨h.1, h.2.1, by rw [h.1, h.2.2]⟩⟩
  have he := h.2.2
  rw [one_div, one_div, inv_inj] at he
  have hh := (pow_right_strictMono₀ (by norm_num : (1 : ℚ) < 2)).injective he
  rw [h.1] at hh
  exact Nat.add_left_cancel hh

def alphabetFactor : ℕ := Fintype.card View

/-- At most quadratically many values of any function of a bounded
profile. In particular, this bounds the number of reset vertices. -/
theorem profile_count {α : Type} [DecidableEq α] (n : ℕ) (f : Word → α)
    (hf : ∀ x y, Same x y → f x = f y) :
    ((words n).image f).card ≤ alphabetFactor * (n+1)^2 := by
  let code := (range (n+1)) ×ˢ (univ : Finset View) ×ˢ (range (n+1))
  let g (p : Profile) := if h : ∃ x, profile x = p then f h.choose else f []
  have sub : (words n).image f ⊆ code.image g := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    refine mem_image.mpr ⟨profile x, ?_, ?_⟩
    · have hl := mem_words x |>.mp hx
      have ht := (ties_le x).trans hl
      simp [code, profile, Nat.lt_succ_of_le hl, Nat.lt_succ_of_le ht]
    · have he : ∃ y, profile y = profile x := ⟨x, rfl⟩
      simp only [g, dite_eq_left he]
      exact hf _ _ (same_iff.mpr he.choose_spec)
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  simp only [code, card_product, card_univ, card_range, alphabetFactor]
  exact le_of_eq (by ring)

end
end ShuffleSquare.Automata
