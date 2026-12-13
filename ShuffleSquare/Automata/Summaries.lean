module

public import ShuffleSquare.Automata.ResetGraph
public import ShuffleSquare.Automata.Cuts

@[expose] public section

/-!
# Computing profile totals and unfinished contributions

Each vertex can be summarized once by aggregating all paths with equal
profiles. For an unfinished block, only the pushed profile is needed
in addition to the vertex and current position in the block.
-/

namespace ShuffleSquare.Automata
open Generations Finset
noncomputable section

open scoped Classical
variable {s : Finset Vertex} {n : ℕ} {A : Lang}

theorem Mix.congr_apply (h : Mix s n A) {f g : Value}
    (he : ∀ v ∈ s, v.1 < n → v.2 f = v.2 g) : A f = A g := by
  induction h with
  | zero => rfl
  | vertex hv hl => exact he _ hv hl
  | add _ _ ha hb => rw [LinearMap.add_apply, LinearMap.add_apply, ha, hb]
  | scale _ _ ha => rw [LinearMap.smul_apply, LinearMap.smul_apply, ha]

theorem Mix.short (h : Mix s (n+1) A) (hs : DAG s) : Short n A := by
  induction n generalizing A with
  | zero =>
    intro f g hf
    apply h.congr_apply
    intro v hv hl
    rw [split_vertex, split_vertex _ g, hf [] le_rfl]
    refine congrArg (_ + ·) (sum_congr rfl fun a _ => ?_)
    exact ((hs _ hv).2 a).congr_apply fun _ _ hlt => by omega
  | succ n ih =>
    intro f g hf
    apply h.congr_apply
    intro v hv hl
    rw [split_vertex, split_vertex _ g, hf [] (Nat.zero_le _)]
    refine congrArg (_ + ·) (sum_congr rfl fun a _ => ?_)
    exact ih (((hs _ hv).2 a).mono (by rfl) (Nat.le_of_lt_succ hl)) _ _
      fun x hx => hf _ (Nat.succ_le_succ hx)

theorem Fits.short {m : ℕ} (h : Fits n m A) : Short n A := by
  obtain ⟨s, _, hs, ha⟩ := h
  exact ha.short hs

def profiles (n : ℕ) : Finset Profile := (words n).image profile

theorem num_profiles (n : ℕ) : (profiles n).card ≤ alphabetFactor * (n+1)^2 :=
  profile_count n profile (fun _ _ => same_iff.mp)

def representative (p : Profile) : Word :=
  if h : ∃ x, profile x = p then h.choose else []

theorem represents (x : Word) : Same (representative (profile x)) x := by
  have he : ∃ y, profile y = profile x := ⟨x, rfl⟩
  rw [representative, dite_eq_left he]
  exact same_iff.mpr he.choose_spec

def join (p q : Profile) := profile (representative p ++ representative q)

theorem join_profiles (x y : Word) : join (profile x) (profile y) = profile (x ++ y) :=
  same_iff.mp (((represents x).append _).trans ((represents y).prepend x))

def summary (A : Lang) (p : Profile) := A (fun x => if profile x = p then 1 else 0)

theorem summarize (h : Short n A) (f : Value)
    (hf : ∀ x y, Same x y → f x = f y) :
    A f = ∑ p ∈ profiles n, f (representative p) * summary A p := by
  have he : A f = A (∑ p ∈ profiles n, f (representative p) •
      (fun x => if profile x = p then (1 : ℚ) else 0)) := by
    apply h
    intro x hx
    have hm : profile x ∈ profiles n := mem_image_of_mem _ ((mem_words _).mpr hx)
    change _ = single x (∑ p ∈ profiles n, _)
    rw [map_sum]
    simp [hm, hf _ _ (represents x)]
  rw [he, map_sum]
  simp only [map_smul, smul_eq_mul, summary]

theorem summary_step (h : Short n A) (p : Profile) :
    summary A p = A (test []) * (if profile [] = p then 1 else 0) +
      ∑ a : Letter, ∑ q ∈ profiles n,
        (if join (profile [a]) q = p then 1 else 0) * summary (step a A) q := by
  rw [summary, split_vertex]
  refine congrArg (_ + ·) (sum_congr rfl fun a _ => ?_)
  rw [summarize (h.step a) _ (fun x y he => by simp [same_iff.mp (he.cons a)])]
  refine sum_congr rfl fun q _ => ?_
  rw [join, same_iff.mp ((represents [a]).append (representative q)), List.singleton_append]

theorem trail_step (P : Potential) (w : Word) (A : Lang) (a : Letter) (u y : Word) :
    A (trail P w (a::u) y) = beta *
      (A (trail P w u (y ++ [a])) + step a A (trail P w u y)) := by
  rw [trail, map_smul, map_add, smul_eq_mul, step_apply]

variable {S : Type} {T : Table S} (h : T.Valid) (w : Word)

theorem trail_same {y z : Word} (he : Same y z) (u : Word) :
    trail h.potential w u y = trail h.potential w u z := by
  induction u generalizing y z with
  | nil =>
    funext x
    simp only [trail, (he.prepend x).fee h w]
  | cons a u ih =>
    rw [trail, trail, ih (he.snoc a), ih he]

theorem trail_end (ha : Short n A) (y : Word) :
    A (trail h.potential w [] y) =
      ∑ p ∈ profiles n, trail h.potential w [] y (representative p) * summary A p := by
  apply summarize ha
  intro x z he
  have e : x = [] ↔ z = [] := by simp [← List.length_eq_zero_iff, he.1]
  simp only [trail, e, (he.append y).fee h w]

end
end ShuffleSquare.Automata
