module

public import ShuffleSquare.Automata.Profiles
public import ShuffleSquare.Automata.Graph

@[expose] public section

/-!
# A quadratic graph after a replacement

The state after reading a prefix is its profile. Its terminal weight
is the mass of that bucket divided by five to the prefix length.
-/

namespace ShuffleSquare.Automata
open Generations Finset
noncomputable section

open scoped Classical

def resetVertex (n : ℕ) (A : Lang) (x : Word) : Vertex :=
  (n - x.length, walk x (replaceAll A))

def resetGraph (n : ℕ) (A : Lang) : Finset Vertex :=
  (words n).image (resetVertex n A)

variable {n : ℕ} {A : Lang}

theorem reset_terminal (n : ℕ) (A : Lang) (x : Word) :
    (resetVertex n A x).2 (test []) =
      A (fun q => if profile x = profile q then 1 else 0) / 5^x.length := by
  simp only [resetVertex, walk_test, List.append_nil, replaceAll_apply]
  rw [div_eq_inv_mul, ← smul_eq_mul, ← map_smul]
  congr 1
  funext q
  rw [reset_test, Pi.smul_apply, smul_eq_mul]
  by_cases h : Same x q
  · simp [h, same_iff.mp h, h.1]
  · simp [h, mt same_iff.mpr h]

theorem reset_size (h : Short n A) :
    (resetGraph n A).card ≤ alphabetFactor * (n+1)^2 := by
  refine profile_count n (resetVertex n A) ?_
  intro x y he
  simp only [resetVertex, he.1, he.walk_replace h]

theorem Positive.replace (h : Positive A) : Positive (replaceAll A) :=
  fun _ hf => h _ (fun _ => reset_nonneg hf)

theorem reset_dag (h : Short n A) (hp : Positive A) : DAG (resetGraph n A) := by
  intro v hv
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
  refine ⟨hp.replace.walk x, fun a => ?_⟩
  simp only [resetVertex, ← walk_snoc]
  by_cases hl : (x ++ [a]).length ≤ n
  · refine Mix.vertex (v := resetVertex n A (x ++ [a])) ?_ ?_
    · exact mem_image_of_mem _ ((mem_words _).mpr hl)
    · simp only [resetVertex, List.length_append, List.length_singleton] at hl ⊢
      omega
  · rw [h.replace.too_long (Nat.lt_of_not_ge hl)]
    exact .zero

theorem fits_reset (h : Short n A) (hp : Positive A) :
    Fits n (alphabetFactor * (n+1)^2) (replaceAll A) := by
  refine ⟨resetGraph n A, reset_size h, reset_dag h hp, ?_⟩
  refine Mix.vertex (v := resetVertex n A []) ?_ ?_
  · exact mem_image_of_mem _ ((mem_words _).mpr (Nat.zero_le _))
  · simp [resetVertex]

end
end ShuffleSquare.Automata
