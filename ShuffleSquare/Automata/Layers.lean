module

public import ShuffleSquare.Automata.Graph

@[expose] public section

/-!
# One layer of vertices for each nonempty suffix

To finish a generation, label a new vertex by an old vertex and a
nonempty suffix of the block. An emitted letter shortens this suffix.
A pop shortens it too, but makes no output, so we fold the corresponding
sum of edges into the vertex being built.
-/

namespace ShuffleSquare.Automata
open Generations Finset
noncomputable section

open scoped Classical

variable {s : Finset Vertex} {n m : ℕ} {A : Lang}

theorem Mix.step (h : Mix s n A) (hs : DAG s) (a : Letter) :
    Mix s n (step a A) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | vertex hv hl => exact ((hs _ hv).2 a).mono (by rfl) hl.le
  | add _ _ ha hb => rw [map_add]; exact .add ha hb
  | scale hr _ ha => rw [map_smul]; exact .scale hr ha

def layers (s : Finset Vertex) : Word → Finset Vertex
  | [] => ∅
  | a::u => (s.image fun v => (u.length, finish (a::u) v.2)) ∪ layers s u

theorem layer_count (s : Finset Vertex) (u : Word) :
    (layers s u).card ≤ u.length * s.card := by
  induction u with
  | nil => simp [layers]
  | cons a u ih =>
    rw [layers, List.length_cons, Nat.succ_mul, add_comm]
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le ih)

theorem lower_subset (s : Finset Vertex) (a : Letter) (u : Word) :
    layers s u ⊆ layers s (a::u) := by
  rw [layers]
  exact subset_union_right

theorem Mix.layer (h : Mix s n A) (a : Letter) (u : Word) :
    Mix (layers s (a::u)) (u.length+1) (finish (a::u) A) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | @vertex v hv _ =>
    refine Mix.vertex (v := (u.length, finish (a::u) v.2)) ?_ (Nat.lt_succ_self _)
    rw [layers]
    exact mem_union.mpr (.inl (mem_image_of_mem _ hv))
  | add _ _ ha hb => rw [map_add]; exact .add ha hb
  | scale hr _ ha => rw [map_smul]; exact .scale hr ha

theorem step_emit (a b : Letter) (A : Lang) :
    step b (emit a A) = if b = a then A else 0 := by
  apply LinearMap.ext
  intro f
  by_cases h : b = a <;> simp [h, read]
  exact map_zero A

theorem layer_edges (hs : DAG s) (h : Mix s n A) (a b : Letter) (u : Word) :
    Mix (layers s (a::u)) u.length (step b (finish (a::u) A)) := by
  induction u generalizing A a with
  | nil =>
    have he : step b (single []) = 0 := LinearMap.ext fun _ => rfl
    rw [finish_one, map_smul, he, smul_zero]
    exact .zero
  | cons d u ih =>
    rw [finish_cons, map_add, step_emit]
    refine Mix.add ?_ ?_
    · split
      · exact (h.layer d u).mono (lower_subset s a _) le_rfl
      · exact .zero
    · exact (ih (h.step hs a) d).mono (lower_subset s a _) (Nat.le_succ _)

theorem DAG.layers (hs : DAG s) (u : Word) : DAG (layers s u) := by
  induction u with
  | nil => simp [Automata.layers, DAG]
  | cons a u ih =>
    intro v hv
    rw [Automata.layers] at hv
    rcases mem_union.mp hv with h | h
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
      exact ⟨((hs x hx).1).finish _, fun b =>
        layer_edges hs (.vertex hx (Nat.lt_succ_self _)) a b u⟩
    · exact ⟨(ih v h).1, fun b => ((ih v h).2 b).mono (lower_subset s a u) le_rfl⟩

/-- The block length bounds the number of new vertices per input vertex. -/
theorem Fits.finish (ha : Fits n m A) (u : Word) :
    Fits u.length (u.length * m) (finish u A) := by
  obtain ⟨s, hs, hg, h⟩ := ha
  refine ⟨layers s u, (layer_count s u).trans (Nat.mul_le_mul_left _ hs), hg.layers u, ?_⟩
  cases u with
  | nil => exact .zero
  | cons a u => exact (h.layer a u).mono (by rfl) (Nat.le_succ _)

end
end ShuffleSquare.Automata
