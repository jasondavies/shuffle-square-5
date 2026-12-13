module

public import ShuffleSquare.Automata.Support

@[expose] public section

/-!
# Acyclic weighted automata

A vertex consists of a natural number rank and its language. Starting
choices and outgoing edges are nonnegative linear combinations of vertices.
Every edge goes to a lower rank. Equality of languages is extensional, so
one can freely share a vertex occurring in several such combinations.
-/

namespace ShuffleSquare.Automata
open Generations Finset
noncomputable section

open scoped Classical

abbrev Vertex := ℕ × Lang

/-- A weighted choice from vertices of rank strictly below d. -/
inductive Mix (s : Finset Vertex) (d : ℕ) : Lang → Prop
  | zero : Mix s d 0
  | vertex {v : Vertex} (hv : v ∈ s) (hlt : v.1 < d) : Mix s d v.2
  | add {A B : Lang} (ha : Mix s d A) (hb : Mix s d B) : Mix s d (A + B)
  | scale {A : Lang} {r : ℚ} (hr : 0 ≤ r) (h : Mix s d A) : Mix s d (r • A)

def DAG (s : Finset Vertex) : Prop :=
  ∀ v ∈ s, Positive v.2 ∧ ∀ a : Letter, Mix s v.1 (step a v.2)

/-- At most m vertices, each of rank at most n when reachable. -/
def Fits (n m : ℕ) (A : Lang) : Prop :=
  ∃ s : Finset Vertex, s.card ≤ m ∧ DAG s ∧ Mix s (n+1) A

variable {s t : Finset Vertex} {i j n m r : ℕ} {A B : Lang}

theorem Mix.mono (h : Mix s i A) (hst : s ⊆ t) (hij : i ≤ j) : Mix t j A := by
  induction h with
  | zero => exact .zero
  | vertex hv hl => exact .vertex (hst hv) (lt_of_lt_of_le hl hij)
  | add _ _ ha hb => exact .add ha hb
  | scale h _ ha => exact .scale h ha

theorem Mix.positive (h : Mix s i A) (hs : DAG s) : Positive A := by
  induction h with
  | zero => exact fun _ _ => le_rfl
  | vertex hv _ => exact (hs _ hv).1
  | add _ _ ha hb => exact ha.add hb
  | scale h _ ha => exact ha.scale h

/-- Merge parallel edges. A choice needs at most one coefficient per vertex. -/
theorem Mix.weights (h : Mix s i A) :
    ∃ w : Vertex → ℚ, (∀ v, 0 ≤ w v) ∧ (∀ v, i ≤ v.1 → w v = 0) ∧
      A = ∑ v ∈ s, w v • v.2 := by
  induction h with
  | zero => exact ⟨fun _ => 0, fun _ => le_rfl, fun _ _ => rfl, by simp⟩
  | @vertex v hv hl =>
    refine ⟨fun u => if v = u then 1 else 0, fun u => ?_, fun u hu => ?_, ?_⟩
    · dsimp only; split <;> norm_num
    · have h : v ≠ u := by rintro rfl; exact hl.not_ge hu
      simp [h]
    · simp [ite_smul, hv]
  | add _ _ ha hb =>
    obtain ⟨w, hw, he, rfl⟩ := ha
    obtain ⟨v, hv, hf, rfl⟩ := hb
    exact ⟨fun u => w u + v u, fun u => add_nonneg (hw u) (hv u),
      fun u h => by simp [he u h, hf u h], by simp [add_smul, sum_add_distrib]⟩
  | @scale A r hr _ ha =>
    obtain ⟨w, hw, he, rfl⟩ := ha
    exact ⟨fun u => r * w u, fun u => mul_nonneg hr (hw u),
      fun u h => by simp [he u h], by
        apply LinearMap.ext
        intro f
        simp [LinearMap.sum_apply, mul_sum, mul_assoc]⟩

/-- The terminal weight and the five families of edges recover the language. -/
theorem split_vertex (A : Lang) (f : Value) :
    A f = A (test []) * f [] + ∑ a, step a A (fun t => f (a::t)) := by
  simp only [step_apply, ← map_sum, mul_comm (A _), ← smul_eq_mul, ← map_smul, ← map_add]
  refine congrArg A ?_
  funext x
  rw [Pi.add_apply, Pi.smul_apply]
  change _ = _ + single x (∑ a : Letter, read a fun t => f (a::t))
  rw [map_sum]
  cases x with
  | nil => simp [test, read]
  | cons b t => simp [test, read]

theorem DAG.union (hs : DAG s) (ht : DAG t) : DAG (s ∪ t) := by
  intro v hv
  rcases mem_union.mp hv with h | h
  · exact ⟨(hs v h).1, fun a => ((hs v h).2 a).mono subset_union_left le_rfl⟩
  · exact ⟨(ht v h).1, fun a => ((ht v h).2 a).mono subset_union_right le_rfl⟩

theorem Fits.enlarge (h : Fits n m A) (hl : n ≤ i) (hc : m ≤ j) : Fits i j A := by
  obtain ⟨s, hs, hg, ha⟩ := h
  exact ⟨s, hs.trans hc, hg, ha.mono (by rfl) (Nat.succ_le_succ hl)⟩

theorem Fits.positive (h : Fits n m A) : Positive A := by
  obtain ⟨s, _, hg, ha⟩ := h
  exact ha.positive hg

theorem fits_zero : Fits n m 0 :=
  ⟨∅, by simp, by simp [DAG], .zero⟩

theorem Fits.add (ha : Fits n m A) (hb : Fits n r B) : Fits n (m+r) (A+B) := by
  obtain ⟨s, hs, hg, ha⟩ := ha
  obtain ⟨t, ht, hf, hb⟩ := hb
  exact ⟨s ∪ t, (card_union_le _ _).trans (Nat.add_le_add hs ht), hg.union hf,
    .add (ha.mono subset_union_left le_rfl) (hb.mono subset_union_right le_rfl)⟩

theorem Fits.scale (ha : Fits n m A) {s : ℚ} (hs : 0 ≤ s) : Fits n m (s • A) := by
  obtain ⟨t, ht, hg, ha⟩ := ha
  exact ⟨t, ht, hg, .scale hs ha⟩

theorem fits_sum (f : ℕ → Lang) (k : ℕ) (h : ∀ i < k, Fits n m (f i)) :
    Fits n (k*m) (∑ i ∈ range k, f i) := by
  induction k with
  | zero => rw [range_zero, sum_empty]; exact fits_zero
  | succ k ih =>
    rw [sum_range_succ, Nat.succ_mul]
    exact (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))).add (h _ (Nat.lt_succ_self _))

theorem fits_letter (a : Letter) : Fits 1 2 (single [a]) := by
  let s : Finset Vertex := {(0, single []), (1, single [a])}
  refine ⟨s, (card_insert_le _ _).trans (by simp), ?_,
    Mix.vertex (v := (1, single [a])) (by simp [s]) (by simp)⟩
  intro v hv
  simp only [s, mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl
  · refine ⟨fun _ h => h _, fun b => ?_⟩
    have he : step b (single []) = 0 := LinearMap.ext fun _ => rfl
    rw [he]
    exact .zero
  · refine ⟨fun _ h => h _, fun b => ?_⟩
    by_cases he : b = a
    · have hh : step b (single [a]) = single [] := by
        apply LinearMap.ext
        simp [read, he]
      rw [hh]
      exact Mix.vertex (v := (0, single [])) (by simp [s]) (by simp)
    · have hh : step b (single [a]) = 0 := by
        apply LinearMap.ext
        simp [read, he]
      rw [hh]
      exact .zero

end
end ShuffleSquare.Automata
