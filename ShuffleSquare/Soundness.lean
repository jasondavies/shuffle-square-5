module

public import ShuffleSquare.Infinite
public import ShuffleSquare.Scale
public import ShuffleSquare.Table

@[expose] public section

/-! ## From finite integer inequalities to the concrete queue bounds -/

namespace ShuffleSquare.Table

variable {S : Type} {T : Table S}

def value (T : Table S) (s : S) (q : Word) : ℚ :=
  phi q * T.weight s (view q)

def cost (T : Table S) (s : S) (a : Letter) (q : Word) : ℚ :=
  phi q * T.after s a (view q)

theorem Valid.outer_cost (h : T.Valid) (s : S) :
    rate * T.value s [] ≤ ∑ a, (T.cost s a [] - T.cost s a [a]) := by
  have hh : 3537 * (T.weight s .empty : ℚ) + 500 * (∑ a, (T.after s a (.one a) : ℚ)) ≤
        1000 * ∑ a, (T.after s a .empty : ℚ) := by exact_mod_cast h.outer s
  simp only [cost, value, phi_one, show phi [] = 1 from rfl, view, one_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, rate]
  linarith

theorem Valid.inner_cost (h : T.Valid) (s : S) (b : Letter) (t : Word) :
    (∑ a, T.cost s a ((b :: t) ++ [a])) + T.cost s b t ≤ rho * T.value s (b :: t) := by
  have hi := h.inner s (view (b :: t)) (view t) (view_pop b t)
  rw [view_front] at hi
  have hh :
      (∑ a, ((view (b :: t)).pushCost a : ℚ) *
        (T.after s a ((view (b :: t)).push a) : ℚ)) +
        ((view (b :: t)).popCost : ℚ) * (T.after s b (view t) : ℚ) ≤
        707 * (T.weight s (view (b :: t)) : ℚ) := by exact_mod_cast hi
  have push (a : Letter) : 200 * T.cost s a ((b :: t) ++ [a]) =
      phi (b :: t) * (((view (b :: t)).pushCost a : ℚ) *
        (T.after s a ((view (b :: t)).push a) : ℚ)) := by
    rw [cost, view_push, ← mul_assoc, phi_push, mul_assoc]
  have pop : 200 * T.cost s b t =
      phi (b :: t) * (((view (b :: t)).popCost : ℚ) * (T.after s b (view t) : ℚ)) := by
    rw [cost, ← mul_assoc, phi_pop, mul_assoc]
  apply le_of_mul_le_mul_left _ (show (0 : ℚ) < 200 by norm_num)
  rw [mul_add, Finset.mul_sum, pop]
  simp_rw [push]
  rw [← Finset.mul_sum, ← mul_add]
  refine (mul_le_mul_of_nonneg_left hh (phi_nonneg _)).trans_eq ?_
  unfold rho value
  ring

/-- Keep the current map from the original alphabet to the names used at the
current state. The whole queue is read in these coordinates. -/
def location (T : Table S) (w : Word) : S × (Letter → Letter) :=
  w.foldl (fun (s, f) a => (T.next s (f a), T.rename s (f a) ∘ f)) (T.start, id)

theorem location_snoc (T : Table S) (w : Word) (a : Letter) :
    T.location (w ++ [a]) =
      (T.next (T.location w).1 ((T.location w).2 a),
       T.rename (T.location w).1 ((T.location w).2 a) ∘ (T.location w).2) := by
  simp [location, List.foldl_append]

theorem Valid.names (h : T.Valid) (w : Word) : Function.Bijective (T.location w).2 := by
  induction w using List.reverseRecOn with
  | nil => exact Function.bijective_id
  | append_singleton w a ih => rw [location_snoc]; exact (h.perm _ _).comp ih

def fee (T : Table S) (w q : Word) : ℚ :=
  T.value (T.location w).1 (q.map (T.location w).2)

theorem Valid.fee_snoc (h : T.Valid) (w : Word) (a : Letter) (q : Word) :
    T.fee (w ++ [a]) q = T.cost (T.location w).1 ((T.location w).2 a) (q.map (T.location w).2) := by
  rw [fee, location_snoc, value]
  simp only [← List.map_map, phi_map _ (h.perm _ _).injective, view_map, cost, after]

/-- Transfer the integer certificate to a potential on actual words. -/
def Valid.potential (h : T.Valid) : Potential where
  budget w := T.fee w []
  fee := T.fee
  start := by
    change 0 < (1 : ℚ) * (T.weight T.start .empty : ℚ)
    rw [one_mul]
    exact_mod_cast h.positive
  bound w := by
    simp only [fee, value, List.map_nil, phi, one_mul, view]
    exact_mod_cast h.bounded (T.location w).1
  nonneg w q := mul_nonneg (phi_nonneg _) (Nat.cast_nonneg _)
  terminal _ := rfl
  outer w := by
    refine (h.outer_cost (T.location w).1).trans_eq ?_
    symm
    refine Fintype.sum_bijective _ (h.names w) _ _ ?_
    intro a
    rw [h.fee_snoc, h.fee_snoc]
    rfl
  inner w b t := by
    refine le_trans ?_ (h.inner_cost (T.location w).1 ((T.location w).2 b) (t.map (T.location w).2))
    rw [h.fee_snoc w b t]
    refine le_of_eq (congrArg (· + _) ?_)
    refine Fintype.sum_bijective _ (h.names w) _ _ ?_
    intro a
    rw [h.fee_snoc, List.map_append]
    rfl

theorem Valid.conclusion (h : T.Valid) :
    (∀ n : ℕ, (3537 / 1000 : ℚ) ^ n ≤ (count n : ℚ)) ∧ (∃ f, Avoids f) :=
  ⟨h.potential.lower_bound, h.potential.stream, h.potential.avoids⟩

end ShuffleSquare.Table
