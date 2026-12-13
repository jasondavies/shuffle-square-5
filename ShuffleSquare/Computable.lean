module

public import ShuffleSquare.Soundness
public import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.EquivFin

/-!
# An effective witness

The prefix rule uses a finite table, a list of queues, and rational
comparisons. To make the last step explicit, represent nonnegative
rationals by pairs of natural numbers with positive denominator.
-/

namespace ShuffleSquare
open Primrec

deriving instance Fintype for View

noncomputable local instance : Primcodable View :=
  Primcodable.ofEquiv _ (Fintype.equivFin View)

private theorem fold {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → β → α} (a : α) (hf : Primrec₂ f) :
    Primrec (fun l : List β => l.foldl f a) :=
  list_foldl (h := fun _ p => f p.1 p.2) .id (const a)
    (hf.comp₂ (fst.comp₂ .right) (snd.comp₂ .right))

private theorem view_rec : Primrec view := by
  have hp : Primrec₂ View.push := Primrec₂.mk (dom_finite _)
  refine (fold .empty hp).of_eq fun l => ?_
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton t a ih =>
    simp only [view_push, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]

private theorem moves_rec : Primrec₂ moves := by
  refine Primrec₂.mk ?_
  refine (list_casesOn (h := fun (p : Letter × Word) (q : Letter × Word) =>
    (p.2 ++ [p.1]) :: (if p.1 = q.1 then [q.2] else [])) snd (const []) ?_).of_eq ?_
  · apply Primrec₂.mk
    exact list_cons.comp (list_concat.comp (snd.comp fst) (fst.comp fst))
      (Primrec.ite (Primrec.eq.comp (fst.comp fst) (fst.comp snd))
        (list_cons.comp (snd.comp snd) (const [])) (const []))
  · rintro ⟨a, _ | ⟨b, t⟩⟩ <;> rfl

private theorem pending_rec : Primrec pending := by
  apply fold (f := extend) []
  refine Primrec₂.mk ?_
  exact list_cons.comp (list_cons.comp snd (const []))
    (list_flatMap fst (moves_rec.comp₂ (snd.comp₂ .left) .right))

private def denom : Word → ℕ
  | [] => 1
  | a :: t => denom t * if t.head? = some a then 4 else 2

private theorem denom_pos (q : Word) : 0 < denom q := by
  induction q with
  | nil => exact Nat.one_pos
  | cons a t ih => rw [denom]; exact Nat.mul_pos ih (by split <;> decide)

private theorem phi_eq (q : Word) : phi q = 1 / (denom q : ℚ) := by
  induction q with
  | nil => simp [denom, phi]
  | cons a t ih =>
    rw [denom, phi, ih, div_div, factor]
    split <;> norm_num

private theorem denom_rec : Primrec denom := by
  refine (list_rec (h := fun (_ : Word) (p : Letter × Word × ℕ) =>
    p.2.2 * if p.2.1.head? = some p.1 then 4 else 2) .id (const 1) ?_).of_eq ?_
  · apply Primrec₂.mk
    exact nat_mul.comp (snd.comp (snd.comp snd))
      (Primrec.ite (Primrec.eq.comp (list_head?.comp (fst.comp (snd.comp snd)))
        (option_some.comp (fst.comp snd))) (const 4) (const 2))
  · intro q
    induction q with
    | nil => rfl
    | cons a q ih => rw [denom]; exact congrArg (· * _) ih

variable {m : ℕ} (T : Table (Fin m))

private theorem location_rec : Primrec T.location := by
  unfold Table.location
  apply fold
  exact Primrec₂.mk (dom_finite _)

private def numerator (w q : Word) : ℕ :=
  T.weight (T.location w).1 ((view q).map (T.location w).2)

private theorem numerator_rec : Primrec₂ (numerator T) := by
  have hp := dom_finite fun p : (Fin m × (Letter → Letter)) × View =>
    T.weight p.1.1 (p.2.map p.1.2)
  exact Primrec₂.mk (hp.comp (((location_rec T).comp fst).pair (view_rec.comp snd)))

-- Add nonnegative fractions without ever reducing them.
private def addFrac (p q : ℕ × ℕ) := (p.1 * q.2 + p.2 * q.1, p.2 * q.2)

private theorem addFrac_rec : Primrec₂ addFrac :=
  Primrec₂.mk ((nat_add.comp
    (nat_mul.comp (fst.comp fst) (snd.comp snd))
    (nat_mul.comp (snd.comp fst) (fst.comp snd))).pair
    (nat_mul.comp (snd.comp fst) (snd.comp snd)))

private def total (w : Word) (qs : List Word) : ℕ × ℕ :=
  qs.foldr (fun q acc => addFrac (numerator T w q, denom q) acc) (0, 1)

private theorem total_rec : Primrec (fun w => total T w (pending w)) := by
  refine list_foldr (h := fun w p => addFrac (numerator T w p.1, denom p.1) p.2)
    pending_rec (const (0, 1)) ?_
  apply Primrec₂.mk
  exact addFrac_rec.comp (((numerator_rec T).comp fst (fst.comp snd)).pair
    (denom_rec.comp (fst.comp snd))) (snd.comp snd)

variable {T} (h : T.Valid)

private theorem fee_eq (w q : Word) :
    h.potential.fee w q = (numerator T w q : ℚ) / denom q := by
  change T.fee w q = _
  rw [Table.fee, Table.value, phi_map _ (h.names w).injective, view_map, phi_eq]
  unfold numerator
  rw [mul_comm, ← mul_div_assoc, mul_one]

private theorem total_spec (w : Word) (qs : List Word) :
    0 < (total T w qs).2 ∧
    h.potential.charge w qs = ((total T w qs).1 : ℚ) / (total T w qs).2 := by
  induction qs with
  | nil => simp [total]
  | cons q qs ih =>
    have hq : (0 : ℚ) < denom q := by exact_mod_cast denom_pos q
    have ht : (0 : ℚ) < (total T w qs).2 := by exact_mod_cast ih.1
    have hc : total T w (q :: qs) = addFrac (numerator T w q, denom q) (total T w qs) := rfl
    rw [hc, Potential.charge_cons, fee_eq h, ih.2, div_add_div _ _ hq.ne' ht.ne']
    exact ⟨Nat.mul_pos (denom_pos _) ih.1, by simp [addFrac]⟩

private theorem positive_rec : PrimrecPred (fun w => 0 < h.potential.score w) := by
  have cost := total_rec T
  have budget := (numerator_rec T).comp Primrec.id (const [])
  refine (nat_lt.comp (fst.comp cost) (nat_mul.comp budget (snd.comp cost))).of_eq fun w => ?_
  obtain ⟨hpos, heq⟩ := total_spec h w (pending w)
  have ht : (0 : ℚ) < (total T w (pending w)).2 := by exact_mod_cast hpos
  have hb : h.potential.budget w = (numerator T w [] : ℚ) := by
    rw [← h.potential.terminal, fee_eq h, denom, Nat.cast_one, div_one]
  rw [Potential.score, sub_pos, hb, heq, div_lt_iff₀ ht]
  norm_cast

private theorem choose_rec : Primrec (Greedy.choose h.potential.score) := by
  unfold Greedy.choose
  generalize List.finRange 5 = l
  induction l with
  | nil => exact const 0
  | cons a l ih =>
    have ha := (positive_rec h).comp (list_concat.comp Primrec.id (const a))
    refine (Primrec.ite ha (const a) ih).of_eq fun w => ?_
    by_cases hp : 0 < h.potential.score (w ++ [a]) <;> simp [hp]

/-- For every valid finite table, the letter at index n of the constructed
word is a primitive recursive function of n. -/
public theorem Table.Valid.primitive : Primrec h.potential.stream := by
  have hp : Primrec (Greedy.initial h.potential.score) := by
    have step := list_concat.comp Primrec.id (choose_rec h)
    refine (nat_rec₁ [] (f := fun _ w => w ++ [Greedy.choose h.potential.score w])
      (step.comp₂ .right)).of_eq fun n => ?_
    induction n with
    | zero => rfl
    | succ n ih => simp only [ih, Greedy.initial]
  exact (choose_rec h).comp hp

end ShuffleSquare
