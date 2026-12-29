module

public import Cyc22TinyPivot

public section

noncomputable section
namespace Cyc22Tiny11

open scoped BigOperators Classical

variable {K : Type} [Field K]

/-- In the adjusted array only the second column of a paired key is changed:
    its entry after reduction is the original row bit times the key character.
    Missing sites have zero coefficients, not new unconstrained coordinates. -/
@[expose] def adjusted (z : K) (V : Layers) (c : Bool → F → K) (b : Bool) (a : F) : K :=
  (∑ t : F, entry z a t * c false t) +
  (∑ t : F, (if V false t then (if b then entry z a t else 0)
              else entry z a t) * c true t)

/-- The coefficients of the part of an adjusted row that is independent of the row bit. -/
@[expose] def initial (V : Layers) (c : Bool → F → K) (t : F) : K :=
  c false t + (if V false t then 0 else c true t)

private def extra (V : Layers) (c : Bool → F → K) (t : F) : K :=
  if V false t then c true t else 0

private theorem split_row (z : K) (V : Layers) (c : Bool → F → K)
    (b : Bool) (a : F) :
    adjusted z V c b a = transform z (initial V c) a +
      (if b then transform z (extra V c) a else 0) := by
  have push (f : F → K) :
      (if b then ∑ t : F, f t else 0) = ∑ t : F, if b then f t else 0 := by
    cases b <;> simp
  unfold adjusted transform
  rw [push,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : V false t <;> cases b <;> simp [initial,extra,h,mul_add]

theorem Place.adjusted_kernel (P : Place K) (V A : Layers)
    (lower : Picks (twins V) (twins A)) (upper : Picks (missing A) (missing V))
    (c : Bool → F → K) (cold : ∀ b t, ¬ V b t → c b t = 0)
    (law : ∀ b a, A b a → adjusted P.z V c b a = 0) : c = 0 := by
  have hu : Inside (occurs V) (initial V c) := by
    intro t ht
    have h0 : ¬ V false t := fun h => ht (Or.inl h)
    have h1 : ¬ V true t := fun h => ht (Or.inr h)
    simp [initial,h0,cold false t h0,cold true t h1]
  have hv : Inside (twins V) (extra V c) := by
    intro t ht
    by_cases h0 : V false t
    · have h1 : ¬ V true t := fun h => ht ⟨h0,h⟩
      simp [extra,h0,cold true t h1]
    · simp [extra,h0]
  have rows (b : Bool) (a : F) (h : A b a) :
      transform P.z (initial V c) a + (if b then transform P.z (extra V c) a else 0) = 0 :=
    (split_row P.z V c b a).symm.trans (law b a h)
  obtain ⟨u,v⟩ := P.pivot V A lower upper _ _ hu hv rows
  funext b t
  change c b t = 0
  cases b with
  | false =>
    by_cases h : V false t
    · simpa [initial,h] using congrFun u t
    · exact cold false t h
  | true =>
    by_cases h : V false t
    · simpa [extra,h] using congrFun v t
    · simpa [initial,h,cold false t h] using congrFun u t

end Cyc22Tiny11
end
