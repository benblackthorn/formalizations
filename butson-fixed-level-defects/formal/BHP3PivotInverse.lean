module

public import BHP3PivotChart

public section

/- The coordinates on the final free subset literally invert the
solution map, including the empty case. No nullity assumption. -/
namespace BHP3Rect.Pivot

variable {R I K L V : Type} [Fintype I] [DecidableEq I] [Field K] [Field L]
  [AddCommGroup V] [Module L V]

/-- Extend a function from the finite set by zero outside it. -/
private def put (s : Finset I) (f : ↥s → L) (i : I) : L :=
  if h : i ∈ s then f ⟨i,h⟩ else 0

/-- Restrict the ambient coordinate vector to the selected finite set. -/
private def takeAt (s : Finset I) (x : I → L) (i : ↥s) : L := x i.val

variable {M : R → I → K} {r : Finset R} {s : Finset I} {E : I → I → K}

omit [Fintype I] in
private theorem expand_put (h : Free s E) (σ : K →+* L) (f : ↥s → L) :
    takeAt s (expand σ s E (put s f)) = f := by
  funext i
  rw [takeAt,free_read h σ _ i.property,put,dite_eq_left i.property]

omit [Fintype I] in
private theorem put_take (σ : K →+* L) {x : I → L} (hx : expand σ s E x = x) :
    expand σ s E (put s (takeAt s x)) = x := by
  refine Eq.trans (same_free σ ?_) hx
  intro j hj
  rw [put,dite_eq_left hj]; rfl

/-- Identify the specified solution space with its independent coordinates. -/
noncomputable def coordinates (h : Charts M r s E) (σ : K →+* L)
    (e : V ≃ₗ[L] (I → L)) (T : Submodule L V)
    (ht : ∀ x, x ∈ T ↔ ∀ j ∈ r, dot σ (M j) (e x) = 0) :
    T ≃ₗ[L] (↥s → L) where
  toFun x := takeAt s (e x.val)
  invFun f := ⟨e.symm (expand σ s E (put s f)),(ht _).mpr (by
    rw [e.apply_symm_apply]
    exact (h.2 L σ _).mpr (free_twice h.1 σ _))⟩
  left_inv x := by
    apply Subtype.ext
    apply e.injective
    change e (e.symm (expand σ s E (put s (takeAt s (e x.val))))) = e x.val
    rw [e.apply_symm_apply]
    exact put_take σ ((h.2 L σ _).mp ((ht _).mp x.property))
  right_inv f := by
    change takeAt s (e (e.symm (expand σ s E (put s f)))) = f
    rw [e.apply_symm_apply]
    exact expand_put h.1 σ f
  map_add' x y := congrArg (takeAt s) (map_add e x.val y.val)
  map_smul' c x := congrArg (takeAt s) (map_smul e c x.val)

end BHP3Rect.Pivot
