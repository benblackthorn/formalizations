module

public import RFT31TwinGain
public import RFT31EdgeRows
public import RFT31BoundedResult
public import Mathlib.Data.Fintype.Pi

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Twin

open BoundaryFibre

variable {I K : Type} [Fintype I] [Fintype K]
  {A B : K → I → ℂ} {w : K → ℂ} {o : I} {x : I → ℂ}
  {k l : K} {q : Slots I}

open MvPolynomial

/-- Product of two transform rows on distinct polynomial variable families. -/
noncomputable abbrev crossPoly (A B : K → I → ℂ) (k l : K) :
    MvPolynomial (I ⊕ I) ℂ :=
  (∑ i : I, C (A k i) * X (.inl i)) * (∑ i : I, C (B l i) * X (.inr i))

omit [Fintype K] in
theorem crossValue (x : I → ℂ) (A B : K → I → ℂ) (k l : K) :
    aeval (paired x) (crossPoly A B k l) = mixed A B k l x := by
  simp [crossPoly,paired,mixed,BoundaryFibre.read]

theorem finiteProduct (hw : w k ≠ 0) (hs : separates A B w o k l) :
    (mixed A B k l '' fibre A B w o).Finite := by
  obtain ⟨R,hR⟩ := uniformBound hw hs
  have hb : ∀ p ∈ Reading.zeros (equations A B w o), ‖aeval p (crossPoly A B k l)‖ ≤ R := by
    intro p hp
    obtain ⟨hx,he⟩ := recover (show p ∈ Rect.points (equations A B w o) ℂ from hp)
    have h := hR _ hx
    rw [← crossValue,he] at h
    exact h
  apply (Reading.finiteValues _ _ R hb).subset
  rintro z ⟨x,hx,rfl⟩
  exact ⟨paired x,paired_mem hx,crossValue _ _ _ _ _⟩

/-- Mixed transform products selected by the frequency assignment. -/
noncomputable abbrev tuple (A B : K → I → ℂ) (l : K → K) (x : I → ℂ) :=
  fun k => mixed A B k (l k) x

theorem finiteTuple (hw : ∀ k, w k ≠ 0) (l : K → K)
    (hs : ∀ k, separates A B w o k (l k)) :
    (tuple A B l '' fibre A B w o).Finite := by
  apply (Set.Finite.pi' (t := fun k => mixed A B k (l k) '' fibre A B w o)
    (fun k => finiteProduct (hw k) (hs k))).subset
  rintro z ⟨x,hx,rfl⟩ k
  exact ⟨x,hx,rfl⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.Twin
