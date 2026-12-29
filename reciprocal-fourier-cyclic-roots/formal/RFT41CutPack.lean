module

public import RFT41CutDecode

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Compactness Fibre LocalChart

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (P : Patch L) (d : I)
  {A : Type*} [CommRing A] [Algebra ℂ A]

/-- Pack the normalized coordinates, retained inverses and distinguished inverse value. -/
noncomputable abbrev pack (z : Ambient E A) (h : Old d → A) (y : A) : P.J → A :=
  Sum.elim (fun k => z (P.u k)) (fun i => if hi : i = d then y else h ⟨i, hi⟩)

omit [Fintype I] in
theorem pack_z (z : Ambient E A) (h : Old d → A) (y : A) (hg : z (L P.j) = 1) :
    location P (pack P d z h y) = z := P.at_read z hg

omit [Fintype I] in
theorem pack_y (z : Ambient E A) (h : Old d → A) (y : A) :
    P.invs (pack P d z h y) d = y := dite_eq_left rfl

omit [Fintype I] in
theorem pack_h (z : Ambient E A) (h : Old d → A) (y : A) :
    oldInv P d (pack P d z h y) = h := by
  funext i
  exact dite_eq_right i.property

theorem assemble (hj : P.j ≠ d) (f : MvPolynomial P.J ℂ)
    (z : Ambient E A) (h : Old d → A) (y : A) (hg : z (L P.j) = 1)
    (hu : ∀ i : Old d, z (old L d i) * h i = 1)
    (hc : adjusted P d hj h y = 0) (hf : MvPolynomial.aeval (pack P d z h y) f = 0) :
    ∀ q, MvPolynomial.aeval (pack P d z h y) (replaceRow P d f q) = 0 := by
  rintro (k | i)
  · have hn : (Sum.inl k : P.J) ≠ .inr d := by simp
    rw [replaceRow, ite_eq_right hn, P.polynomial_eval]
    change form L (direction P.j) (P.invs (pack P d z h y)) (P.b k) = 0
    rw [adjusted_tangent P d hj, pack_y, pack_h, hc, LinearMap.zero_apply]
  · by_cases hi : i = d
    · rw [hi, replaceRow, ite_eq_left rfl, hf]
    · have hn : (Sum.inr i : P.J) ≠ .inr d := fun h' => hi (Sum.inr.inj h')
      rw [replaceRow, ite_eq_right hn, P.polynomial_eval]
      change location P (pack P d z h y) (old L d ⟨i, hi⟩) *
        oldInv P d (pack P d z h y) ⟨i, hi⟩ - 1 = 0
      rw [pack_z P d z h y hg, pack_h, hu, sub_self]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
