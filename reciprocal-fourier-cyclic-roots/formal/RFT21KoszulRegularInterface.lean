module

public import RFT21KoszulRangeInterface

public section

/- The distinguished row is ordered first in f and imposed last.
   This statement makes the regular auxiliary list a visible input. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Koszul

variable {R : Type*} [CommRing R] {n r : ℕ} {I : Ideal R} {g : R}

theorem Witness.insert {f : Fin n → R}
    (mem : g ∈ generators f) (reg : RegularAt I g)
    (rest : Witness f (enlarge I g) r) : Witness f I (r+1) := by
  obtain ⟨a,ha⟩ := (in_generators f g).mp mem
  exact Witness.step g a ha reg rest

theorem regular_row {f : Fin (n+1) → R}
    (w : Witness f ⊥ (n+1)) : RegularAt (generators (tail f)) (f 0) := by
  intro t ht
  obtain ⟨b,hb⟩ := (in_generators _ _).mp ht
  let a := prepend (-t) b
  have zero : dot f a = 0 := by
    unfold a
    rw [dot_cons,hb,mul_neg,neg_add_cancel]
  have rel : dot f a ∈ (⊥ : Ideal R) := by
    rw [zero]
    exact (⊥ : Ideal R).zero_mem
  obtain ⟨v,hv⟩ := syzygy w a rel
  have h : -t + dot (tail f) v = 0 := by
    have h' : a 0 + dot (tail f) v = 0 := by simpa using hv
    exact h'
  apply (in_generators _ _).mpr
  refine ⟨v,?_⟩
  calc
    _ = t + (-t + dot (tail f) v) := by ring
    _ = t := by rw [h,add_zero]

theorem injective_quotient (h : RegularAt I g) :
    Function.Injective (fun z : R ⧸ I => Ideal.Quotient.mk I g * z) := by
  intro x y he
  obtain ⟨t,ht⟩ := Ideal.Quotient.mkₐ_surjective (R₁:=R) I (x-y)
  change Ideal.Quotient.mk I t = x-y at ht
  change Ideal.Quotient.mk I g * x = Ideal.Quotient.mk I g * y at he
  have vanish : Ideal.Quotient.mk I (g*t) = 0 := by
    rw [map_mul,ht,mul_sub,he,sub_self]
  have member := h t (Ideal.Quotient.eq_zero_iff_mem.mp vanish)
  exact sub_eq_zero.mp (ht.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr member))

end Koszul
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
