module

public import Cyc22EraseSegrePencilRaw

public section

namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
namespace Plane.Interior.Spread.Pencil
open scoped BigOperators Classical
noncomputable section

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {q : ℂ} {s : R} {X Y T : G → R}

theorem lift_rows (h : PencilRows q s X Y T) :
    ∃ π : Family q →ₐ[ℂ] R, π (embedRaw q param) = s ∧
      (∀ i j, π ((universal q).F i j) = X i * twist s Y j) ∧
      ∀ i j, π ((universal q).H i j) = -(X i * T j) := by
  let z : Axis → R := Sum.elim (fun _ => s) (Sum.elim X (Sum.elim Y T))
  let a : Input →ₐ[ℂ] R := MvPolynomial.aeval z
  have evalX (i : Axis) : a (MvPolynomial.X i) = z i := MvPolynomial.aeval_X z i
  have rel : rawIdeal q ≤ RingHom.ker a.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change a (physicalRow q MvPolynomial.X i) = 0
    rw [physical_map,show a ∘ MvPolynomial.X = z from funext evalX]
    exact (physical_zero q z).mpr h i
  let π : Family q →ₐ[ℂ] R :=
    Ideal.Quotient.liftₐ (R₁ := ℂ) (rawIdeal q) a (fun _ hx => rel hx)
  have read (i : Axis) : π (dataAt q i) = z i := evalX i
  have ps : π (embedRaw q param) = s := read (.inl ())
  have px (i : G) : π (valX (dataAt q) i) = X i := read (.inr (.inl i))
  have py (i : G) : π (valY (dataAt q) i) = Y i := read (.inr (.inr (.inl i)))
  have pt (i : G) : π (valT (dataAt q) i) = T i := read (.inr (.inr (.inr i)))
  refine ⟨π,ps,?_,?_⟩
  · intro i j
    change π (valX (dataAt q) i * twist (embedRaw q param) (valY (dataAt q)) j) = _
    simp only [twist,map_mul,map_add,map_one,π.commutes,px,py,ps]
  · intro i j
    change π (-(valX (dataAt q) i * valT (dataAt q) j)) = _
    rw [map_neg,map_mul,px,pt]

end
end Plane.Interior.Spread.Pencil
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
