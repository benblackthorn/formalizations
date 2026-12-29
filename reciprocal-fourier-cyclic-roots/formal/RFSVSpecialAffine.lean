module

public import RFSVSpecialReduction

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

open Polynomial Koszul

variable {k ι : Type*} [Field k] (F H : ι → MvPolynomial ι k) (ε : k)

theorem read_write (y : Fixed F H ε) :
    readLevel F H ε (writeLevel F H ε y) = y := by
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  change readLevel F H ε (writeLevel F H ε (fixedClass F H ε g)) = _
  rw [writeLevel_mk, readLevel_mk, down_up]

theorem write_read (x : AtLevel ε (Total F H)) :
    writeLevel F H ε (readLevel F H ε x) = x := by
  obtain ⟨r, rfl⟩ := level_surjective F H ε x
  rw [readLevel_mk, writeLevel_mk, level_fixed]

theorem read_constant (c : k) :
    readLevel F H ε (algebraMap k (AtLevel ε (Total F H)) c) =
      algebraMap k (Fixed F H ε) c := by
  change readLevel F H ε (levelClass F H ε (MvPolynomial.C (C c))) =
    fixedClass F H ε (MvPolynomial.C c)
  have h : up (MvPolynomial.C c : MvPolynomial ι k) = MvPolynomial.C (C c) :=
    MvPolynomial.map_C C c
  rw [← h, readLevel_mk, down_up]

/-- Specialization of the entire quotient, before choosing any root. -/
noncomputable def affine :
    AtLevel ε (Total F H) ≃ₐ[k] Fixed F H ε where
  toFun := readLevel F H ε
  invFun := writeLevel F H ε
  map_add' := _root_.map_add (readLevel F H ε)
  map_mul' := _root_.map_mul (readLevel F H ε)
  left_inv := write_read F H ε
  right_inv := read_write F H ε
  map_smul' c x := by
    rw [Algebra.smul_def, map_mul, read_constant]
    exact (Algebra.smul_def c (readLevel F H ε x)).symm

theorem affine_mk (r : MvPolynomial ι k[X]) :
    affine F H ε (levelClass F H ε r) = fixedClass F H ε (down ε r) :=
  readLevel_mk F H ε r

theorem affine_symm_mk (g : MvPolynomial ι k) :
    (affine F H ε).symm (fixedClass F H ε g) = levelClass F H ε (up g) :=
  writeLevel_mk F H ε g

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special
