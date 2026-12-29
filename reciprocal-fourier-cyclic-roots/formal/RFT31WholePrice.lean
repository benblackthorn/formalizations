module

public import RFT31WholeQuarter
public import RFT31PrimitivePrice

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed ThreePower ThreePower.Amplitude
open scoped Classical

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}
variable {A x v : ZMod n → ℂ}

/-- Complex bilinear sum with rational coefficients. -/
noncomputable abbrev qsum (f : ZMod 20 → ℤ) (B : ZMod 20 → ℂ) : ℂ :=
  ∑ j, (f j : ℂ) * B j

theorem quarter_transform (hω : IsPrimitiveRoot ω 20) (B : ZMod 20 → ℂ) :
    transform ω B 5 = qsum quarterReal B +
      character ω (5 : ZMod 20) 1 * qsum quarterImag B ∧
    transform ω B 15 = qsum quarterReal B -
      character ω (5 : ZMod 20) 1 * qsum quarterImag B := by
  constructor
  · unfold transform qsum
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [(quarter_character hω j).1, add_mul, mul_assoc]
  · unfold transform qsum
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [(quarter_character hω j).2, sub_mul, mul_assoc]

theorem norm_pair {U V i : ℂ} (hi : mass i = 1)
    (he : mass (U+i*V) = mass (U-i*V)) :
    mass (U+i*V) = mass U + mass V := by
  have h : mass (U+i*V) + mass (U-i*V) = 2*(mass U + mass (i*V)) := by
    simp only [mass,map_add,map_sub]
    ring
  rw [mass_mul,hi,one_mul] at h
  linear_combination h/2 + he/2

theorem quarter_price {B : ZMod 20 → ℂ} (hω : IsPrimitiveRoot ω 20)
    (hb : fixedOrder B 3) (he : profile ω B 5 = profile ω B 15) :
    ∃ m : ℕ, profile ω B 5 = (m : ℂ) := by
  obtain ⟨a,ha⟩ := price_nat hb quarterReal
  obtain ⟨b,hb'⟩ := price_nat hb quarterImag
  obtain ⟨h5,h15⟩ := quarter_transform hω B
  rw [profile_eq hω (fixed_torsion hb),energy,energy,h5,h15] at he
  refine ⟨a+b,?_⟩
  rw [profile_eq hω (fixed_torsion hb),energy,h5,Nat.cast_add,← ha,← hb']
  exact norm_pair (i := character ω (5 : ZMod 20) 1) (U := qsum quarterReal B)
    (V := qsum quarterImag B) (char_mass hω 5 1) he

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
