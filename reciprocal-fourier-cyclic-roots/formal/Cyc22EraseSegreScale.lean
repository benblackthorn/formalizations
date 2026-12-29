module

public import Cyc22EraseSegreFraction
public import Cyc22EraseSegreSubstitute

public section

/- Reverse direction, factoring through the section open BEFORE
   passing to the special algebra. Target algebras may have nilpotents. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane
open scoped BigOperators Classical

variable {R T P : Type} [CommRing R] [Algebra ℂ R] [CommRing T] [Algebra ℂ T]
variable [CommRing P] [Algebra ℂ P]
variable {q : ℂ} {d : Plane} {m : SegreFamily q R}

/-- Common scaling of the radial coordinate and both matrices of a Segre family. -/
@[expose] def rescale (m : SegreFamily q R) (a : R) : SegreFamily q R where
  s := m.s
  g := a * m.g
  F i j := a * m.F i j
  H i j := a * m.H i j
  μ := m.μ
  ν := m.ν
  balanced := m.balanced
  time i := by rw [m.time,mul_assoc]
  freq j := by
    calc
      _ = a * fwd q (fun i => m.H i j) j := by
        rw [fwd,fwd,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_left_comm]
      _ = _ := by rw [m.freq,← mul_assoc]
  annihilate i j := by
    calc
      _ = a * (m.F i j + dual q (m.H i) j) := by
        rw [mul_add,dual,dual,Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro l _
        rw [mul_left_comm]
      _ = 0 := by rw [m.annihilate,mul_zero]
  minor L I i j := by
    calc
      _ = a^2 * (m.F i I * m.F L j) := by ring
      _ = _ := by rw [m.minor]; ring
  mixed L I i j := by
    calc
      _ = a^2 * (m.F i I * m.H L j) := by ring
      _ = _ := by rw [m.mixed]; ring

theorem rescale_regular {a b : R} (inv : a * b = 1) (reg : RegularAt m.g) :
    RegularAt (rescale m a).g := by
  intro y hy
  change a * m.g * y = 0 at hy
  apply reg
  calc
    _ = a*b*(m.g*y) := by rw [inv,one_mul]
    _ = b*(a*m.g*y) := by ring
    _ = 0 := by rw [hy,mul_zero]

theorem rescale_reference (ρ : R →ₐ[ℂ] T) (a : T)
    (coeff : G × G → ℂ) (inv : a * ρ (reference m.F coeff) = 1) :
    reference (rescale (m.push ρ) a).F coeff = 1 := by
  rw [← inv]
  simp only [reference,map_sum,map_mul,ρ.commutes,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change algebraMap ℂ T (coeff i) * (a * ρ (m.F i.1 i.2)) =
    a * (algebraMap ℂ T (coeff i) * ρ (m.F i.1 i.2))
  rw [mul_left_comm]

theorem normalize_map (mu : d.μ = m.μ) (nu : d.ν = m.ν) (reg : RegularAt m.g)
    (χ : R →ₐ[ℂ] P) (hz : χ m.s = 0) (v : P) (hv : v * χ (reference m.F d.coeff) = 1) :
    ∃ p : d.Special q →ₐ[ℂ] P, ∀ i j, p (d.F q i j) = v * χ (m.F i j) := by
  let D := reference m.F d.coeff
  rcases canonicalOpen D with @⟨A,ringA,algA,ρ,loc⟩
  let : CommRing A := ringA
  let : Algebra ℂ A := algA
  obtain ⟨a,ha⟩ := loc.unit
  obtain ⟨t,read⟩ := open_lift loc χ v hv
  let N := rescale (m.push ρ) a
  have at_s : t N.s = 0 := (read m.s).trans hz
  have value : t a = v := by
    calc
      _ = t a * (v * χ D) := by rw [show v * χ D = 1 from hv,mul_one]
      _ = v * t (a * ρ D) := by rw [map_mul,read]; ring
      _ = v := by rw [ha,map_one,mul_one]
  have ok : RegularAt N.g :=
    rescale_regular (m := m.push ρ) ha (principal_regular loc reg)
  obtain ⟨p,image⟩ := read_special (d := d) (m := N) mu nu
    (rescale_reference (m := m) ρ a d.coeff ha) ok t at_s
  refine ⟨p,?_⟩
  intro i j
  rw [image]
  change t (a * ρ (m.F i j)) = _
  rw [map_mul,value,read]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane
end
