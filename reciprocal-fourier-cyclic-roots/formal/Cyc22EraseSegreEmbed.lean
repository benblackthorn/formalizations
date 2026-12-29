module

public import Cyc22EraseSegreChart

public section

/- The interior is compared over commutative ℂ-algebras, not only points. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {q : ℂ} {d : Plane} {X D T : G → R}

/-- This is the same coefficient vector as in the section equation. -/
@[expose] def sectionValue (d : Plane) (X D : G → R) :=
  reference (fun i j => X i * D j) d.coeff

/-- Segre family with parameter zero and radial coordinate one from torus rows. -/
@[expose] def onTorus (d : Plane) (a : Rows q X D T) : SegreFamily q R where
  s := 0
  g := 1
  F i j := X i * D j
  H i j := -(X i * T j)
  μ := d.μ
  ν := d.ν
  balanced := d.balanced
  time i := by rw [a.time,zero_mul,add_zero,mul_one]
  freq j := by
    calc
      _ = -(fwd q X j * T j) := by
        rw [fwd,fwd,Finset.sum_mul,← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [a.freq j,zero_mul,add_zero,one_mul]
  annihilate i l := by
    calc
      _ = X i * (D l - dual q T l) := by
        rw [mul_sub,dual,dual,Finset.mul_sum,sub_eq_add_neg,← Finset.sum_neg_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = 0 := by rw [a.every,sub_self,mul_zero]
  minor L I i j := by ring
  mixed L I i j := by ring

theorem section_map (a : Rows q X D T) (v : R) (hv : v * sectionValue d X D = 1) :
    ∃ r : d.Special q →ₐ[ℂ] R,
      r (d.common q) = v ∧
      (∀ i j, r (d.F q i j) = v * (X i * D j)) ∧
      (∀ i j, r (d.H q i j) = v * (-(X i * T j))) := by
  let m := rescale (onTorus d a) v
  have ref : reference m.F d.coeff = 1 := by
    change (∑ z : G × G, algebraMap ℂ R (d.coeff z) * (v * (X z.1 * D z.2))) = 1
    rw [← hv,sectionValue,reference,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [mul_left_comm]
  have mg : m.g = v := mul_one v
  have reg : RegularAt m.g := by
    intro z hz
    rw [mg] at hz
    calc
      z = (v * sectionValue d X D) * z := by rw [hv,one_mul]
      _ = sectionValue d X D * (v * z) := by ring
      _ = 0 := by rw [hz,mul_zero]
  obtain ⟨B,read⟩ := raw_map (d := d) (m := m) rfl rfl ref
  have bg : B (d.family q).g = m.g := read .radial
  obtain ⟨θ,lifted⟩ := kill_torsion B (d.family q).g (by rw [bg]; exact reg)
  have zero : θ (d.moving q).s = 0 := (lifted _).trans (read .param)
  obtain ⟨r,ev⟩ := evaluate_zero θ _ zero
  exact ⟨r,(ev _).trans ((lifted _).trans (bg.trans mg)),
    fun i j => (ev _).trans ((lifted _).trans (read (.time i j))),
    fun i j => (ev _).trans ((lifted _).trans (read (.freq i j)))⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior
end
