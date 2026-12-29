module

public import Cyc22EraseSegreEmbed

public section

/- The interior is compared over commutative ℂ-algebras, not only points. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {q : ℂ} {d : Plane}

theorem normalized (m : SegreFamily q R) (hs : m.s = 0) (hg : m.g = 1) :
    Rows q (fun i => m.F i 0) (m.F 0) (fun j => -m.H 0 j) ∧
      ∀ i j, m.F i 0 * m.F 0 j = m.F i j := by
  have diagonal (i : G) : m.F i i = 1 := by
    rw [m.time,hg,hs,zero_mul,add_zero,one_mul]
  have coords (i j : G) : m.F i 0 * m.F 0 j = m.F i j := by
    rw [m.minor 0 0 i j,diagonal,one_mul]
  have mixed (i j : G) : m.F i 0 * m.H 0 j = m.H i j := by
    rw [m.mixed 0 0 i j,diagonal,one_mul]
  refine ⟨⟨diagonal 0,fun i => (coords i i).trans (diagonal i),?_,?_⟩,coords⟩
  · intro j
    calc
      _ = -fwd q (fun i => m.H i j) j := by
        rw [mul_neg,fwd,fwd,Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_assoc,mixed]
      _ = 1 := by rw [m.freq,hg,hs,zero_mul,add_zero,one_mul,neg_neg]
  · intro i
    have neg : dual q (fun j => -m.H 0 j) i.val = -dual q (m.H 0) i.val := by
      simp only [dual,mul_neg,Finset.sum_neg_distrib]
    rw [neg]
    calc
      _ = m.F 0 i.val + dual q (m.H 0) i.val - dual q (m.H 0) i.val := by ring
      _ = _ := by rw [m.annihilate,zero_sub]

theorem chart_pull (ρ : d.Special q →ₐ[ℂ] R) (c : R) (hc : c * ρ (d.common q) = 1) :
    ∃ f : Critical q central →ₐ[ℂ] R,
      (∀ i, f (timeX q i) = c * ρ (d.F q i 0)) ∧
      (∀ j, f (timeD q j) = c * ρ (d.F q 0 j)) ∧
      (∀ j, f (freqT q j) = -(c * ρ (d.H q 0 j))) ∧
      ∀ i j, f (timeX q i) * f (timeD q j) = c * ρ (d.F q i j) := by
  let m := rescale (((d.moving q).push (specialize (d.moving q).s)).push ρ) c
  have hz : m.s = 0 := by
    change ρ (specialize (d.moving q).s (d.moving q).s) = 0
    rw [parameter_zero,map_zero]
  obtain ⟨rows,coords⟩ := normalized m hz hc
  obtain ⟨f,hx,hd,ht⟩ := evaluate rows
  refine ⟨f,hx,hd,ht,?_⟩
  intro i j
  rw [hx,hd]
  exact coords i j

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior
end
