module

public import Cyc22EraseSplitStripe

public section

/- At a long hole, the total short inverse minus twice the
   minority-bit inverse is zero. This fixes the same sign on
   all keys regardless of which physical bit is the minority. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Trace
open scoped BigOperators Classical
open Dyad

variable {q : ℂ} {A V : Finset G} {x : G → ℂ} {b : Bool} {s t : F}

theorem sign_sum (N : Finset F) (f : F → ℂ) :
    (∑ j : F, (sign N j : ℂ) * f j) = (∑ j : F, f j) - 2 * ∑ j ∈ N, f j := by
  have trim : (∑ j : F, if j ∈ N then f j else 0) = ∑ j ∈ N, f j := by
    rw [← Finset.sum_filter]
    have e : Finset.univ.filter (fun j : F => j ∈ N) = N := by ext; simp
    rw [e]
  rw [← trim,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j ∈ N <;> simp [sign,h]; ring

theorem Probe.disjoint (p : Probe q A V b s t) (hq : IsPrimitiveRoot q 22)
    (empty : (paired Aᶜ).card = 0) (d : Bool) (y : F) (hole : y ∉ layer V (!b)) :
    D q (layer Aᶜ d) (s-y) * component p.x b s +
    D q (layer Aᶜ d) (t-y) * component p.x b t = 0 := by
  let r (j : F) := chi q (-(y*j)) * shortWave q (component p.x b) j
  have half : 2 * (∑ j ∈ layer Aᶜ d, r j) = 11 * component p.x b y := by
    rw [← stripe_sum hq p.mem b d y hole,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [stripe_pair hq p.mem b d j (Disjoint.other_zero empty d j hj)]
    exact mul_left_comm _ _ _
  calc
    _ = ∑ j : F, (sign (layer Aᶜ d) j : ℂ) * r j := by
      unfold D
      rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      unfold r
      rw [p.row hq,show (s-y)*j = -(y*j) + j*s by ring,
        show (t-y)*j = -(y*j) + j*t by ring,chi_add hq,chi_add hq]
      ring
    _ = 0 := by
      erw [sign_sum (layer Aᶜ d) r,half]
      exact sub_eq_zero.mpr (inverse11 hq _ _)

private theorem minor_vanish {a b c d u v : ℂ}
    (live : u ≠ 0 ∨ v ≠ 0) (e : a*u+b*v = 0) (f : c*u+d*v = 0) : a*d = c*b := by
  apply sub_eq_zero.mp
  rcases live with l | l
  · apply mul_right_cancel₀ l
    calc
      _ = d*(a*u+b*v) - b*(c*u+d*v) := by ring
      _ = _ := by rw [e,f]; ring
  · apply mul_right_cancel₀ l
    calc
      _ = a*(c*u+d*v) - c*(a*u+b*v) := by ring
      _ = _ := by rw [e,f]; ring

theorem no_disjoint (hq : IsPrimitiveRoot q 22) (defect : 2 ≤ dim q A V)
    (cv : V.card = 11) (empty : (paired Aᶜ).card = 0) (b d : Bool)
    (short : (layer V b).card = 3) (freq : (layer Aᶜ d).card = 5) : False := by
  have pair := other_bit V b
  have holes : ((layer V (!b))ᶜ).card = 3 := by
    rw [Finset.card_compl,Fintype.card_fin]
    have eight : (layer V (!b)).card = 8 := by linarith only [pair,cv,short]
    rw [eight]
  have small : (shared A).card ≤ 1 := empty.le.trans (by decide)
  refine disjoint_rows hq short holes freq ?_
  intro i hi j hj y hy z hz
  by_cases e : i = j
  · subst j; ring
  obtain ⟨p⟩ := probe hq defect cv small short hi hj e
  exact minor_vanish p.live (p.disjoint hq empty d y (Finset.mem_compl.mp hy))
    (p.disjoint hq empty d z (Finset.mem_compl.mp hz))

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Trace
end
