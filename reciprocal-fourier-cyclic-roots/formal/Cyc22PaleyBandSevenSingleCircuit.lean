module

public import Cyc22PaleyBandSevenSingleBounds
public import Cyc22CapChannels
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

/-- A dependency on the original frequency labels. The distinguished
coordinate multiplies the column *sum*, not a representative column. -/
abbrev Circuit (q : C22ProjectiveRoot) (K H N : Keys) : Prop :=
  ∃ (w : Signal) (b : ℂ), b ≠ 0 ∧ ∀ k ∈ K,
    (∑ t ∈ H, w t * capWave q (t*k)) + b * (∑ t ∈ N, capWave q (t*k)) = 0

variable {q : C22ProjectiveRoot} {X M N : Keys} {A B : Signal} {y : F}

theorem invert_signs (v : ChannelsAt q X {y} M N A B) :
    ChannelsAt q X {y} N M A (-B) := by
  refine ⟨v.left,?_,?_,?_,?_⟩
  · intro x hx
    apply v.right
    exact fun he => hx (by rw [Pi.neg_apply,he,neg_zero])
  · rw [← sub_eq_add_neg]
    exact v.minus
  · rw [sub_neg_eq_add]
    exact v.plus
  · exact fun h => v.nontrivial ⟨h.1,neg_eq_zero.mp h.2⟩

/-- Fourier transform of the combined signal with the translation phase removed. -/
@[expose] def dephase (q : C22ProjectiveRoot) (A B : Signal) (y t : F) :=
  ft q (A+B) t * capWave q ((0-t)*y)

theorem strip_zero (v : ChannelsAt q X {y} M N A B) (hy : y ∈ X)
    {k : F} (hk : k ∈ reflectKeys y (Xᶜ)) :
    (∑ t : F, dephase q A B y t * capWave q (t*k)) = 0 := by
  have hw : Within X (A+B) := by
    intro x hx
    by_cases h : A x = 0
    · have hn : B x ≠ 0 := fun he => hx (by rw [Pi.add_apply,h,he,zero_add])
      exact (Finset.mem_singleton.mp (v.right x hn)).symm ▸ hy
    · exact v.left x h
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hk
  refine Eq.trans ?_ (probe_zero q hw 0 (Finset.mem_compl.mp hx))
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [dephase,probe,mul_assoc,← capWave_add]
  rw [show (0-t)*y+t*(y-x) = (0-t)*x by ring]

theorem strip_value (v : ChannelsAt q X {y} M N A B) {t : F} (ht : t ∈ N) :
    dephase q A B y t = 2*B y := by
  have he := v.minus t ht
  rw [ft_sub,Pi.sub_apply] at he
  have hb := probe_spike q v.right 0 y t
  rw [probe,zero_mul,capWave_zero,mul_one,sub_self,mul_zero,capWave_zero,mul_one] at hb
  rw [dephase,ft_add,Pi.add_apply,sub_eq_zero.mp he,← two_mul,mul_assoc,hb]

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
