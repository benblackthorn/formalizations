module

public import Cyc22PaleyBandSevenSingleSynthesis
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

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

variable {q : C22ProjectiveRoot} {X M N H : Keys} {y : F}

/-- Point signal with amplitude eleven times the given coefficient. -/
@[expose] def needle (y : F) (b : ℂ) : Signal := fun x => if x = y then 11 * b else 0

theorem needle_within (y : F) (b : ℂ) : Within {y} (needle y b) := by
  intro x hx
  by_cases h : x = y
  · exact Finset.mem_singleton.mpr h
  · exact (hx (ite_eq_right h)).elim

theorem needle_read (q : C22ProjectiveRoot) (y r : F) (b : ℂ) :
    ft q (needle y b) r = 11 * b * capWave q (r*y) := by
  rw [within_ft q (needle_within y b),Finset.sum_singleton,needle,ite_eq_left rfl]

/-- H and N are disjoint original labels. The normalized signs are
returned as A+B and A−B, even if X contains the singleton. -/
theorem circuit_channels (hy : y ∈ X) (hd : Disjoint H N)
    (hm : M = (H ∪ N)ᶜ) (v : Circuit q (reflectKeys y (Xᶜ)) H N) :
    ∃ A B, ChannelsAt q X {y} M N A B := by
  obtain ⟨w,b,hb,he⟩ := v
  let D := synthesis q y H N w b
  let B := needle y b
  have hd' : Within X D := by
    intro x hx
    by_contra hn
    have hk : y-x ∈ reflectKeys y (Xᶜ) :=
      Finset.mem_image.mpr ⟨x,Finset.mem_compl.mpr hn,rfl⟩
    apply hx
    change synthesis q y H N w b x = 0
    rw [synthesis,functional,he _ hk,mul_zero]
  have hB : Within {y} B := needle_within y b
  refine ⟨D-B,B,?_,hB,?_,?_,?_⟩
  · intro x hx
    by_cases hz : D x = 0
    · have hn : B x ≠ 0 := fun hu => hx (by rw [Pi.sub_apply,hz,hu,sub_zero])
      exact (Finset.mem_singleton.mp (hB x hn)).symm ▸ hy
    · exact hd' x hz
  · rw [sub_add_cancel]
    intro t ht
    rw [hm,Finset.mem_compl,Finset.mem_union,not_or] at ht
    change ft q (synthesis q y H N w b) t = 0
    rw [synthesis_read,ite_eq_right ht.1,ite_eq_right ht.2,add_zero,mul_zero]
  · intro t ht
    have nh : t ∉ H := fun hu => Finset.disjoint_left.mp hd hu ht
    rw [ft_sub,ft_sub,Pi.sub_apply,Pi.sub_apply]
    dsimp only [D,B]
    rw [synthesis_read,ite_eq_right nh,ite_eq_left ht,zero_add,needle_read,two_mul,
      add_sub_cancel_right,sub_self]
  · intro h
    have hn : 11 * b ≠ 0 := mul_ne_zero (by norm_num) hb
    exact hn (by simpa only [B,needle,ite_true,Pi.zero_apply] using congrFun h.2 y)

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
