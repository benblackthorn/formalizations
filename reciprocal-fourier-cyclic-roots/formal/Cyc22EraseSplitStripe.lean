module

public import Cyc22EraseSplitProbe

public section

/- Partial Fourier inversion on the chosen output bit. Undo the
   sign on the short input; the long input is zero at the hole. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Trace
open scoped BigOperators Classical
open Dyad

variable {q : ℂ} {A V : Finset G} {x : G → ℂ}

theorem inverse11 (hq : IsPrimitiveRoot q 22) (C : Key → ℂ) (y : F) :
    (∑ j : F, chi q (-(y*j)) * shortWave q C j) = 11 * C y := by
  let c : F → ℂ := C
  change (∑ j : F, chi q (-(y*j)) * ∑ i : F, ((q^12)^j.val)^i.val * c i) = 11 * c y
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have inner (i : F) :
      (∑ j : F, chi q (-(y*j)) * (((q^12)^j.val)^i.val * c i)) =
      (if (i : F) = y then (11 : ℂ) else 0) * c i := by
    calc
      _ = (∑ j : F, chi q (j*(i-y))) * c i := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [show j*(i-y) = -(y*j) + j*i by ring,
          chi_add hq,chi_mul hq j i]
        unfold chi
        ring
      _ = _ := by simp only [orth hq,sub_eq_zero]
  simp only [inner]
  rw [Finset.sum_eq_single y]
  · simp
  · intro i _ ne
    rw [ite_eq_right ne,zero_mul]
  · simp

/-- Fourier entry with the parity sign of the chosen layer. -/
@[expose] def stripe (q : ℂ) (x : G → ℂ) (b d : Bool) (j : F) : ℂ :=
  (-1 : ℂ)^(digit d * digit b) * fwd q x (tag d j)

theorem stripe_expand (hq : IsPrimitiveRoot q 22) (x : G → ℂ) (b d : Bool) (j : F) :
    stripe q x b d j =
      shortWave q (component x b) j +
      (if d then -1 else 1) * shortWave q (component x (!b)) j := by
  erw [stripe,physical_split hq]
  cases b <;> cases d <;> simp [digit]; ring

theorem stripe_pair (hq : IsPrimitiveRoot q 22) (hx : x ∈ K q A V)
    (b d : Bool) (j : F) (off : tag (!d) j ∈ A) :
    stripe q x b d j = 2 * shortWave q (component x b) j := by
  have e := Disjoint.isolate_bit hq x b d j
  rw [hx.2 _ off,mul_zero,add_zero] at e
  rw [stripe,e]
  cases b <;> cases d <;> simp [digit]

theorem stripe_sum (hq : IsPrimitiveRoot q 22) (hx : x ∈ K q A V)
    (b d : Bool) (y : F) (hole : y ∉ layer V (!b)) :
    (∑ j ∈ layer Aᶜ d, chi q (-(y*(show F from j))) * stripe q x b d j) =
      11 * component x b y := by
  let J : Finset F := layer Aᶜ d
  change (∑ j ∈ J, chi q (-(y*j)) * stripe q x b d j) = _
  calc
    _ = ∑ j : F, chi q (-(y*j)) * stripe q x b d j := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ out
      have mem : tag d j ∈ A := by
        by_contra notin
        exact out ((in_layer _ _ _).mpr (Finset.mem_compl.mpr notin))
      erw [stripe,hx.2 _ mem,mul_zero,mul_zero]
    _ = (∑ j : F, chi q (-(y*j)) * shortWave q (component x b) j) +
        (if d then -1 else 1) * (∑ j : F, chi q (-(y*j)) * shortWave q (component x (!b)) j) := by
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [stripe_expand hq]
      ring
    _ = _ := by rw [inverse11 hq,inverse11 hq,on_bit hx (!b) y hole]; ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Trace
end
