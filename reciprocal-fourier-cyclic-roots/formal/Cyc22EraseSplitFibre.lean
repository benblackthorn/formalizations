module

public import Cyc22EraseSplitRead

import Mathlib.Algebra.Field.ZMod

public section

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/- Fibres of the original signed spectrum. The inverse formula for
   the hole uses z≠y, not an assumption about a chosen ordering. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Dyad
open scoped BigOperators Classical

/-- Fibre of a function through the chosen point. -/
@[expose] def cell (f : F → ℂ) (y : F) : Finset F := Finset.univ.filter (fun z => f z = f y)
theorem same (f : F → ℂ) (y z : F) : z ∈ cell f y ↔ f z = f y := by simp [cell]

variable {f : F → ℂ} {H : Finset F} {s t : F}

/-- Preservation of equality of function values under common dilation. -/
@[expose] def Scales (f : F → ℂ) : Prop :=
  ∀ a b : F, f a = f b → ∀ c : F, f (c*a) = f (c*b)

theorem pole (sc : Scales f) (st : s ≠ t) (size : H.card = 3)
    (read : ∀ l, l ∈ H ↔ f (s-l) = f (t-l)) (l : F) (hl : l ∈ H) :
    t-l ≠ 0 := by
  intro z
  have nz : s-l ≠ 0 := by
    intro z'
    exact st ((sub_eq_zero.mp z').trans (sub_eq_zero.mp z).symm)
  have con (a : F) : f a = f 0 := by
    have c := sc _ _ ((read l).mp hl) (a/(s-l))
    rwa [z,mul_zero,div_mul_cancel₀ _ nz] at c
  have all : H = Finset.univ := by
    apply Finset.ext
    intro i
    rw [read,con,con (t-i)]
    simp
  rw [all,Finset.card_univ,show Fintype.card F = 11 from ZMod.card 11] at size
  exact (by decide : ¬ (11:ℕ) = 3) size

theorem cell_four (sc : Scales f) (st : s ≠ t) (size : H.card = 3)
    (read : ∀ l, l ∈ H ↔ f (s-l) = f (t-l)) (y : F) (ny : y ≠ 0) :
    (cell f y).card = 4 := by
  let r (l : F) := (y/(t-l)) * (s-l)
  let back (z : F) := (z*t-y*s)/(z-y)
  have forward (l : F) (hl : l ∈ H) : r l * (t-l) = y * (s-l) := by
    have nz := pole sc st size read l hl
    unfold r
    rw [mul_right_comm,div_mul_cancel₀ _ nz]
  have reverse (z : F) (ne : z ≠ y) : z * (t-back z) = y * (s-back z) := by
    have e : back z * (z-y) = z*t-y*s := div_mul_cancel₀ _ (sub_ne_zero.mpr ne)
    calc
      _ = z*t-y*s - back z * (z-y) + y * (s-back z) := by ring
      _ = _ := by rw [e,sub_self,zero_add]
  have go (l : F) (hl : l ∈ H) : r l ∈ (cell f y).erase y := by
    refine Finset.mem_erase.mpr ⟨?_,(same f _ _).mpr ?_⟩
    · intro e
      have u := forward l hl
      rw [e] at u
      apply st
      simpa only [sub_add_cancel] using
        congrArg (fun z : F => z + l) (mul_left_cancel₀ ny u).symm
    · have eqn := sc _ _ ((read l).mp hl) (y/(t-l))
      rw [div_mul_cancel₀ _ (pole sc st size read l hl)] at eqn
      exact eqn
  have ret (z : F) (hz : z ∈ (cell f y).erase y) : back z ∈ H := by
    obtain ⟨ne,hit⟩ := Finset.mem_erase.mp hz
    let c := (t-back z)/y
    have cy : c*y = t-back z := div_mul_cancel₀ _ ny
    have cz : c*z = s-back z := by
      apply mul_right_cancel₀ ny
      rw [mul_right_comm,cy,mul_comm _ z,reverse z ne,mul_comm]
    have eqn := sc z y ((same f _ _).mp hit) c
    rw [cz,cy] at eqn
    exact (read _).mpr eqn
  let e : ↥H ≃ ↥((cell f y).erase y) := {
    toFun := fun l => ⟨r l.val,go _ l.property⟩
    invFun := fun z => ⟨back z.val,ret _ z.property⟩
    left_inv := by
      intro l
      apply Subtype.ext
      change back (r l.val) = l.val
      have ne := (Finset.mem_erase.mp (go _ l.property)).1
      have u := forward _ l.property
      apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
      unfold back
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ne)]
      calc
        _ = r l.val * (t-l.val) - y*(s-l.val) + l.val*(r l.val-y) := by ring
        _ = _ := by rw [u,sub_self,zero_add]
    right_inv := by
      intro z
      apply Subtype.ext
      change r (back z.val) = z.val
      have hb := ret _ z.property
      apply mul_right_cancel₀ (pole sc st size read _ hb)
      exact (forward _ hb).trans (reverse _ (Finset.mem_erase.mp z.property).1).symm }
  have n := Fintype.card_congr e
  rw [Fintype.card_coe,Fintype.card_coe] at n
  have add := Finset.card_erase_add_one ((same f y y).mpr rfl)
  linarith only [n,add,size]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Dyad
end
