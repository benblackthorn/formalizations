module

public import BHP12CoupledFive
public import Mathlib.Data.Matrix.Mul

import Mathlib.Data.Fintype.BigOperators

public section

/- One simultaneous Fourier frame. Both the synthesis and the inverse
   use 1/5, with respectively positive and negative characters.
   Physical order is ((s,a),(x,k)), not ((s,a),(k,x)). -/
noncomputable section

namespace Butson.DirectionLaw.Modes.Quintic
open Butson.DirectionLaw.Exceptional
open Butson.FourierLetter

/-- Reorder a mode label into the site and frequency pairs for partial Fourier inversion. -/
def arrange : Slot ≃ Cell 5 where
  toFun z := ((residue z.1,residue z.2.2.1),(residue z.2.2.2,residue z.2.1))
  invFun i := (digit i.1.1,digit i.2.2,digit i.1.2,digit i.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Two-coordinate Fourier kernel with both outer labels fixed and normalization one fifth. -/
private def kernel (c : ZMod 5) (i j : Cell 5) : ℂ :=
  if i.1.1 = j.1.1 then
    if i.2.2 = j.2.2 then
      ((5 : ℕ) : ℂ)⁻¹ * tone (positive 5) (c*(j.1.2*i.1.2+j.2.1*i.2.1))
    else 0
  else 0

private theorem flip (c : ZMod 5) (i j : Cell 5) :
    kernel c i j = kernel c j i := by
  have row : i.1.1 = j.1.1 ↔ j.1.1 = i.1.1 := ⟨Eq.symm,Eq.symm⟩
  have key : i.2.2 = j.2.2 ↔ j.2.2 = i.2.2 := ⟨Eq.symm,Eq.symm⟩
  simp only [kernel,row,key,mul_comm j.1.2 i.1.2,mul_comm j.2.1 i.2.1]

private theorem orthogonal (a x b y : ZMod 5) :
    (∑ h : ZMod 5, ∑ d : ZMod 5,
        (((5 : ℕ) : ℂ)⁻¹ * tone (positive 5) (-(h*a+d*x))) *
        (((5 : ℕ) : ℂ)⁻¹ * tone (positive 5) (b*h+y*d))) =
      if a = b ∧ x = y then 1 else 0 := by
  have hz := positive_primitive 5
  trans ∑ h : ZMod 5, ∑ d : ZMod 5,
    ((5 : ℕ) : ℂ)⁻¹ * ((5 : ℕ) : ℂ)⁻¹ *
      tone (positive 5) ((b-a)*h) * tone (positive 5) ((y-x)*d)
  · apply Finset.sum_congr rfl
    intro h _
    apply Finset.sum_congr rfl
    intro d _
    have e : tone (positive 5) (-(h*a+d*x)) * tone (positive 5) (b*h+y*d) =
        tone (positive 5) ((b-a)*h) * tone (positive 5) ((y-x)*d) := by
      rw [← tone_add hz,← tone_add hz]
      apply congrArg (fun z : ZMod 5 => tone (positive 5) z)
      ring
    trans ((5 : ℕ) : ℂ)⁻¹ * ((5 : ℕ) : ℂ)⁻¹ *
      (tone (positive 5) (-(h*a+d*x)) * tone (positive 5) (b*h+y*d))
    · ring
    · rw [e]
      ring
  simp only [← Finset.mul_sum,← Finset.sum_mul,tone_sum hz]
  have ha : b-a = 0 ↔ a=b := sub_eq_zero.trans ⟨Eq.symm,Eq.symm⟩
  have hx : y-x = 0 ↔ x=y := sub_eq_zero.trans ⟨Eq.symm,Eq.symm⟩
  by_cases eb : a=b
  · by_cases ey : x=y
    · simp only [ite_eq_left (ha.mpr eb),ite_eq_left (hx.mpr ey),ite_eq_left (And.intro eb ey)]
      have hq : ((5 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
      trans (((5 : ℕ) : ℂ)⁻¹ * ((5 : ℕ) : ℂ)) *
        (((5 : ℕ) : ℂ)⁻¹ * ((5 : ℕ) : ℂ))
      · ring
      · rw [inv_mul_cancel₀ hq,one_mul]
    · rw [ite_eq_right (mt hx.mp ey),ite_eq_right (show ¬(a=b ∧ x=y) from fun h => ey h.2)]; simp
  · rw [ite_eq_right (mt ha.mp eb),ite_eq_right (show ¬(a=b ∧ x=y) from fun h => eb h.1)]; simp

private theorem restrict (s a x k : ZMod 5) (g : Cell 5 → ℂ) :
    (∑ i : Cell 5, kernel (-1) ((s,a),(x,k)) i * g i) =
      ∑ h : ZMod 5, ∑ d : ZMod 5,
        (((5 : ℕ) : ℂ)⁻¹ * tone (positive 5) (-(h*a+d*x))) * g ((s,h),(d,k)) := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_eq_single s]
  · apply Finset.sum_congr rfl
    intro h _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.sum_eq_single k]
    · simp [kernel]
    · intro l _ hl
      simp [kernel,Ne.symm hl]
    · simp
  · intro t _ ht
    simp [kernel,Ne.symm ht]
  · simp

private theorem recover (i j : Cell 5) :
    (∑ v : Cell 5, kernel (-1) i v * kernel 1 v j) = if i=j then 1 else 0 := by
  obtain ⟨⟨s,a⟩,x,k⟩ := i
  obtain ⟨⟨t,b⟩,y,l⟩ := j
  rw [restrict s a x k (fun v => kernel 1 v ((t,b),(y,l)))]
  by_cases hs : s=t
  · subst t
    by_cases hk : k=l
    · subst l
      simpa [kernel] using orthogonal a x b y
    · simp [kernel,hk]
  · simp [kernel,hs]

/-- Synthesis matrix with the 625 normalized modes as columns. -/
@[expose] def synth : Matrix (Cell 5) Slot ℂ := Matrix.of fun i z => slotAtom z i

/-- Analysis matrix using the negative Fourier character in the reordered coordinates. -/
def analyse : Matrix Slot (Cell 5) ℂ :=
  Matrix.of fun z i => kernel (-1) (arrange z) i

private theorem column (i : Cell 5) (z : Slot) :
    synth i z = kernel 1 i (arrange z) := by
  rw [synth, Matrix.of_apply, slotAtom]
  change atom (positive 5) (residue z.1) (residue z.2.1) (residue z.2.2.1)
    (residue z.2.2.2) i = kernel 1 i
      ((residue z.1,residue z.2.2.1),(residue z.2.2.2,residue z.2.1))
  simp only [atom,kernel,one_mul]

theorem analyse_synth : analyse * synth = 1 := by
  apply Matrix.ext
  intro z w
  rw [Matrix.mul_apply,Matrix.one_apply]
  simp only [analyse,Matrix.of_apply,column,recover]
  by_cases h : z=w
  · subst w
    simp
  · simp [h,arrange.injective.ne h]

theorem synth_analyse : synth * analyse = 1 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  trans ∑ v : Cell 5, kernel (-1) j v * kernel 1 v i
  · rw [← Equiv.sum_comp arrange (fun v => kernel (-1) j v * kernel 1 v i)]
    apply Finset.sum_congr rfl
    intro z _
    rw [column,flip 1 i (arrange z),flip (-1) j (arrange z),mul_comm]; rfl
  · have e : j=i ↔ i=j := ⟨Eq.symm,Eq.symm⟩
    simp only [recover,e]

/-- Linear equivalence taking quintic mode amplitudes to their physical cell values. -/
def frame : (Slot → ℂ) ≃ₗ[ℂ] (Cell 5 → ℂ) where
  toFun := synth.mulVec
  invFun := analyse.mulVec
  left_inv v := by rw [Matrix.mulVec_mulVec,analyse_synth,Matrix.one_mulVec]
  right_inv v := by rw [Matrix.mulVec_mulVec,synth_analyse,Matrix.one_mulVec]
  map_add' x y := Matrix.mulVec_add synth x y
  map_smul' c x := Matrix.mulVec_smul synth c x

theorem frame_single (z : Slot) : frame (Pi.single z 1) = slotAtom z := by
  change synth.mulVec (Pi.single z 1) = _
  rw [Matrix.mulVec_single_one]; rfl

end Butson.DirectionLaw.Modes.Quintic
