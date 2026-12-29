module

public import Cyc22DigitsLabelCentralFlatQuadTakeRates
public import Cyc22DigitsLabelCentralFlatQuadNormalize
public import Cyc22DigitsLabelCentralFlatQuadFrameShift
public import Cyc22DigitsLabelCentralFlatJetDuoOther

/-!
Inactive reconstruction of the sector-six original-mask inlet.
The arithmetic cases concern only two cloud indices and one field scalar.
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold.QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Unwind

/-- Quartet representative dilated about zero by three. -/
abbrev raised (i : Fin 4) : Quartet := shift4 0 3 (cloud i)
/-- Second quartet representative dilated about zero by five. -/
abbrev wide : Quartet := shift4 0 5 (cloud 1)

/-- Allowed pairings of flags with equal, dilated or specified mixed quartets. -/
abbrev MatchFace (N : Keys) (y t : Quartet) : Prop :=
  (N = flags 0 ∧ ∃ i : Fin 4, y = cloud i ∧ t = cloud i) ∨
  (N = flags 1 ∧ ∃ i : Fin 4, i.val < 2 ∧ y = cloud i ∧ t = raised i) ∨
  ((N = flags 3 ∨ N = flags 4) ∧
    ((y = cloud 0 ∧ t = wide) ∨ (y = cloud 1 ∧ t = cloud 0)))

/-- Numbered display after simultaneous affine changes of the two quartets. -/
abbrev display (b c : Bool) (x a w d : F) (N : Keys) (y t : Quartet) : Masks :=
  numbered b c (shift4 x a y) (shift4 x a t) (changeKey w d (-1))
    (changeKey w d 1) (changeKeys w d N)

/-- Representation of a mask by admissible slopes and matching frame data. -/
abbrev Recovered (p : Masks) : Prop :=
  ∃ (b c : Bool) (x a w d : F) (N : Keys) (i : Fin 4) (t : Quartet),
    a ∈ slopes (shapeIndex i) ∧ d ≠ 0 ∧ MatchFace N (cloud i) t ∧
    display b c x a w d N (cloud i) t = p

theorem face_sign {N : Keys} {y t : Quartet} (hf : MatchFace N y t) : Outside N := by
  rcases hf with ⟨rfl,i,_,_⟩ | ⟨rfl,i,_,_,_⟩ | ⟨hn,_⟩
  · exact (accepted_signs 0).1
  · exact (accepted_signs 1).1
  rcases hn with rfl | rfl
  · exact (accepted_signs 3).1
  · exact (accepted_signs 4).1

theorem face_clean {N : Keys} {y t : Quartet}
    (hf : MatchFace N y t) : Separated y ∧ Separated t := by
  rcases hf with ⟨_,i,rfl,rfl⟩ | ⟨_,i,_,rfl,rfl⟩ | ⟨_,hf⟩
  · exact ⟨cloud_clean i,cloud_clean i⟩
  · exact ⟨cloud_clean i,shift_clean 0 (by decide : (3 : F) ≠ 0) (cloud_clean i)⟩
  rcases hf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨cloud_clean 0,shift_clean 0 (by decide : (5 : F) ≠ 0) (cloud_clean 1)⟩
  · exact ⟨cloud_clean 1,cloud_clean 0⟩

theorem band_data (w : F) {d : F} (hd : d ≠ 0) {N : Keys} (ho : Outside N) :
    InBand (changeKey w d (-1)) (changeKey w d 1) (changeKeys w d N) ∧
      (changeKeys w d N).card = 4 := by
  have hc : (changeKeys w d N).card = 4 :=
    (Finset.card_image_of_injective _ (change_inj w hd)).trans ho.1
  have hm : Marks (changeKey w d (-1)) (changeKey w d 1) (changeKeys w d N) :=
    ⟨fun h => (by decide : (-1 : F) ≠ 1) (change_inj w hd h),
      mt (change_mem w hd).mp ho.2.1,mt (change_mem w hd).mp ho.2.2.1⟩
  exact ⟨⟨hm,by omega,by omega⟩,hc⟩

theorem chained_cloud (r d x a : F) (y : Quartet) :
    shift4 r d (shift4 x a y) = shift4 (r+d*x) (d*a) y := by
  apply Prod.ext
  · change r+d*(x+a*y.1) = (r+d*x)+(d*a)*y.1
    ring
  · funext i
    change r+d*(x+a*y.2 i) = (r+d*x)+(d*a)*y.2 i
    ring

theorem layer_rates {q : C22ProjectiveRoot} {b c : Bool} {x a w d : F}
    {N : Keys} {y t : Quartet} (hd : d ≠ 0) (ho : Outside N)
    (hy : Separated (shift4 x a y)) (ht : Separated (shift4 x a t))
    (hp : display b c x a w d N y t ∈ sectorMasks q 6) (r : F) :
    Tested q (shift4 r d (shift4 x a y)) (shift4 r d (shift4 x a t)) N := by
  obtain ⟨hm,hn⟩ := band_data w hd ho
  exact ⟨shift_clean r hd hy,shift_clean r hd ht,
    change_pressure hd r (numbered_pressure hy ht hm hn hp)⟩

private theorem clift_first (r d : F) (y : Quartet) :
    first4 (shift4 r d y) = 4*r+d*first4 y := by
  simp only [first4,changeKey,changeThree,total]
  ring

private theorem clift_second (d : F) (y : Quartet) :
    second4 (shift4 0 d y) = d^2 * second4 y := by
  simp only [second4,changeKey,changeThree,total,zero_add]
  ring

private theorem clift_third (d : F) (y : Quartet) :
    third4 (shift4 0 d y) = d^3 * third4 y := by
  simp only [third4,changeKey,changeThree,zero_add]
  ring

private theorem clift_cloud_center (i : Fin 4) : first4 (cloud i) = 0 := by
  fin_cases i <;> decide +kernel

private theorem clift_cloud_radius (i : Fin 4) : second4 (cloud i) ≠ 0 := by
  fin_cases i <;> decide +kernel

private abbrev clift_mate (f : Fin 5) (i : Fin 4) : Quartet :=
  if f = 0 then cloud i
  else if f = 1 then raised i
  else if i = 0 then wide else cloud 0

/-- Finite decision procedure for the flag and quartet matching condition. -/
local instance (N : Keys) (y t : Quartet) : Decidable (MatchFace N y t) := by
  unfold MatchFace
  infer_instance

private theorem clift_mate_cert (f : Fin 5) (i j : Fin 4) :
    ∀ z : F, z ≠ 0 →
      z^2 * second4 (cloud j) = ratioQ f * second4 (cloud i) →
      z^3 * third4 (cloud j) = ratioU f * third4 (cloud i) →
      MatchFace (flags f) (cloud i) (clift_mate f i) ∧
        positions (shift4 0 z (cloud j)) = positions (clift_mate f i) := by
  fin_cases f <;> fin_cases i <;> fin_cases j <;> decide +kernel

private theorem clift_recover_direct {q : C22ProjectiveRoot} {p : Masks}
    (b c : Bool) (w d : F) (y t : Quartet) (f : Fin 5)
    (hd : d ≠ 0) (hy : Separated y) (ht : Separated t)
    (hp : p ∈ sectorMasks q 6)
    (he : p = numbered b c y t (changeKey w d (-1)) (changeKey w d 1)
      (changeKeys w d (flags f))) : Recovered p := by
  obtain ⟨i,x,a,ha,hY⟩ := cloud_exists (four_sites hy)
  obtain ⟨j,z,A,hA,hT⟩ := cloud_exists (four_sites ht)
  have ha₀ := slope_unit ha
  have hA₀ := slope_unit hA
  have hc : numbered b c (shift4 x a (cloud i)) (shift4 z A (cloud j))
      (changeKey w d (-1)) (changeKey w d 1) (changeKeys w d (flags f)) = p := by
    rw [he]
    simp only [numbered,hY,hT]
  obtain ⟨hm,hn⟩ := band_data w hd (accepted_signs f).1
  have hp' : numbered b c (shift4 x a (cloud i)) (shift4 z A (cloud j))
      (changeKey w d (-1)) (changeKey w d 1)
      (changeKeys w d (flags f)) ∈ sectorMasks q 6 := by simpa only [hc] using hp
  have hY₀ := shift_clean x ha₀ (cloud_clean i)
  have hT₀ := shift_clean z hA₀ (cloud_clean j)
  have hr := @numbered_pressure q _ _ _ _ _ b c hY₀ hT₀ hm hn hp'
  have heY : shift4 (-(d*x)) d (shift4 x a (cloud i)) =
      shift4 0 (d*a) (cloud i) := by rw [chained_cloud,neg_add_cancel]
  have hTest : Tested q (shift4 0 (d*a) (cloud i))
      (shift4 (-(d*x)+d*z) (d*A) (cloud j)) (flags f) := by
    refine ⟨shift_clean 0 (mul_ne_zero hd ha₀) (cloud_clean i),
      shift_clean _ (mul_ne_zero hd hA₀) (cloud_clean j),?_⟩
    have h : NoPressure q (-1) 1 (flags f) (shift4 (-(d*x)) d (shift4 x a (cloud i)))
        (shift4 (-(d*x)) d (shift4 z A (cloud j))) := change_pressure hd (-(d*x)) hr
    rw [heY,chained_cloud] at h
    exact @h
  have hy₀ : first4 (shift4 0 (d*a) (cloud i)) = 0 := by
    simp only [clift_first,clift_cloud_center,mul_zero,add_zero]
  have ht₀ := (same_first hTest).trans hy₀
  simp only [clift_first,clift_cloud_center,mul_zero,add_zero] at ht₀
  have hz₀ : -(d*x)+d*z = 0 := (mul_eq_zero.mp ht₀).resolve_left (by decide)
  have hzx : z = x := by
    have hz : d*(z-x) = 0 := by
      calc
        _ = -(d*x)+d*z := by ring
        _ = 0 := hz₀
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hd)
  rw [hz₀] at hTest
  have hda := mul_ne_zero hd ha₀
  by_cases hf : f = 2
  · subst f
    have hh := false_wall hTest hy₀
    rw [clift_second] at hh
    exact ((mul_ne_zero (pow_ne_zero 2 hda) (clift_cloud_radius i)) hh).elim
  have h₂ := force_second hTest hy₀ hf
  have h₃ := force_third hTest hy₀ hf
  simp only [clift_second] at h₂
  simp only [clift_third] at h₃
  let k : F := A/a
  have hk : k ≠ 0 := div_ne_zero hA₀ ha₀
  have hscale : a*k = A := by rw [mul_comm]; exact div_mul_cancel₀ _ ha₀
  have hdA : d*A = (d*a)*k := by rw [mul_assoc,hscale]
  rw [hdA] at h₂ h₃
  have h₂' : k^2 * second4 (cloud j) = ratioQ f * second4 (cloud i) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hda)
    calc
      _ = ((d*a)*k)^2 * second4 (cloud j) := by ring
      _ = ratioQ f * ((d*a)^2 * second4 (cloud i)) := h₂
      _ = _ := by ring
  have h₃' : k^3 * third4 (cloud j) = ratioU f * third4 (cloud i) := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hda)
    calc
      _ = ((d*a)*k)^3 * third4 (cloud j) := by ring
      _ = ratioU f * ((d*a)^3 * third4 (cloud i)) := h₃
      _ = _ := by ring
  obtain ⟨hmate,hmatepos⟩ := clift_mate_cert f i j k hk h₂' h₃'
  have hmT : positions (shift4 x a (clift_mate f i)) = positions t := by
    calc
      _ = positions (shift4 x a (shift4 0 k (cloud j))) := by
        simpa only [shift_sites] using congrArg (changeKeys x a) hmatepos.symm
      _ = positions (shift4 z A (cloud j)) := by
        rw [chained_cloud,mul_zero,add_zero,hscale,hzx]
      _ = _ := hT
  refine ⟨b,c,x,a,w,d,flags f,i,clift_mate f i,ha,hd,hmate,?_⟩
  rw [he]
  simp only [display,numbered,hY,hmT]

private theorem clift_flip_keys (w d : F) (N : Keys) :
    changeKeys w d (reverseKeys N) = changeKeys w (-d) N := by
  unfold reverseKeys changeKeys
  rw [Finset.image_image]
  apply congrArg (fun f : F → F => N.image f)
  funext s
  change w+d*(0+(-1)*s) = w+(-d)*s
  ring

private theorem clift_flip_numbered (b c : Bool) (y t : Quartet) (w d : F) (N : Keys) :
    other (numbered b c y t (changeKey w d (-1)) (changeKey w d 1)
      (changeKeys w d (reverseKeys N))) =
    numbered (!b) (!c) t y (changeKey w (-d) (-1)) (changeKey w (-d) 1)
      (changeKeys w (-d) N) := by
  have h₀ : changeKey w (-d) (-1) = changeKey w d 1 := by unfold changeKey; ring
  have h₁ : changeKey w (-d) 1 = changeKey w d (-1) := by unfold changeKey; ring
  simp only [numbered,other,paired_swap,markedColumn,marked_flip,clift_flip_keys,h₀,h₁]

theorem bare_recover {q : C22ProjectiveRoot} {p : Masks} (hp : p ∈ bareSix q) :
    Recovered p ∨ Recovered (other p) := by
  have hp₀ := (Finset.mem_filter.mp hp).1
  obtain ⟨b,c,y,t,w,d,N,he,hd,hy,ht,ho,hTest⟩ := bare_frame hp
  obtain ⟨f,hf | hf⟩ := necessary_flags ho (hTest 0)
  · subst N
    exact Or.inl (clift_recover_direct b c w d y t f hd hy ht hp₀ he)
  · have hother : other p = numbered (!b) (!c) t y (changeKey w (-d) (-1))
        (changeKey w (-d) 1) (changeKeys w (-d) (flags f)) := by
      rw [he,hf,clift_flip_numbered]
    exact Or.inr (clift_recover_direct (!b) (!c) w (-d) t y f (neg_ne_zero.mpr hd)
      ht hy (other_sector hp₀) hother)

end Unwind

end C22Incidence.CentralFold.QuadJets

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
