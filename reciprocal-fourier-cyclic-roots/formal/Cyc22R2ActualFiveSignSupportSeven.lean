module

public import Cyc22R2FiveSignStabilizerCoset

public section

/-! The actual two-site, size-five Paley branch. The input cap gives a zero of the larger word.
Its time key is not either endpoint by the exact signed-sum nonzero-frequency separation. The
two literal multiplied images of the five-key sign mask are then identical; rescaling by the
inverse of the second factor gives a nonidentity stabilizer. An order-five orbit gives the
quadratic class, and the actual Gauss pullback gives exactly seven original support sites. The
outer receiver is oriented by the specified two-site word b. It selects the literal plus output
(of size five) in the actual partition. No full-support relation, width-ten cyclic-flat
conclusion, rank, family scan, or build. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (supportSites)

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

private theorem c22R2_fiveSign_collision_off_endpoints {K : Type*} [Field K] [CharZero K]
    {xi : K} (hxi : IsPrimitiveRoot xi 11) (T : Finset (ZMod 11))
    (hCard : T.card = 5) (hT0 : (0 : ZMod 11) ∉ T) (v : ZMod 11)
    (hEq : c22R2SignedSum xi T (1-v) = c22R2SignedSum xi T (-v)) :
    v ≠ 0 ∧ v ≠ 1 := by
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < T.card from by rw [hCard]; decide)
  have hu0 : u ≠ 0 := fun h => hT0 (h ▸ hu)
  have hBig : T.card < ((Finset.univ : Finset (ZMod 11)).erase 0).card := by
    rw [hCard,Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod 11)),
        Finset.card_univ,ZMod.card]; decide
  obtain ⟨w,hw,hwT⟩ := Finset.exists_mem_notMem_of_card_lt_card hBig
  have hw0 : w ≠ 0 := (Finset.mem_erase.mp hw).1
  have hNe (j : ZMod 11) (hj : j ≠ 0) : c22R2SignedSum xi T j ≠ c22R2SignedSum xi T 0 :=
    c22R2SignedSum_ne_zeroFreq hxi T j hj u w hu hwT hu0 hw0
  constructor
  · intro h
    subst v
    exact hNe 1 one_ne_zero (by simpa only [sub_zero,neg_zero] using hEq)
  · intro h
    subst v
    exact hNe (-1) (neg_ne_zero.mpr one_ne_zero) (by simpa only [sub_self] using hEq.symm)

/-- The nonidentity scaling is expressed in the actual time chart:
rho=(1−v)/(-v). Its image acts on the literal chosen sign mask. -/
theorem c22R2_fiveSign_stabilizer_of_actual_zero {K : Type*} [Field K] [CharZero K]
    {xi : K} (hxi : IsPrimitiveRoot xi 11) {a b : ZMod 11 → K} (P : C22R2PaleyFrame xi a b)
    (hCard : P.signClass.card = 5) (hT0 : (0 : ZMod 11) ∉ P.signClass)
    (x : ZMod 11) (hx : a x = 0) :
    let v := P.timeKey x
    let rho := (1-v)/(-v)
    v ≠ 0 ∧ v ≠ 1 ∧ rho ≠ 0 ∧ rho ≠ 1 ∧
      P.signClass.image (fun y => rho*y) = P.signClass := by
  let v := P.timeKey x
  let rho := (1-v)/(-v)
  have hEq : c22R2SignedSum xi P.signClass (1-v) = c22R2SignedSum xi P.signClass (-v) :=
    c22R2_signedSum_eq_of_actual_zero hxi P x hx
  obtain ⟨hv0,hv1⟩ := c22R2_fiveSign_collision_off_endpoints hxi P.signClass hCard hT0 v hEq
  have hJ : 1-v ≠ 0 := sub_ne_zero.mpr hv1.symm
  have hK : -v ≠ 0 := neg_ne_zero.mpr hv0
  have hImages := c22R2SignedSum_eq_image_of_nonzero hxi P.signClass hT0 (1-v) (-v) hJ hK hEq
  have hRho : rho ≠ 0 := div_ne_zero hJ hK
  have hMul : rho*(-v) = 1-v := div_mul_cancel₀ _ hK
  have hNotOne : rho ≠ 1 := by
    intro h
    have hSame : -v = 1-v := by simpa only [h,one_mul] using hMul
    have hZero : (1 : ZMod 11) = 0 := by
      calc
        _ = (1-v)-(-v) := by ring
        _ = 0 := by rw [← hSame,sub_self]
    exact one_ne_zero hZero
  have hDivide : (-v)⁻¹*(1-v) = rho := by
    rw [← hMul]
    calc
      _ = ((-v)⁻¹*(-v))*rho := by ring
      _ = rho := by rw [inv_mul_cancel₀ hK,one_mul]
  have hRescale := congrArg (fun S : Finset (ZMod 11) => S.image (fun y => (-v)⁻¹*y)) hImages
  have hStab : P.signClass.image (fun y => rho*y) = P.signClass := by
    simpa only [Finset.image_image,Function.comp_def,← mul_assoc,hDivide,
      inv_mul_cancel₀ hK,one_mul,show (fun x : ZMod 11 => x) = id by rfl,
      Finset.image_id] using hRescale
  exact ⟨hv0,hv1,hRho,hNotOne,hStab⟩

/-- At most eight original sites supplies the actual zero needed by
the stabilizer argument. The resulting support is exactly seven. -/
theorem c22R2_actual_support_seven_of_fiveSign_frame
    {K : Type*} [Field K] [CharZero K] {xi : K} (hxi : IsPrimitiveRoot xi 11)
    {a b : ZMod 11 → K} (P : C22R2PaleyFrame xi a b)
    (hCard : P.signClass.card = 5) (hT0 : (0 : ZMod 11) ∉ P.signClass)
    (hCap : (supportSites a).card ≤ 8) : (supportSites a).card = 7 := by
  have hLt : (supportSites a).card < (Finset.univ : Finset (ZMod 11)).card := by
    rw [Finset.card_univ,ZMod.card]
    omega
  obtain ⟨x,_,hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hLt
  have hZero : a x = 0 := by
    classical
    simpa only [c22R2_mem_supportSites,not_not] using hx
  obtain ⟨_,_,hRho,hNotOne,hStab⟩ :=
      c22R2_fiveSign_stabilizer_of_actual_zero hxi P hCard hT0 x hZero
  obtain ⟨eps,heps,hSign⟩ := c22R2_fiveSign_nontrivial_stabilizer_is_quadratic_class
    P.signClass hCard hT0 _ hRho hNotOne hStab
  have heps0 : eps ≠ 0 := by rcases heps with h | h <;> norm_num [h]
  exact c22R2_actual_large_support_card_seven_of_quadratic_signClass hxi P eps heps0 hT0 hSign

/-- Exact original support count in the oriented two-site, output
minimum five branch; no separately supplied sign-class hypothesis. -/
theorem c22R2_actual_twoSite_fiveSign_large_support_eq_seven {K : Type*} [Field K] [CharZero K]
    {xi : K} (hxi : IsPrimitiveRoot xi 11) (a b : ZMod 11 → K)
    (hB : (supportSites b).card = 2)
    (hTime : (supportSites a).card + (supportSites b).card ≤ 10)
    (hOutput : (c22R2PlusSupport xi a b).card + (c22R2MinusSupport xi a b).card ≤ 10)
    (hMin : min (c22R2PlusSupport xi a b).card (c22R2MinusSupport xi a b).card = 5) :
    (supportSites a).card = 7 := by
  obtain ⟨S⟩ := c22R2_exists_actualTwoSites_of_support_card_two b hB
  obtain ⟨W⟩ := c22R2_exists_actualOutputPartition_of_twoSite_cap hxi a S hOutput
  let P := c22R2PaleyFrameFromPartition S W true
  have hImage : P.signClass = (c22R2PlusSupport xi a b).image (c22R2PartitionChart S W) :=
    c22R2_paleyFrame_signClass_true S W
  have hLoPlus := min_le_left (c22R2PlusSupport xi a b).card (c22R2MinusSupport xi a b).card
  have hLoMinus := min_le_right (c22R2PlusSupport xi a b).card (c22R2MinusSupport xi a b).card
  have hPlus : (c22R2PlusSupport xi a b).card = 5 := by omega
  have hCard : P.signClass.card = 5 := by
    rw [hImage]
    rw [Finset.card_image_of_injective _ (c22R2PartitionChart_injective S W),hPlus]
  have hT0 : (0 : ZMod 11) ∉ P.signClass := by
    intro h
    rw [hImage] at h
    obtain ⟨y,hy,hZero⟩ := Finset.mem_image.mp h
    have hMissing : c22R2PartitionChart S W W.missing = 0 := by simp [c22R2PartitionChart]
    have hyMissing : y = W.missing :=
      c22R2PartitionChart_injective S W (hZero.trans hMissing.symm)
    have hUnion : y ∈ c22R2PlusSupport xi a b ∪ c22R2MinusSupport xi a b :=
      Finset.mem_union.mpr (Or.inl hy)
    rw [W.union_eq_erase] at hUnion
    exact (Finset.mem_erase.mp hUnion).1 hyMissing
  exact c22R2_actual_support_seven_of_fiveSign_frame hxi P hCard hT0 (by omega)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
