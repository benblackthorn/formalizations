module

public import Cyc22RankTwentyExteriorFactorDimension
public import Cyc22ReducedChannelSupportDichotomy

public section

/-! Conditional width-eleven L17 gap receiver. Slots are the oriented larger/minority time
parities, with unchanged ZMod 11 base keys. For each nonzero vector of the supplied joint
reduced plane, the full primitive lift must furnish joint signed coincidence and a polynomial of
degree at most e−1 on its smaller-frequency channel. These are per-vector readbacks on the
*given residue*; the existence of a single rigid full-support word is not enough. No
construction of the local plane, parity ordering, or normalization compatibility in this leaf.
-/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- The exact signed, degree-bounded readback required from a full
primitive lift of one member of the already chosen reduced plane. -/
structure C22RankTwentyReducedFullLiftReadback (e : ℕ)
    (w : C22RankTwentyReducedWordPair) : Prop where
  rigid : C22ReducedChannelsCoincident
    (fun x => w.1 x + w.2 x) (fun x => w.1 x - w.2 x)
  smaller_budget :
    C22InReducedPolynomialSpace (e - 1) (fun x => w.1 x + w.2 x) ∨
      C22InReducedPolynomialSpace (e - 1) (fun x => w.1 x - w.2 x)

private theorem c22_rankTwenty_small_width_cannot_carry_live_reduced_channel
    (B : Finset (ZMod 11)) (e : ℕ) (he : 0 < e) (heSmall : e ≤ 5) (hB : B.card ≤ 5)
    (f : C22RankTwentyReducedWord) (hf : f ≠ 0)
    (hOff : ∀ x : ZMod 11, x ∉ B → f x = 0)
    (hPoly : C22InReducedPolynomialSpace (e - 1) f) : False := by
  have hCount : (Bᶜ).card + B.card = 11 := by
    simpa only [ZMod.card] using Finset.card_compl_add_card B
  have hFloor := (c22_reduced_nondead_channel_frequency_floor e B.card he (by omega)
    f hPoly hf Bᶜ (by omega) (fun x hx => hOff x (Finset.mem_compl.mp hx))).2
  omega

/-- A live rigid word has no minority component: a live channel with
the smaller degree budget would require at least seven original
sites. The other component is the actual degree-bounded word. -/
theorem c22_rankTwenty_large_component_of_reduced_full_lift
    (B : Finset (ZMod 11)) (e : ℕ) (he : 0 < e) (heSmall : e ≤ 5) (hB : B.card ≤ 5)
    (w : C22RankTwentyReducedWordPair) (hw : w ≠ 0)
    (hMinorityOff : ∀ x : ZMod 11, x ∉ B → w.2 x = 0)
    (hRead : C22RankTwentyReducedFullLiftReadback e w) :
    w.2 = 0 ∧ C22InReducedPolynomialSpace (e - 1) w.1 := by
  have hTwo : (2 : ZMod 11) ≠ 0 := by decide
  rcases hRead.rigid with hSame | hOpp
  · have hz : w.2 = 0 := by
      funext x
      have hAt : w.1 x + w.2 x = w.1 x - w.2 x := hSame x
      have hScaled : (2 : ZMod 11) * w.2 x = 0 := by
        calc
          _ = (w.1 x + w.2 x) - (w.1 x - w.2 x) := by ring
          _ = _ := sub_eq_zero.mpr hAt
      exact (mul_eq_zero.mp hScaled).resolve_left hTwo
    refine ⟨hz, ?_⟩
    rcases hRead.smaller_budget with hPlus | hMinus
    · simpa only [hz, Pi.zero_apply, add_zero] using hPlus
    · simpa only [hz, Pi.zero_apply, sub_zero] using hMinus
  · have hz : w.1 = 0 := by
      funext x
      have hAt : w.1 x + w.2 x = -(w.1 x - w.2 x) := hOpp x
      have hScaled : (2 : ZMod 11) * w.1 x = 0 := by
        calc
          _ = (w.1 x + w.2 x) + (w.1 x - w.2 x) := by ring
          _ = _ := by rw [hAt, neg_add_cancel]
      exact (mul_eq_zero.mp hScaled).resolve_left hTwo
    have hSmallLive : w.2 ≠ 0 := fun hn => hw (Prod.ext hz hn)
    exfalso
    rcases hRead.smaller_budget with hPlus | hMinus
    · have hPoly : C22InReducedPolynomialSpace (e - 1) w.2 := by
        simpa only [hz, Pi.zero_apply, zero_add] using hPlus
      exact c22_rankTwenty_small_width_cannot_carry_live_reduced_channel
        B e he heSmall hB w.2 hSmallLive hMinorityOff hPoly
    · have hPoly : C22InReducedPolynomialSpace (e - 1) (-w.2) := by
        change C22InReducedPolynomialSpace (e - 1) (fun x => -w.2 x)
        simpa only [hz, Pi.zero_apply, zero_sub] using hMinus
      exact c22_rankTwenty_small_width_cannot_carry_live_reduced_channel
        B e he heSmall hB (-w.2) (neg_ne_zero.mpr hSmallLive)
        (fun x hx => by rw [Pi.neg_apply, hMinorityOff x hx, neg_zero]) hPoly

/-- This receiver consumes the actual-lift readbacks as named inputs.
All first components have the common exterior factor for Aᶜ. If
e=r+1, their quotient degree is at most zero, so the whole plane
could have at most dimension one. -/
theorem c22_rankTwenty_widthEleven_gap_two_of_reduced_full_lift_readbacks
    (P : Submodule (ZMod 11) C22RankTwentyReducedWordPair)
    (hDim : Module.finrank (ZMod 11) ↥P = 2)
    (A B : Finset (ZMod 11)) (r e : ℕ) (hA : A.card + r = 11) (hB : B.card = r)
    (hOrdered : r < e) (heSmall : e ≤ 5)
    (hLargeOff : ∀ (u : ↥P) (x : ZMod 11), x ∉ A → u.val.1 x = 0)
    (hSmallOff : ∀ (u : ↥P) (x : ZMod 11), x ∉ B → u.val.2 x = 0)
    (hFullLiftReadback : ∀ u : ↥P, u ≠ 0 → C22RankTwentyReducedFullLiftReadback e u.val) :
    r + 2 ≤ e := by
  classical
  have he : 0 < e := by omega
  have hBsmall : B.card ≤ 5 := by omega
  have hAll (u : ↥P) : u.val.2 = 0 ∧ C22InReducedPolynomialSpace (e - 1) u.val.1 := by
    by_cases hu : u = 0
    · subst u
      constructor
      · rfl
      · refine ⟨0, by simp, ?_⟩
        intro x
        change (0 : Polynomial (ZMod 11)).eval x = 0
        rw [Polynomial.eval_zero]
    · exact c22_rankTwenty_large_component_of_reduced_full_lift B e he heSmall hBsmall
        u.val (fun hz => hu (Subtype.ext hz)) (hSmallOff u) (hFullLiftReadback u hu)
  have hCard : (Aᶜ).card + A.card = 11 := by
    simpa only [ZMod.card] using Finset.card_compl_add_card A
  have hOutside : ∃ x : ZMod 11, x ∉ Aᶜ := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    exact ⟨x, fun h => (Finset.mem_compl.mp h) hx⟩
  by_contra hGap
  have hQuotient0 : e - 1 ≤ (Aᶜ).card := by omega
  have hAtMost := c22_rankTwenty_common_exterior_finrank_le_one P Aᶜ (e - 1)
    hQuotient0 hOutside (fun u => (hAll u).1) (fun u => (hAll u).2)
    (fun u x hx => hLargeOff u x (Finset.mem_compl.mp hx))
  omega

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
