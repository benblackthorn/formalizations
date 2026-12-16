module

public import ApproximateDuality
import ADParity
import ADBinary
import ADSharp
import ADCosets
import ADPower

/-! # Proofs: the rank of parity lifts, the sharpness examples and constant cosets

Each claim of `ApproximateDuality` is proved from the existing developments.

* `parityRank_verified` uses `parity_rank` (`ADParity`): the unit-vector minor of a lift has odd
  determinant, and the ordinary `0/1` dot product is a lift of rank `n`.
* `dot_constant_cosets` puts a nonempty product of sets with constant dot product into constant
  cosets, through `extend_constant` (`ADCosets`) for `perfect_signPairing` and
  `binarySign_injective` (`ADBinary`).
* `sharp_verified` uses `binary_sharp`, `bernoulli_bias` and `two_rpow_neg_le_sharp_bias`
  (`ADSharp`), with constant `c = 1/8`; a constant product of sets lies in constant cosets of at
  least the same masses. Sets of mass at least `2^(-L) > 0` are nonempty.
* `layer_verified` uses `layer_sharp` (`ADSharp`), which holds for every `n ≥ 1`, so `N = 1`;
  a constant product of sets lies in constant cosets that meet the layer in at least as many
  words. An empty side meets the layer in no word.
* `cosets_verified` uses `extend_constant` (`ADCosets`) and `perfect.orthogonal_of_constant`
  (`ADPower`).

No outside premise is used.
-/

public section
noncomputable section

namespace ApproximateDuality.Rank

/-- Claim `parity-rank`: the least rational rank of an integer lift of the binary inner product
in dimension `n` is `n`. -/
theorem parityRank_verified : parityRank := fun n =>
  ⟨(parity_rank n).1, fun M hM => (parity_rank n).2 ⟨M, hM, rfl⟩⟩

/-- A nonempty product `A × B` of binary sets on which the dot product is constant lies in a
product of cosets `(x + H) × (y + K)` on which the dot product keeps the value `dot x y`. This
is `extend_constant` for the sign pairing, whose values determine the dot product. -/
theorem dot_constant_cosets {n : ℕ} {A B : Finset (Fin n → ZMod 2)} {x y : Fin n → ZMod 2}
    {b : ZMod 2} (hx : x ∈ A) (hy : y ∈ B) (hc : ∀ z ∈ A, ∀ w ∈ B, dot z w = b) :
    ∃ H K : AddSubgroup (Fin n → ZMod 2), (∀ z ∈ A, z - x ∈ H) ∧ (∀ w ∈ B, w - y ∈ K) ∧
      ∀ z w, z - x ∈ H → w - y ∈ K → dot z w = dot x y := by
  have hsign : ∀ z ∈ (A : Set (Fin n → ZMod 2)), ∀ w ∈ (B : Set (Fin n → ZMod 2)),
      signPairing n z w = signPairing n x y := fun z hz w hw =>
    congrArg binarySign ((hc z hz w hw).trans (hc x hx y hy).symm)
  obtain ⟨H, K, hA, hB, hHK, -⟩ :=
    extend_constant (perfect_signPairing n) (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hsign
  exact ⟨H, K, hA, hB, fun z w hz hw => binarySign_injective (hHK z w hz hw)⟩

open Classical in
/-- Claim `sharp`: Bernoulli coordinates of parameter `√(h/n)/4` have bias
`(1 - 2θ²)^n ≥ 2^(-h)`, and for every product `A × B` of sets on which the dot product is
constant, some side loses at least `√(nh)/8` bits. -/
theorem sharp_verified : sharp := by
  refine ⟨1 / 8, by norm_num, fun n h hn h0 hhn p r hp hr => ?_⟩
  -- The mass equations of the statement are the Bernoulli masses `bitMass` of `ADSharp`.
  have hbit : ∀ a : ZMod 2, (if a = 0 then 1 - Real.sqrt (h / n) / 4 else Real.sqrt (h / n) / 4)
      = bitMass (Real.sqrt (h / n) / 4) a := by
    intro a
    have h1 : (1 : ZMod 2) ≠ 0 := by decide
    rcases zmod_two_eq_zero_or_one a with rfl | rfl
    · rw [bitMass_zero, ite_eq_left rfl]
    · rw [bitMass_one, ite_eq_right h1]
  have hp' : ∀ x, p.mass x = ∏ i, bitMass (Real.sqrt (h / n) / 4) (x i) := fun x => by
    rw [hp]
    simp only [hbit]
  have hr' : ∀ y, r.mass y = ∏ i, bitMass (Real.sqrt (h / n) / 4) (y i) := fun y => by
    rw [hr]
    simp only [hbit]
  refine ⟨bernoulli_bias p r hp' hr', two_rpow_neg_le_sharp_bias hn h0 hhn,
    fun A B L ⟨b, hc⟩ hA hB => ?_⟩
  -- Both sets are nonempty, since their masses are at least `2^(-L) > 0`.
  have hL : (0 : ℝ) < (2 : ℝ) ^ (-L) := Real.rpow_pos_of_pos two_pos _
  obtain ⟨x, hx⟩ : A.Nonempty := Finset.ne_empty_iff_nonempty.mp fun hA0 => by
    rw [hA0, Finset.sum_empty] at hA
    linarith
  obtain ⟨y, hy⟩ : B.Nonempty := Finset.ne_empty_iff_nonempty.mp fun hB0 => by
    rw [hB0, Finset.sum_empty] at hB
    linarith
  -- The constant product `A × B` lies in constant cosets, whose masses are at least as large.
  obtain ⟨H, K, hAH, hBK, hHK⟩ := dot_constant_cosets hx hy hc
  have hmono : ∀ (q : Law (Fin n → ZMod 2)) (C : Finset (Fin n → ZMod 2))
      (G : AddSubgroup (Fin n → ZMod 2)) (v : Fin n → ZMod 2),
      (∀ z ∈ C, z - v ∈ G) → ∑ z ∈ C, q.mass z ≤ cosetMass q G v := by
    intro q C G v hC
    unfold cosetMass
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ z, hC z hz⟩)
      (fun z _ _ => q.nonneg z)
  have hrect : rectangle p r dot L :=
    ⟨H, K, x, y, hA.trans (hmono p A H x hAH), hB.trans (hmono r B K y hBK), hHK⟩
  have hloss := (binary_sharp hn h0 hhn p r hp' hr').2 L hrect
  exact le_trans (by linarith : 1 / 8 * Real.sqrt (n * h) ≤ Real.sqrt (n * h) / 8) hloss

open Classical in
/-- Claim `layer`: for every `n ≥ 1` the words of weight `⌊√n/3⌋` have bias at least `7/9`,
and for every product `A × B` of sets on which the dot product is constant, the smaller of
`A` and `B` meets at most a `2^(1 - ⌊√n/3⌋)` fraction of the layer. -/
theorem layer_verified : layer := by
  refine ⟨1, fun n hn S hS => ?_⟩
  have hSeq : S = _root_.ApproximateDuality.layer n ⌊Real.sqrt n / 3⌋₊ := by
    ext x
    rw [hS, mem_layer]
  subst hSeq
  obtain ⟨hbias, hrect⟩ := layer_sharp hn
  refine ⟨hbias, fun A B hconst => ?_⟩
  obtain ⟨b, hc⟩ := hconst
  have hcard : (0 : ℝ) ≤ (_root_.ApproximateDuality.layer n ⌊Real.sqrt n / 3⌋₊).card :=
    Nat.cast_nonneg _
  have hbound : (0 : ℝ) ≤ (2 : ℝ) ^ (1 - (⌊Real.sqrt n / 3⌋₊ : ℝ)) :=
    (Real.rpow_pos_of_pos two_pos _).le
  -- An empty side keeps nothing of the layer.
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · rw [Finset.empty_inter, Finset.card_empty, Nat.cast_zero, min_eq_left (Nat.cast_nonneg _),
      zero_div]
    exact hbound
  rcases B.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · rw [Finset.empty_inter, Finset.card_empty, Nat.cast_zero, min_eq_right (Nat.cast_nonneg _),
      zero_div]
    exact hbound
  -- The constant product `A × B` lies in constant cosets, which meet the layer in more words.
  obtain ⟨H, K, hAH, hBK, hHK⟩ := dot_constant_cosets hx hy hc
  have hsub : ∀ (C : Finset (Fin n → ZMod 2)) (G : AddSubgroup (Fin n → ZMod 2))
      (v : Fin n → ZMod 2), (∀ z ∈ C, z - v ∈ G) →
      ((C ∩ _root_.ApproximateDuality.layer n ⌊Real.sqrt n / 3⌋₊).card : ℝ) ≤
        ((_root_.ApproximateDuality.layer n ⌊Real.sqrt n / 3⌋₊).filter
          fun z => z - v ∈ G).card := fun C G v hC =>
    Nat.cast_le.mpr (Finset.card_le_card fun z hz =>
      Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hz).2, hC z (Finset.mem_inter.mp hz).1⟩)
  rcases hrect H K x y hHK with h | h
  · exact (div_le_div_of_nonneg_right ((min_le_left _ _).trans (hsub A H x hAH)) hcard).trans h
  · exact (div_le_div_of_nonneg_right ((min_le_right _ _).trans (hsub B K y hBK)) hcard).trans h

/-- Claim `cosets`: a nonempty constant rectangle of a character pairing extends to a constant
product of cosets, and constant products of cosets have orthogonal direction groups. -/
theorem cosets_verified : cosets := by
  intro F B _ _ _ _ e he
  refine ⟨fun S T x y hx hy hc => ?_,
    fun H K x y hc => perfect.orthogonal_of_constant he hc⟩
  obtain ⟨H, K, hS, hT, hHK, -⟩ := extend_constant he hx hy hc
  exact ⟨H, K, hS, hT, hHK⟩

end ApproximateDuality.Rank
