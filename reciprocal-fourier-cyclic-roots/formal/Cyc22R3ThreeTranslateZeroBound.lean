module

public import Cyc22R3ThreeTranslateSignAlgebra
public import Cyc22R3ThreeTranslateSignPatternCount
public import Cyc22R3SameRootModulatedConvolution

public section

/-! Combine the two independent k10 three-translate zero estimates. Three labelled nonzero
coefficients sum to zero. At most two off-support keys vanish because their three signs must
agree. At most one on-support key vanishes because it forces equality of the other two
coefficients; two such keys force three equal coefficients, impossible in characteristic zero.
The final actual-root receiver still takes the literal sign relation and the zero at the missing
key as inputs. No residue-to-char-zero zero converse, no w=1 case, and no global mask or rank
scan. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval)
open C22MatchedJointNormalizedCRT (coefficientSupport mem_coefficientSupport)

/-- Weighted sum of the three translated quadratic characters. -/
def c22R3ThreeTranslateWord {K : Type*} [Field K]
    (T : Finset (ZMod 11)) (b : ZMod 11 → K) (x : ZMod 11) : K :=
  ∑ j ∈ T, b j * (c22R3QuadraticSign (x-j) : K)

/-- Sites in the specified set where the coefficient word vanishes. -/
def c22R3ZeroSitesOn {K : Type*} [Zero K]
    (S : Finset (ZMod 11)) (w : ZMod 11 → K) : Finset (ZMod 11) := S \ coefficientSupport w

theorem mem_c22R3ZeroSitesOn {K : Type*} [Zero K]
    (S : Finset (ZMod 11)) (w : ZMod 11 → K) (x : ZMod 11) :
    x ∈ c22R3ZeroSitesOn S w ↔ x ∈ S ∧ w x = 0 := by
  classical
  simp only [c22R3ZeroSitesOn,Finset.mem_sdiff,mem_coefficientSupport,not_not]

private theorem c22_r3_sum_triple {M : Type*} [AddCommMonoid M]
    (i j k : ZMod 11) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (f : ZMod 11 → M) :
    (∑ x ∈ c22R3W1HoleSet i j k, f x) = f i+f j+f k := by
  have hi : i ∉ ({j,k} : Finset (ZMod 11)) := by simp [hij,hik]
  have hj : j ∉ ({k} : Finset (ZMod 11)) := by simp [hjk]
  rw [c22R3W1HoleSet,Finset.sum_insert hi,Finset.sum_insert hj,Finset.sum_singleton,add_assoc]

private theorem c22_r3_on_first_site_eq {K : Type*} [Field K] [CharZero K]
    (i j k : ZMod 11) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (b : ZMod 11 → K)
    (hi : b i ≠ 0) (hSum : (∑ x ∈ c22R3W1HoleSet i j k, b x) = 0)
    (hZero : c22R3ThreeTranslateWord (c22R3W1HoleSet i j k) b i = 0) : b j = b k := by
  rw [c22_r3_sum_triple i j k hij hik hjk] at hSum
  rw [c22R3ThreeTranslateWord,c22_r3_sum_triple i j k hij hik hjk] at hZero
  exact c22_r3_on_site_other_coefficients_equal (b i) (b j) (b k)
    (c22R3QuadraticSign (i-j)) (c22R3QuadraticSign (i-k)) hi
    (c22_r3_quadraticSign_values_of_ne_zero _ (sub_ne_zero.mpr hij))
    (c22_r3_quadraticSign_values_of_ne_zero _ (sub_ne_zero.mpr hik))
    hSum (by simpa only [sub_self,c22_r3_quadraticSign_zero,
        Int.cast_zero,mul_zero,zero_add] using hZero)

/-- Counts outside the literal three sites, inside those same sites,
and on the whole label space, in that order. -/
theorem c22_r3_three_translate_zero_bounds {K : Type*} [Field K] [CharZero K]
    (T : Finset (ZMod 11)) (b : ZMod 11 → K) (hCard : T.card = 3)
    (hLive : ∀ j ∈ T, b j ≠ 0) (hSum : (∑ j ∈ T, b j) = 0) :
    let g := c22R3ThreeTranslateWord T b
    (c22R3ZeroSitesOn (Tᶜ) g).card ≤ 2 ∧
    (c22R3ZeroSitesOn T g).card ≤ 1 ∧
    (c22R3ZeroSitesOn Finset.univ g).card ≤ 3 := by
  obtain ⟨i,j,k,hij,hik,hjk,hT⟩ := Finset.card_eq_three.mp hCard
  change T = c22R3W1HoleSet i j k at hT
  subst T
  let T := c22R3W1HoleSet i j k
  let g := c22R3ThreeTranslateWord T b
  have hBi : b i ≠ 0 := hLive i (by simp [c22R3W1HoleSet])
  have hBj : b j ≠ 0 := hLive j (by simp [c22R3W1HoleSet])
  have hBk : b k ≠ 0 := hLive k (by simp [c22R3W1HoleSet])
  have hTotal : b i+b j+b k = 0 := (c22_r3_sum_triple i j k hij hik hjk b).symm.trans hSum
  have hOffSub : c22R3ZeroSitesOn (Tᶜ) g ⊆ c22R3UnanimousOffSites i j k := by
    intro x hx
    obtain ⟨hOff,hZero⟩ := (mem_c22R3ZeroSitesOn _ _ x).mp hx
    have hOut : x ∉ T := Finset.mem_compl.mp hOff
    have hxi : x ≠ i := fun h => hOut (by simp [T,c22R3W1HoleSet,h])
    have hxj : x ≠ j := fun h => hOut (by simp [T,c22R3W1HoleSet,h])
    have hxk : x ≠ k := fun h => hOut (by simp [T,c22R3W1HoleSet,h])
    have hEval : g x = b i*(c22R3QuadraticSign (x-i) : K) +
        b j*(c22R3QuadraticSign (x-j) : K) + b k*(c22R3QuadraticSign (x-k) : K) :=
      c22_r3_sum_triple i j k hij hik hjk (fun y => b y*(c22R3QuadraticSign (x-y) : K))
    exact Finset.mem_filter.mpr ⟨hOff,c22_r3_three_nonzero_uniform_sign_of_zero
      (b i) (b j) (b k) _ _ _ hBi hBj hBk
      (c22_r3_quadraticSign_values_of_ne_zero _ (sub_ne_zero.mpr hxi))
      (c22_r3_quadraticSign_values_of_ne_zero _ (sub_ne_zero.mpr hxj))
      (c22_r3_quadraticSign_values_of_ne_zero _ (sub_ne_zero.mpr hxk))
      hTotal (hEval.symm.trans hZero)⟩
  have hOff : (c22R3ZeroSitesOn (Tᶜ) g).card ≤ 2 :=
    (Finset.card_le_card hOffSub).trans (c22_r3_unanimous_off_sites_card_le_two i j k hij hik hjk)
  have hMaskJ : c22R3W1HoleSet j i k = T := by
    ext x
    simp [T,c22R3W1HoleSet,or_left_comm]
  have hMaskK : c22R3W1HoleSet k i j = T := by
    ext x
    simp [T,c22R3W1HoleSet,or_left_comm,or_comm]
  have hZi (hz : g i = 0) : b j = b k :=
    c22_r3_on_first_site_eq i j k hij hik hjk b hBi hSum hz
  have hZj (hz : g j = 0) : b i = b k :=
    c22_r3_on_first_site_eq j i k hij.symm hjk hik b hBj (by rw [hMaskJ]; exact hSum)
      (by rw [hMaskJ]; exact hz)
  have hZk (hz : g k = 0) : b i = b j :=
    c22_r3_on_first_site_eq k i j hik.symm hjk.symm hij b hBk (by rw [hMaskK]; exact hSum)
      (by rw [hMaskK]; exact hz)
  have hImpossible (h₁ : b i = b j) (h₂ : b j = b k) : False := by
    have hz : (3 : K)*b k = 0 := by
      calc
        _ = b i+b j+b k := by rw [h₁,h₂]; ring
        _ = 0 := hTotal
    exact (mul_ne_zero (by norm_num : (3 : K) ≠ 0) hBk) hz
  have hInside : (c22R3ZeroSitesOn T g).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hxT,hX⟩ := (mem_c22R3ZeroSitesOn _ _ x).mp hx
    obtain ⟨hyT,hY⟩ := (mem_c22R3ZeroSitesOn _ _ y).mp hy
    have hxc : x = i ∨ x = j ∨ x = k := by
      simpa only [T,c22R3W1HoleSet,Finset.mem_insert,Finset.mem_singleton] using hxT
    have hyc : y = i ∨ y = j ∨ y = k := by
      simpa only [T,c22R3W1HoleSet,Finset.mem_insert,Finset.mem_singleton] using hyT
    rcases hxc with rfl | rfl | rfl <;> rcases hyc with rfl | rfl | rfl
    · rfl
    · exact False.elim (hImpossible ((hZj hY).trans (hZi hX).symm) (hZi hX))
    · exact False.elim (hImpossible (hZk hY) (hZi hX))
    · exact False.elim (hImpossible ((hZj hX).trans (hZi hY).symm) (hZi hY))
    · rfl
    · exact False.elim (hImpossible (hZk hY) ((hZk hY).symm.trans (hZj hX)))
    · exact False.elim (hImpossible (hZk hX) (hZi hY))
    · exact False.elim (hImpossible (hZk hX) ((hZk hX).symm.trans (hZj hY)))
    · rfl
  have hUnion : c22R3ZeroSitesOn Finset.univ g =
      c22R3ZeroSitesOn (Tᶜ) g ∪ c22R3ZeroSitesOn T g := by
    ext x
    by_cases hx : x ∈ T <;> simp [mem_c22R3ZeroSitesOn,Finset.mem_compl,hx]
  have hWhole : (c22R3ZeroSitesOn Finset.univ g).card ≤ 3 := by
    rw [hUnion]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hOff hInside)
  exact ⟨hOff,hInside,hWhole⟩

theorem c22_r3_three_translate_output_support_ge_eight {K : Type*} [Field K] [CharZero K]
    (T : Finset (ZMod 11)) (a b : ZMod 11 → K) (kap : K) (hKap : kap ≠ 0)
    (hCard : T.card = 3) (hLive : ∀ j ∈ T, b j ≠ 0) (hSum : (∑ j ∈ T, b j) = 0)
    (hConv : ∀ x, a x = kap * c22R3ThreeTranslateWord T b x) : 8 ≤ (coefficientSupport a).card := by
  have hZeroEq : c22R3ZeroSitesOn Finset.univ a =
      c22R3ZeroSitesOn Finset.univ (c22R3ThreeTranslateWord T b) := by
    ext x
    simp only [mem_c22R3ZeroSitesOn,Finset.mem_univ,true_and,hConv x,mul_eq_zero,hKap,false_or]
  have hCompl : (coefficientSupport a)ᶜ = c22R3ZeroSitesOn Finset.univ a := by
    ext x
    classical
    simp [mem_c22R3ZeroSitesOn,Finset.mem_compl,mem_coefficientSupport]
  have hZeros := (c22_r3_three_translate_zero_bounds T b hCard hLive hSum).2.2
  have hBound : ((coefficientSupport a)ᶜ).card ≤ 3 := by rw [hCompl,hZeroEq]; exact hZeros
  have hSize := Finset.card_compl_add_card (coefficientSupport a)
  rw [ZMod.card] at hSize
  omega

/-- Conditional closure for the supplied original sign relation,
valid at either exact primitive orientation. -/
theorem c22_r3_seven_three_literal_sign_impossible {K : Type*} [Field K] [CharZero K]
    (xi : K) (hxi : IsPrimitiveRoot xi 11) (a b : ZMod 11 → K) (m : ZMod 11)
    (eps : K) (heps : eps ≠ 0) (hSeven : (coefficientSupport a).card = 7)
    (hThree : (coefficientSupport b).card = 3)
    (hMissing : fourierEval xi a m = 0 ∧ fourierEval xi b m = 0)
    (hSign : ∀ y ≠ m, fourierEval xi a y =
      eps * (c22R3QuadraticSign (y-m) : K) * fourierEval xi b y) : False := by
  let aM := c22R3ModulatedWord xi m a
  let bM := c22R3ModulatedWord xi m b
  let T := coefficientSupport b
  obtain ⟨hKap,hT,hA,hB,hSum,hConv⟩ :=
    c22_r3_labeled_modulated_three_translate xi hxi a b m eps heps hThree hMissing hSign
  have hLive (j : ZMod 11) (hj : j ∈ T) : bM j ≠ 0 := by
    apply (mem_coefficientSupport bM j).mp
    rw [hB]
    exact hj
  have hEnough := c22_r3_three_translate_output_support_ge_eight T aM bM
    (c22R3GaussFactor xi eps) hKap hT hLive hSum hConv
  change 8 ≤ (coefficientSupport (c22R3ModulatedWord xi m a)).card at hEnough
  rw [hA,hSeven] at hEnough
  omega

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
