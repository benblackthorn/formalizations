module

public import Cyc22R3W1QuarticDenominator
public import Cyc22R3ActualSameRootGauss
public import Mathlib.Data.Finset.Card

public section

/-! The literal F11 translate-sign count for k10 L37. Every distinct pair of anchors is affinely
equivalent to (0,1). Multiplicativity and the square of the common nonzero sign make its
correlation invariant, without moving any actual support in the consumer. The sole
kernel-reduced scalar check here has eleven inputs: chi(x) chi(x−1) for x=0..10 is
0,0,−1,−1,+1,+1,−1,+1,+1,−1,−1. For three distinct anchors the complement has eight sites. Each
pair contributes at most zero on that complement; the inside contribution is its single
third-site product, at least −1. The integer unanimity indicator is exactly one fourth of one
plus the three pair products. No mask census or rank inference. -/

open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

theorem c22_r3_tripleMask_card (i j k : ZMod 11) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (c22R3W1HoleSet i j k).card = 3 := by
  have hi : i ∉ ({j,k} : Finset (ZMod 11)) := by simp [hij,hik]
  have hj : j ∉ ({k} : Finset (ZMod 11)) := by simp [hjk]
  rw [c22R3W1HoleSet,Finset.card_insert_of_notMem hi,
      Finset.card_insert_of_notMem hj,Finset.card_singleton]

private theorem c22_r3_base_pair_correlation :
    (∑ x : ZMod 11, c22R3QuadraticSign x * c22R3QuadraticSign (x-1)) = -1 := by decide

theorem c22_r3_translate_pair_correlation (i j : ZMod 11) (hij : i ≠ j) :
    (∑ x : ZMod 11, c22R3QuadraticSign (x-i) * c22R3QuadraticSign (x-j)) = -1 := by
  let d := j-i
  have hd : d ≠ 0 := sub_ne_zero.mpr hij.symm
  let rekey : ZMod 11 ≃ ZMod 11 :=
    { toFun := fun t => i+d*t
      invFun := fun x => d⁻¹*(x-i)
      left_inv := fun t => by
        change d⁻¹*(i+d*t-i) = t
        rw [show i+d*t-i = d*t by ring,← mul_assoc,inv_mul_cancel₀ hd,one_mul]
      right_inv := fun x => by
        change i+d*(d⁻¹*(x-i)) = x
        rw [← mul_assoc,mul_inv_cancel₀ hd,one_mul]
        ring }
  have hSq : c22R3QuadraticSign d * c22R3QuadraticSign d = 1 := by
    rcases c22_r3_quadraticSign_values_of_ne_zero d hd with h | h <;> norm_num [h]
  calc
    _ = ∑ t : ZMod 11,
        c22R3QuadraticSign (i+d*t-i) * c22R3QuadraticSign (i+d*t-j) := by
      symm
      exact Fintype.sum_equiv rekey _ _ (fun _ => rfl)
    _ = ∑ t : ZMod 11, c22R3QuadraticSign t * c22R3QuadraticSign (t-1) := by
      refine Finset.sum_congr rfl ?_
      intro t _
      have hi : i+d*t-i = d*t := by ring
      have hj : i+d*t-j = d*(t-1) := by dsimp [d]; ring
      rw [hi,hj,c22_r3_quadraticSign_mul d t,c22_r3_quadraticSign_mul d (t-1)]
      calc
        _ = (c22R3QuadraticSign d * c22R3QuadraticSign d) *
            (c22R3QuadraticSign t * c22R3QuadraticSign (t-1)) := by ring
        _ = _ := by rw [hSq,one_mul]
    _ = -1 := c22_r3_base_pair_correlation

private theorem c22_r3_pairOnTriple_complement_nonpos (i j k : ZMod 11)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (∑ x ∈ (c22R3W1HoleSet i j k)ᶜ,
      c22R3QuadraticSign (x-i) * c22R3QuadraticSign (x-j)) ≤ 0 := by
  let pair : ZMod 11 → ℤ := fun x => c22R3QuadraticSign (x-i) * c22R3QuadraticSign (x-j)
  have hi : i ∉ ({j,k} : Finset (ZMod 11)) := by simp [hij,hik]
  have hj : j ∉ ({k} : Finset (ZMod 11)) := by simp [hjk]
  have hOn : (∑ x ∈ c22R3W1HoleSet i j k, pair x) = pair k := by
    rw [c22R3W1HoleSet,Finset.sum_insert hi,Finset.sum_insert hj,Finset.sum_singleton]
    simp only [pair,sub_self,c22_r3_quadraticSign_zero,zero_mul,mul_zero,zero_add]
  have hOff := Finset.sum_compl_add_sum (c22R3W1HoleSet i j k) pair
  have hAll : (∑ x : ZMod 11, pair x) = -1 := c22_r3_translate_pair_correlation i j hij
  rw [hOn,hAll] at hOff
  have hTail : -1 ≤ pair k := by
    change -1 ≤ c22R3QuadraticSign (k-i) * c22R3QuadraticSign (k-j)
    rcases c22_r3_quadraticSign_values_of_ne_zero _ (sub_ne_zero.mpr hik.symm) with hp | hp <;>
      rcases c22_r3_quadraticSign_values_of_ne_zero _ (sub_ne_zero.mpr hjk.symm) with hq | hq <;>
      norm_num [hp,hq]
  change (∑ x ∈ (c22R3W1HoleSet i j k)ᶜ, pair x) ≤ 0
  omega

/-- Agreement of the three translated quadratic signs at the given site. -/
abbrev c22R3UnanimousAt (i j k x : ZMod 11) : Prop :=
  c22R3QuadraticSign (x-i) = c22R3QuadraticSign (x-j) ∧
    c22R3QuadraticSign (x-j) = c22R3QuadraticSign (x-k)

/-- Sites off the three shifts where the translated signs all agree. -/
@[expose] def c22R3UnanimousOffSites (i j k : ZMod 11) : Finset (ZMod 11) :=
  ((c22R3W1HoleSet i j k)ᶜ).filter (c22R3UnanimousAt i j k)

private theorem c22_r3_unanimous_indicator (a b c : ℤ)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) :
    (if a = b ∧ b = c then (4 : ℤ) else 0) = 1+a*b+a*c+b*c := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    norm_num

theorem c22_r3_unanimous_off_sites_card_le_two (i j k : ZMod 11)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (c22R3UnanimousOffSites i j k).card ≤ 2 := by
  let O := (c22R3W1HoleSet i j k)ᶜ
  let U := c22R3UnanimousOffSites i j k
  let p (x : ZMod 11) := c22R3QuadraticSign (x-i)
  let q (x : ZMod 11) := c22R3QuadraticSign (x-j)
  let r (x : ZMod 11) := c22R3QuadraticSign (x-k)
  have hCard : O.card = 8 := by
    change ((c22R3W1HoleSet i j k)ᶜ).card = 8
    rw [Finset.card_compl,ZMod.card,c22_r3_tripleMask_card i j k hij hik hjk]
  have hSwap : c22R3W1HoleSet i k j = c22R3W1HoleSet i j k := by
    ext x
    simp [c22R3W1HoleSet,or_comm]
  have hRotate : c22R3W1HoleSet j k i = c22R3W1HoleSet i j k := by
    ext x
    simp [c22R3W1HoleSet,or_left_comm,or_comm]
  have hpq : (∑ x ∈ O, p x*q x) ≤ 0 := c22_r3_pairOnTriple_complement_nonpos i j k hij hik hjk
  have hpr : (∑ x ∈ O, p x*r x) ≤ 0 := by
    simpa only [hSwap] using c22_r3_pairOnTriple_complement_nonpos i k j hik hij hjk.symm
  have hqr : (∑ x ∈ O, q x*r x) ≤ 0 := by
    simpa only [hRotate] using c22_r3_pairOnTriple_complement_nonpos j k i hjk hij.symm hik.symm
  have hPoint (x : ZMod 11) (hx : x ∈ O) :
      (if c22R3UnanimousAt i j k x then (4 : ℤ) else 0) = 1+p x*q x+p x*r x+q x*r x := by
    have hOut : x ∉ c22R3W1HoleSet i j k := Finset.mem_compl.mp hx
    have hxi : x ≠ i := fun h => hOut (by simp [c22R3W1HoleSet,h])
    have hxj : x ≠ j := fun h => hOut (by simp [c22R3W1HoleSet,h])
    have hxk : x ≠ k := fun h => hOut (by simp [c22R3W1HoleSet,h])
    exact c22_r3_unanimous_indicator (p x) (q x) (r x)
      (c22_r3_quadraticSign_values_of_ne_zero _ (sub_ne_zero.mpr hxi))
      (c22_r3_quadraticSign_values_of_ne_zero _ (sub_ne_zero.mpr hxj))
      (c22_r3_quadraticSign_values_of_ne_zero _ (sub_ne_zero.mpr hxk))
  have hSum : (4 : ℤ) * (U.card : ℤ) =
      (O.card : ℤ) + (∑ x ∈ O, p x*q x) + (∑ x ∈ O, p x*r x) + (∑ x ∈ O, q x*r x) := by
    calc
      _ = ∑ x ∈ O, if c22R3UnanimousAt i j k x then (4 : ℤ) else 0 := by
        rw [← Finset.sum_filter]
        change (4 : ℤ) * (U.card : ℤ) = ∑ x ∈ U, (4 : ℤ)
        simp only [Finset.sum_const,nsmul_eq_mul]
        ring
      _ = ∑ x ∈ O, (1+p x*q x+p x*r x+q x*r x) := Finset.sum_congr rfl hPoint
      _ = _ := by simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
  change U.card ≤ 2
  rw [hCard] at hSum
  omega

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
