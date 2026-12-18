module

public import ConductorDescent.Applications.BandDistinct

/-!
# A common divisor which does not divide the dual pair

After division by the greatest common divisor, coprimality
controls any relation between the two quotients. A common
factor of the rows must be lost on the dual side.
-/

public section

namespace ConductorDescent.HeightFactors

open Polynomial

variable {K : Type*} [Field K] [GCDMonoid K[X]] {P Q R S : K[X]} {w : ℕ}

private theorem exchange (hq : Q ≠ 0) (he : P * R + Q * S = 0)
    (hc : gcd P Q ∣ R) (hd : gcd P Q ∣ S) : P ∣ S := by
  let D := gcd P Q
  have hn : D ≠ 0 := by
    intro hz
    have hq' : D ∣ Q := gcd_dvd_right _ _
    exact hq (zero_dvd_iff.mp (hz ▸ hq'))
  have hp' : D * (P / D) = P :=
    EuclideanDomain.mul_div_cancel' hn (gcd_dvd_left _ _)
  have hq' : D * (Q / D) = Q :=
    EuclideanDomain.mul_div_cancel' hn (gcd_dvd_right _ _)
  obtain ⟨A, hA⟩ := hc
  obtain ⟨B, hB⟩ := hd
  have e : (P / D) * A + (Q / D) * B = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero hn hn)
    rw [mul_zero, mul_add, mul_mul_mul_comm D D _ A, mul_mul_mul_comm D D _ B, hp', hq']
    exact hA ▸ hB ▸ he
  have cop : IsCoprime (P / D) (Q / D) := isCoprime_div_gcd_div_gcd hq
  have hx : P / D ∣ B := cop.dvd_of_dvd_mul_left (by
    rw [eq_neg_of_add_eq_zero_right e, dvd_neg]
    exact dvd_mul_right _ _)
  simpa only [hp', hB] using mul_dvd_mul_left D hx

theorem Distinct.unbalanced (h : Distinct w P Q R S) :
    ¬(gcd P Q ∣ R ∧ gcd P Q ∣ S) :=
  fun hb => h.opposite (exchange (positive h.pos h.second) h.products hb.1 hb.2)

omit [GCDMonoid K[X]] in
private theorem reverse_dvd (h : P ∣ Q) (hne : Q ≠ 0)
    (hdeg : Q.natDegree ≤ P.natDegree) : Q ∣ P := by
  obtain ⟨x, hx⟩ := scalar h hne hdeg
  have h₀ : x ≠ 0 := by
    intro hz
    exact hne (by rw [hx, hz, map_zero, zero_mul])
  refine ⟨C x⁻¹, ?_⟩
  rw [hx, mul_right_comm, ← map_mul, mul_inv_cancel₀ h₀, map_one, one_mul]

theorem Distinct.strict (h : Distinct w P Q R S) : (gcd P Q).natDegree < w := by
  by_contra! hn
  have hd := reverse_dvd (gcd_dvd_left P Q) (positive h.pos h.first) (h.first.le.trans hn)
  exact h.direct (hd.trans (gcd_dvd_right _ _))

theorem Distinct.lower (h : Distinct w P Q R S) (a : K)
    (hp : X - C a ∣ P) (hq : X - C a ∣ Q) (hr : X - C a ∣ R) (hs : X - C a ∣ S) :
    2 ≤ (gcd P Q).natDegree := by
  by_contra! hn
  have hc : X - C a ∣ gcd P Q := dvd_gcd hp hq
  have hz : gcd P Q ≠ 0 := by
    intro he
    have hd := gcd_dvd_left P Q
    rw [he, zero_dvd_iff] at hd
    exact positive h.pos h.first hd
  have he := reverse_dvd hc hz (by rw [natDegree_X_sub_C]; omega)
  exact h.unbalanced ⟨he.trans hr, he.trans hs⟩

end ConductorDescent.HeightFactors
