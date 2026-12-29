module

public import RFT31WholeOther

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed ThreePower ThreePower.Amplitude
open scoped Classical

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}
variable {A x v : ZMod n → ℂ}

variable {P Q : Finset (ZMod n)}

theorem complement_transform (ω : ℂ) (x v : ZMod n → ℂ) (k : ZMod n) :
    transform ω (x-v) k = transform ω x k - transform ω v k := by
  simp only [transform,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem Excursion.unused (H : Excursion ω B x v P) {k : ZMod n} (hk : k ∉ P) :
    transform ω (x-v) k = transform ω x k := by
  have hz : transform ω v k = 0 := by
    by_contra h
    exact hk (H.confined (sounded.mpr h))
  rw [complement_transform,hz,sub_zero]

theorem Excursion.used (H : Excursion ω B x v P) (ht : tones ω v = P)
    {k : ZMod n} (hk : k ∈ P) : transform ω (x-v) k = 0 := by
  rw [complement_transform,H.reading k (ht.symm ▸ hk),sub_self]

theorem odd_difference (hω : IsPrimitiveRoot ω n) (hn : n = n/2*2) (x v : ZMod n → ℂ)
    (z : ZMod n) : (n : ℂ) * deltaPair x v z =
      ∑ k : ZMod n, (1-(-1 : ℂ)^(k.val % 2)) * ray ω (x-v) z k := by
  rw [deltaPair,mul_sub,← dual hω,← dual hω,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [neg_add_rev,add_comm (-middle n),midpoint_both hn,character_add hω,
    midpoint_char hω hn,ray]
  ring

theorem Excursion.odd (H : Excursion ω B x v P) (hω : IsPrimitiveRoot ω n)
    (hn : n = n/2*2) (ht : tones ω v = P)
    (hq : ∀ k, k ∈ Q ↔ k.val % 2 = 1 ∧ k ∉ P) (z : ZMod n) :
    (n : ℂ) * deltaPair x v z = 2 * ∑ k ∈ Q, ray ω x z k := by
  rw [odd_difference hω hn,Finset.mul_sum]
  symm
  calc
    _ = ∑ k ∈ Q, (1-(-1 : ℂ)^(k.val % 2)) * ray ω (x-v) z k := by
      apply Finset.sum_congr rfl
      intro k hk
      obtain ⟨ha,hb⟩ := (hq k).mp hk
      rw [ha,pow_one,ray,ray,H.unused hb]
      ring
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      by_cases hp : k ∈ P
      · rw [ray,H.used ht hp,mul_zero,mul_zero]
      have hm : k.val % 2 ≠ 1 := fun h => hk ((hq k).mpr ⟨h,hp⟩)
      rw [show k.val % 2 = 0 by omega,pow_zero,sub_self,zero_mul]

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
