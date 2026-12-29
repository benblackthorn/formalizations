module

public import Cyc22CapChannels
public import Cyc22CapWave
public import Cyc22SquarePrimeCut

/-! Compare two physical dependences by a common anchored cross-product. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixPower

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {X Y C D E : Keys} {A B A' B' : Signal}

/-- Weighted pointwise difference of two polynomial functions. -/
@[expose] def cross (a b : ℂ) (P Q : Signal) : Signal :=
  fun x => a * P x - b * Q x

theorem cross_eval (q : C22ProjectiveRoot) (a b : ℂ) (P Q : Signal) (t : F) :
    ft q (cross a b P Q) t = a * ft q P t - b * ft q Q t := by
  rw [ft_wave, ft_wave, ft_wave, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  simp only [cross]
  ring

theorem ft_zero_at (q : C22ProjectiveRoot) (t : F) : ft q 0 t = 0 := by
  rw [ft_wave]
  simp

theorem cut_neg {P : Signal} (h : Zeros C (ft q P)) : Zeros C (ft q (-P)) := by
  intro t ht
  rw [ft_wave]
  have hz := h t ht
  rw [ft_wave] at hz
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, hz, neg_zero]

theorem within_outside {P : Signal} {x : F}
    (hp : Within X P) (hx : x ∉ X) : P x = 0 := by
  by_contra hn
  exact hx (hp x hn)

theorem plus_on (w : ChannelsAt q X Y C D A B) (h : Y ⊆ X) :
    Within X (A + B) := by
  intro x hx
  by_contra hn
  apply hx
  rw [Pi.add_apply, within_outside w.left hn,
    within_outside w.right (fun t => hn (h t)), add_zero]

theorem plus_live (w : ChannelsAt q X Y C D A B) (h : Y.card ≤ D.card) :
    A + B ≠ 0 := by
  intro he
  have hu : Within Y (A - B) := by
    intro x hx
    by_contra hn
    have hz := within_outside w.right hn
    have ha := congrFun he x
    rw [Pi.add_apply, hz, add_zero, Pi.zero_apply] at ha
    exact hx (by rw [Pi.sub_apply, ha, hz, sub_zero])
  have hm : A - B = 0 := prime_cut hu w.minus h
  have hab : A = B := sub_eq_zero.mp hm
  have hb : B = 0 := by
    funext x
    have htwo := congrFun he x
    rw [Pi.add_apply, hab, ← two_mul, Pi.zero_apply] at htwo
    exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)
  exact w.nontrivial ⟨hab.trans hb, hb⟩

theorem anchored_plus {P Q : Signal} (hs : X.card = 6) (hc : C.card = 5)
    (hp : Within X P) (hq : Within X Q) (zp : Zeros C (ft q P))
    (zq : Zeros C (ft q Q)) (x : F) (hx : Q x ≠ 0) :
    cross (Q x) (P x) P Q = 0 := by
  have hm := hq x hx
  have hw : Within (X.erase x) (cross (Q x) (P x) P Q) := by
    intro u hu
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · intro h
      subst u
      apply hu
      unfold cross
      ring
    · by_contra hn
      exact hu (by simp [cross, within_outside hp hn, within_outside hq hn])
  have hz : Zeros C (ft q (cross (Q x) (P x) P Q)) := by
    intro u h
    rw [cross_eval, zp u h, zq u h, mul_zero, mul_zero, sub_zero]
  apply prime_cut hw hz
  rw [Finset.card_erase_of_mem hm, hs, hc]

theorem gain (w : ChannelsAt q X Y C D A B) (v : ChannelsAt q X Y C E A' B')
    (hy : Y ⊆ X) (hs : X.card = 6) (hc : C.card = 5)
    (hi : Y.card ≤ (D ∩ E).card) :
    Zeros E (ft q (A - B)) := by
  have hde : D ∩ E ⊆ E := fun _ ht => (Finset.mem_inter.mp ht).2
  have hv := plus_live v (hi.trans (Finset.card_le_card hde))
  have hex : ∃ x : F, (A' + B') x ≠ 0 := by
    by_contra ha
    apply hv
    funext x
    exact not_ne_iff.mp (fun hx => ha ⟨x, hx⟩)
  obtain ⟨x, hx⟩ := hex
  have hP := anchored_plus hs hc (plus_on w hy) (plus_on v hy) w.plus v.plus x hx
  let K := cross ((A' + B') x) ((A + B) x) (A - B) (A' - B')
  have hK : Within Y K := by
    intro u hu
    by_contra hn
    have ht := congrFun hP u
    simp only [cross, Pi.add_apply, Pi.zero_apply, within_outside w.right hn,
      within_outside v.right hn, add_zero] at ht
    apply hu
    simpa only [K, cross, Pi.sub_apply, Pi.add_apply, within_outside w.right hn,
      within_outside v.right hn, sub_zero] using ht
  have hz : Zeros (D ∩ E) (ft q K) := by
    intro t ht
    obtain ⟨hd, he⟩ := Finset.mem_inter.mp ht
    unfold K
    rw [cross_eval, w.minus t hd, v.minus t he,
      mul_zero, mul_zero, sub_zero]
  have hl : K = 0 := prime_cut hK hz hi
  intro t ht
  have he : ft q K t = 0 := by rw [hl, ft_zero_at]
  unfold K at he
  rw [cross_eval, v.minus t ht, mul_zero, sub_zero] at he
  exact (mul_eq_zero.mp he).resolve_left hx

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixPower
