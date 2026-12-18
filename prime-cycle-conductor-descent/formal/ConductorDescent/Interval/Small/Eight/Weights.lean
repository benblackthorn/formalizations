module

public import ConductorDescent.Interval.Small.Eight.Letters

/-!
# Reading a sum over fibres as a sum over lags
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}
variable {ξ : ℂ} {n : ℕ}
open Strict Time
open NineSites (entry probeWeight tested)


theorem sum_lags {R : Type*} [AddCommMonoid R] (s : Fin 8 ≃ G) (F : G → G → R) :
    ∑ i, ∑ j, F (s i) (s j) = ∑ t, ∑ x, F x (x*t) := by
  rw [s.sum_comp (fun x => ∑ j, F x (s j))]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun x _ =>
    (s.sum_comp (F x)).trans (Equiv.sum_comp (Equiv.mulLeft x) (F x)).symm

theorem canceled (h : IsPrimitiveRoot ξ 105) (ho : Odd k) (least : 3 = k.minFac)
    (size : Fintype.card G = 8) (pair : (A,B) ∈ legendrePairs k G)
    (sa : rowSum A = -1 ∨ rowSum A = 1) (sb : rowSum B = -1 ∨ rowSum B = 1) (nt : t ≠ 1) :
    NineSites.score ξ probeWeight A t + NineSites.score ξ probeWeight B t = 0 := by
  have hit := evaluate (tested.weight h) (lag ho least size pair sa sb nt)
  rw [rowBag, Multiset.map_map] at hit
  change ∑ i, value ξ probeWeight (correctedList A B t i) = 0 at hit
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option] at hit
  have one : value ξ probeWeight 1 = probeWeight 0 := by simpa using value_power h probeWeight 0
  unfold NineSites.score
  rw [← one]
  exact hit

theorem pool_sum (h : IsPrimitiveRoot ξ 105) (hk : k ≠ 0) (size : Fintype.card G = 8)
    (legal : IsRow k A) (s : Letters ξ A) (P : G → Prop)
    [DecidablePred P] (mask : ℕ → ℕ → Bool)
    (sites : ∀ i j, mask i.val j.val = true ↔ P ((s.site i)⁻¹ * s.site j)) :
    pool (word s.n) mask =
      ∑ t, if P t then NineSites.score ξ probeWeight A t - probeWeight 0
        else 8 * probeWeight 0 := by
  let F (x y : G) := if P (x⁻¹ * y) then value ξ probeWeight (A x * star (A y))
    else probeWeight 0
  calc
    _ = ∑ i, ∑ j, F (s.site i) (s.site j) := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      simp only [F, sites, s.lookup h hk legal]
    _ = _ := by
      rw [sum_lags]
      apply sum_congr rfl
      intro t _
      by_cases ht : P t <;> simp [F,ht,NineSites.score,size]

theorem total (h : IsPrimitiveRoot ξ 105) (ho : Odd k) (least : 3 = k.minFac)
    (size : Fintype.card G = 8) (pair : (A,B) ∈ legendrePairs k G)
    (sa : rowSum A = -1 ∨ rowSum A = 1) (sb : rowSum B = -1 ∨ rowSum B = 1)
    (s : Letters ξ A) (u : Letters ξ B) (P : G → Prop)
    [DecidablePred P] (away : ¬P 1)
    (f g : ℕ → ℕ → Bool)
    (l : ∀ i j, f i.val j.val = true ↔ P ((s.site i)⁻¹ * s.site j))
    (r : ∀ i j, g i.val j.val = true ↔ P ((u.site i)⁻¹ * u.site j)) :
    pool (word s.n) f + pool (word u.n) g =
      (128 - 18 * ((univ.filter P).card : ℤ)) * probeWeight 0 := by
  rw [pool_sum h ho.pos.ne' size pair.1 s P f l,
    pool_sum h ho.pos.ne' size pair.2.1 u P g r, ← sum_add_distrib]
  calc
    _ = ∑ t : G, (16 * probeWeight 0 - if P t then 18 * probeWeight 0 else 0) := by
      apply sum_congr rfl
      intro t _
      by_cases ht : P t
      · have nt : t ≠ 1 := by rintro rfl; contradiction
        have hit := canceled h ho least size pair sa sb nt
        simp only [ht, ↓reduceIte]
        omega
      · simp only [ht, ↓reduceIte]
        ring
    _ = _ := by
      rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, card_univ, size]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      ring

end ConductorDescent.Interval.Small.EightSites
