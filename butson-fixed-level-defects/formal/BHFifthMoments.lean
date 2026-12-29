module

public import BHFifthStatement

import BHFifthCyclic
import BHFifthLocal
import BHFifthTrace
import BHP12ModelOptimizer

/-! First and second fixed-letter sums by the shift kernel and its local projections. -/

public section

namespace Butson.Fifth.Clocks

open DirectionLaw.Exceptional DirectionLaw.Exceptional.Clock DirectionLaw.Exceptional.Words
open DirectionLaw.Exceptional.Words.Sync DirectionLaw.Exceptional.PowerTrace

open DirectionLaw.Optimizer

private def total (x : Still) := ∑ i : F, score (site x i)

private theorem linear : (∑ x : Still, total x) = 220 * Fintype.card Still := by
  unfold total
  rw [Finset.sum_comm]
  simp only [(site_moments _).1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  ring

private theorem second : (∑ x : Still, total x ^ 2) = 50000 * Fintype.card Still := by
  let c := Fintype.card Still
  have e (i j : F) :
      (∑ x : Still, score (site x i) * score (site x j)) =
        44 * (44 * c) + if j = i then 320 * c else 0 := by
    by_cases h : j = i
    · subst j
      simp only [← sq, (site_moments i).2, ite_true, c]
      ring
    · rw [mixed (Ne.symm h), ite_eq_right h, add_zero]
  have part (i : F) : (∑ x : Still, score (site x i) * total x) = 10000 * c := by
    unfold total
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  calc
    _ = ∑ x : Still, ∑ i : F, score (site x i) * total x := by
      simp only [sq, ← Finset.sum_mul]
      rfl
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [part, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, c]
      ring

private theorem stationary :
    (∑ x : Still, (125 + total x)) = 345 * Fintype.card Still ∧
    (∑ x : Still, (125 + total x) ^ 2) = 120625 * Fintype.card Still := by
  have expand (t : ℕ) : (125 + t)^2 = 15625 + 250*t + t^2 := by ring
  constructor <;>
    simp only [expand, Finset.sum_add_distrib, ← Finset.mul_sum, linear, second,
      Finset.sum_const, Finset.card_univ, smul_eq_mul] <;> ring

private theorem groupAction :
    ∃ e : G ≃ ↥(image Quintic.J), ∀ g,
      hits (e g).val = if g.travel = 0 then 125 + ∑ i, score (g.body i) else 25 := by
  let f (x : ↥(image Quintic.J)) := record (Classical.choose x.property)
  have read (xs : List Letter) : f ⟨word Quintic.J xs,xs,rfl⟩ = record xs := by
    let p : ↥(image Quintic.J) := ⟨word Quintic.J xs,xs,rfl⟩
    let ys : List Letter := Classical.choose p.property
    have eq : word Quintic.J ys = word Quintic.J xs :=
      Classical.choose_spec p.property
    rw [literal, exceptional_word] at eq
    exact (record_iff _ _).mp eq
  have onto : Function.Surjective f := by
    intro g
    obtain ⟨xs,rfl⟩ := record_onto g
    exact ⟨_,read xs⟩
  have card : Nat.card ↥(image Quintic.J) = Nat.card G := by
    change joint Quintic.J = Nat.card G
    rw [exact_size,literal,exceptional_orders.2]
  let e := Equiv.ofBijective f ((Nat.bijective_iff_surjective_and_card f).mpr ⟨onto,card⟩)
  refine ⟨e.symm,?_⟩
  intro g
  obtain ⟨xs,eq⟩ := (e.symm g).property
  have same : record xs = g := by
    have k : (⟨word Quintic.J xs,xs,rfl⟩ : ↥(image Quintic.J)) = e.symm g := Subtype.ext eq
    exact (read xs).symm.trans ((congrArg f k).trans (e.apply_symm_apply g))
  rw [← eq,literal,exceptional_word,hit_count,same]

private abbrev Drift := {g : G // g ∉ shift.ker}

private theorem stationary_card : Fintype.card Still = 1327104 := by
  rw [← Nat.card_eq_fintype_card]
  exact all_sizes.2.2.1

private theorem drift_card : Fintype.card Drift = 5308416 := by
  have e := Fintype.sum_subtype_add_sum_subtype (fun g : G => g ∈ shift.ker) (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at e
  have h : Fintype.card G = 6635520 := by rw [← Nat.card_eq_fintype_card, exact_size]
  change Fintype.card Still + Fintype.card Drift = Fintype.card G at e
  rw [stationary_card, h] at e
  omega

private theorem group_sum (r m : ℕ)
    (h : (∑ x : Still, (125 + total x) ^ r) = m * Fintype.card Still) :
    mass (image Quintic.J) r = ((m * 1327104 + 5308416 * 25 ^ r : ℕ) : ℝ) := by
  obtain ⟨action,fixed⟩ := groupAction
  let a (g : G) := hits (action g).val ^ r
  have hs (x : Still) : a x.val = (125 + total x) ^ r := by
    unfold a
    rw [fixed, ite_eq_left ((in_kernel _).mp x.property)]
    rfl
  have hd (x : Drift) : a x.val = 25 ^ r := by
    unfold a
    rw [fixed, ite_eq_right (mt (in_kernel _).mpr x.property)]
  have sum : (∑ g : G, a g) = m * 1327104 + 5308416 * 25 ^ r := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun g : G => g ∈ shift.ker)]
    simp only [hs, hd, h, stationary_card, Finset.sum_const, Finset.card_univ, drift_card,
      smul_eq_mul]
  rw [through action, ← sum]
  simp only [a, Nat.cast_sum, Nat.cast_pow]

/-- The joint mean is 89 at the first power and 24625 at the second. -/
theorem joint_moments : Quintic.S Quintic.J 1 = 89 ∧ Quintic.S Quintic.J 2 = 24625 := by
  have a := group_sum 1 345 (by simpa only [pow_one] using stationary.1)
  have b := group_sum 2 120625 stationary.2
  have order : joint Quintic.J = 6635520 := by rw [literal, exceptional_orders.2]
  rw [(traces _ _).2, (traces _ _).2, order, a, b]
  norm_num

end Butson.Fifth.Clocks

namespace Butson.Fifth

/-- Both moments and the exact common phase correction, including the empty tensor. -/
theorem power_moments : PowerMoments := by
  refine ⟨?_, ?_, Clocks.joint_moments.1, ?_, Clocks.joint_moments.2⟩
  · intro r
    have h := (traces Quintic.J r).2
    have order : DirectionLaw.Optimizer.joint Quintic.J = 6635520 := by
      rw [literal, DirectionLaw.Optimizer.exceptional_orders.2]
    rw [order] at h
    norm_num only [Nat.cast_ofNat] at h
    refine ⟨real_moment _, h, fun o => ?_⟩
    rw [(marked _ _ o).1, (marked _ _ o).2, real_moment, h]
    exact ⟨by ring, rfl⟩
  · rw [real_moment]
    norm_num
  · rw [real_moment]
    norm_num

end Butson.Fifth
