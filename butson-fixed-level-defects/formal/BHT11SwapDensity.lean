module

public import BHT11SwapDensityStatement
import BHT11FiniteDensity
import BHT11SwapGap
import BHT11SwapPermutation
import BHT11DirectSpikeMiss
import BHP2BeamIndex
import BHMainPlantBox
import Mathlib.RingTheory.RootsOfUnity.Complex

public section

noncomputable section
namespace BHT11SwapDensity
open BHT1TensorStatement
open Filter
open scoped Topology

variable {q : ℕ} [NeZero q] {ζ : ℂ}

omit [NeZero q] in
private theorem avoids_zero (u : (ZMod q)ˣ) (hn : (u : ZMod q) ≠ -1) :
    1 + (↑(u⁻¹) : ZMod q) ≠ 0 := by
  intro h
  have eq : (u : ZMod q) * (1 + (↑(u⁻¹) : ZMod q)) = u * (0 : ZMod q) :=
    congrArg ((u : ZMod q) * ·) h
  rw [mul_add, mul_one, Units.mul_inv, mul_zero] at eq
  exact hn (eq_neg_of_add_eq_zero_left eq)

omit [NeZero q] in
private theorem leave_zero [Nontrivial (ZMod q)]
    (u : (ZMod q)ˣ) (hn : (u : ZMod q) ≠ -1) :
    step u (0,1,0,1) = (-(↑(u⁻¹) : ZMod q), 1, 1 + (↑(u⁻¹) : ZMod q), (u : ZMod q) + 1) := by
  have nv : (↑(u⁻¹) : ZMod q) ≠ 0 := (u⁻¹).ne_zero
  have n1 : 1 + (↑(u⁻¹) : ZMod q) ≠ 1 := by simp
  simp only [step, fibre, mul_one, zero_sub, ite_true, Equiv.swap_apply_left, Equiv.symm_swap,
    Equiv.swap_apply_of_ne_of_ne (avoids_zero u hn) n1, ite_eq_right (neg_ne_zero.mpr nv),
    Equiv.Perm.one_apply, sub_zero, mul_add, Units.mul_inv]

omit [NeZero q] in
private theorem away (u : (ZMod q)ˣ) (s y x : ZMod q) (hs : s ≠ 0)
    (hr : s - (↑(u⁻¹) : ZMod q) ≠ 0) : (step u (s,1,y,x)).2.2.2 = x := by
  simp only [step, mul_one, fibre, ite_eq_right hs, ite_eq_right hr, Equiv.Perm.one_apply,
    show (1 : Equiv.Perm (ZMod q)).symm = 1 from rfl, add_sub_cancel_left,
    ← mul_assoc, Units.mul_inv, one_mul]

/-- From the zero fibre the two orders of application leave frequencies u+1 and 2. -/
private theorem noncommuting (hq : ¬ BHT11Levels.exceptional q) :
    ∃ u : (ZMod q)ˣ, step 1 (step u (0,1,0,1)) ≠ step u (step 1 (0,1,0,1)) := by
  have large := BHT11Direct.SpikeCheck.large hq
  let : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
  obtain ⟨⟨u, hu⟩⟩ := BHT11Direct.SpikeCheck.miss hq
  have hn : (u : ZMod q) ≠ -1 := fun h => hu (Or.inr h)
  have first : ((1 : (ZMod q)ˣ) : ZMod q) ≠ -1 := by
    have two : (2 : ZMod q).val = 2 := by
      simpa using (ZMod.val_natCast_of_lt (n := q) (a := 2) (by omega))
    intro h
    have bad : (2 : ZMod q) = 0 := by
      rw [← one_add_one_eq_two]
      exact (congrArg (fun x : ZMod q => x + 1) h).trans (neg_add_cancel _)
    rw [bad, ZMod.val_zero] at two
    omega
  have off := avoids_zero u hn
  have left : -(↑(u⁻¹) : ZMod q) - (↑((1 : (ZMod q)ˣ)⁻¹) : ZMod q) ≠ 0 := by
    rw [inv_one, Units.val_one, sub_eq_add_neg, ← neg_add, neg_ne_zero, add_comm]
    exact off
  have right : -(↑((1 : (ZMod q)ˣ)⁻¹) : ZMod q) - (↑(u⁻¹) : ZMod q) ≠ 0 := by
    rw [inv_one, Units.val_one, sub_eq_add_neg, ← neg_add, neg_ne_zero]
    exact off
  refine ⟨u, fun h => hu (Or.inl ?_)⟩
  have freq := congrArg (fun p : (ZMod q × ZMod q × ZMod q × ZMod q) => p.2.2.2) h
  rw [leave_zero u hn, leave_zero 1 first, away 1 _ _ _ (neg_ne_zero.mpr (u⁻¹).ne_zero) left,
    away u _ _ _ (neg_ne_zero.mpr ((1 : (ZMod q)ˣ)⁻¹).ne_zero) right, Units.val_one] at freq
  exact add_right_cancel freq

private theorem strict (hq : ¬ BHT11Levels.exceptional q)
    (G : Subgroup (Ambient (ZMod q × ZMod q))) [Finite G] (hm : permutationModel ζ G) :
    cyclic q (seed q ζ) G < ⊤ := by
  obtain ⟨u, bad⟩ := noncommuting hq
  obtain ⟨e, _, _, acts⟩ := hm
  obtain ⟨a, ha, pa⟩ := acts 1
  obtain ⟨b, _, pb⟩ := acts u
  have first : firstSet q (seed q ζ) G = {a} := by
    ext g
    change g.val.val = direction (seed q ζ) (1 : (ZMod q)ˣ) ↔ g = a
    rw [← ha]
    exact ⟨fun h => Subtype.ext (Subtype.ext h), fun h => h ▸ rfl⟩
  rw [cyclic, first, BHP2Finite.Frame.single_closed]
  apply lt_top_iff_ne_top.mpr
  intro top
  have mem : b ∈ Subgroup.zpowers a := top.symm ▸ Subgroup.mem_top _
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp mem
  have comm : Commute (e b) (e a) := by
    rw [← hn, map_zpow]
    exact (Commute.refl _).zpow_left n
  have explicit {v : (ZMod q)ˣ} {g : G} (h : ∀ p, e g (step v p) = p)
      (p : ZMod q × ZMod q × ZMod q × ZMod q) :
      step v p = (e g)⁻¹ p := by
    apply (e g).injective
    exact (h p).trans ((e g).apply_symm_apply p).symm
  apply bad
  rw [explicit pa, explicit pb, explicit pb, explicit pa]
  exact DFunLike.congr_fun comm.inv_left.inv_right.eq.symm (0,1,0,1)

private theorem positive {G : Type} [Group G] [Finite G] (C : Subgroup G) (h : C < ⊤) :
    0 < 1 / (Nat.card C : ℝ) - 1 / (Nat.card G : ℝ) := by
  let : Fintype G := Fintype.ofFinite G
  let : Fintype C := Fintype.ofFinite C
  have card : Fintype.card C < Fintype.card G := by
    apply Fintype.card_lt_of_injective_not_surjective C.subtype C.subtype_injective
    intro onto
    apply h.not_ge
    intro g _
    obtain ⟨x, rfl⟩ := onto g
    exact x.property
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have pos : 0 < (Fintype.card C : ℝ) := by exact_mod_cast Fintype.card_pos (α := C)
  exact sub_pos.mpr (one_div_lt_one_div_of_lt pos (by exact_mod_cast card))



end BHT11SwapDensity
end

open BHT11SwapDensity BHT1TensorStatement

/-- Initial and limiting gaps for the swap-at-zero seed at every
    nonexceptional exact level. -/
theorem bht11SwapDensity_verified (q : ℕ) [NeZero q] (hq : ¬ BHT11Levels.exceptional q)
    (ζ : ℂ) (hz : IsPrimitiveRoot ζ q) :
    BHT11Amplify.hadamard (seed q ζ) ∧ IsLeast (BHT11Levels.attainable (seed q ζ)) q ∧
      q.totient * (q.totient - 3) ≤ BHT11Amplify.gap (seed q ζ) ∧ limitAt q ζ := by
  obtain ⟨roots, had, least⟩ := seed_exact hz
  refine ⟨had, least, initial hq hz, ?_⟩
  unfold limitAt
  intro H G C L
  have profile : permutationModel ζ G := model hz
  have fg : Finite ↥G := by
    obtain ⟨e, injective, _⟩ := profile
    exact Finite.of_injective e injective
  have proper : C < ⊤ := strict hq G profile
  refine ⟨profile, fg, inferInstance, proper, positive C proper, ?_⟩
  obtain ⟨real_lim, rat_lim⟩ := finite_densities H hz roots (BHMain.Box.balanced had) fg
  have card : Fintype.card ((ZMod q × ZMod q) × (ZMod q × ZMod q)) = (q^2)^2 := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, sq, sq]
  refine (real_lim.sub rat_lim).congr' (Filter.Eventually.of_forall fun r => ?_)
  rw [← sub_div, card, Nat.cast_pow, Nat.cast_pow, pow_right_comm]
  rfl

namespace BHT11SwapDensity
open Filter
open scoped Topology

/-- The level-eight instance uses a composite alphabet and the ordinary tensor powers. -/
theorem eight :
    let ζ := Complex.exp (2 * Real.pi * Complex.I / 8)
    let H := seed 8 ζ
    let G := joint 8 H
    let C := cyclic 8 H G
    let L := 1 / (Nat.card C : ℝ) - 1 / (Nat.card G : ℝ)
    BHT11Amplify.hadamard H ∧ IsLeast (BHT11Levels.attainable H) 8 ∧
      Nat.totient 8 * (Nat.totient 8 - 3) ≤ BHT11Amplify.gap H ∧
      C < ⊤ ∧ 0 < L ∧ Tendsto (density 8 ζ) atTop (𝓝 L) := by
  have hz := Complex.isPrimitiveRoot_exp 8 (by decide)
  have v := bht11SwapDensity_verified 8 (by unfold BHT11Levels.exceptional; decide) _ hz
  exact ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.2.2.2⟩

end BHT11SwapDensity
