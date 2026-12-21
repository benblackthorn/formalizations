module

public import OAITensorPrice

import OAITensorDualSymmetric
import OAITensorLayoutRestrictions
import OAITensorPriceBasic
import OAITensorPricePower
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Copying a shared label to two sites by a Fourier sum and a weight restriction -/

public section

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

namespace WalshRank.Bridge

/-- The finite Fourier average detects zero for an integer in the given range. -/
private theorem fourierZero {M : ℕ} {ζ : ℂ} (hM : 0 < M)
    (hζ : IsPrimitiveRoot ζ M) {e : ℤ} (he : e.natAbs < M) :
    (M : ℂ)⁻¹ * (∑ k : Fin M, (ζ ^ k.val) ^ e) = if e = 0 then 1 else 0 := by
  have hM₀ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  by_cases he₀ : e = 0
  · simp [he₀, hM₀]
  have hz : ζ ^ e ≠ 1 := by
    intro hz
    exact he₀ (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      ((hζ.zpow_eq_one_iff_dvd e).mp hz) (by simpa using he))
  have hpow : (ζ ^ e) ^ M = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
  have hsum : (∑ k : Fin M, (ζ ^ k.val) ^ e) = 0 := by
    calc
      (∑ k : Fin M, (ζ ^ k.val) ^ e) = ∑ k : Fin M, (ζ ^ e) ^ k.val := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
      _ = 0 := by
        rw [Fin.sum_univ_eq_sum_range]
        have hgeom := geom_sum_mul (ζ ^ e) M
        rw [hpow, sub_self] at hgeom
        exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hz)
  simp [he₀, hsum]

/-- Share the Fourier index, apply the four local factors, and contract it. -/
private theorem tpFourLinear {S X : Type} [Dist S] [Finite X]
    {L : Layout S X} {A : Set S} {w : ℝ} (hw : Width A w)
    (s : Fin 4 → S) (hs : ∀ k, s k ∈ A) (E : Fin 4 → X → ℤ)
    (hE : ∀ k, L.At (s k) (E k)) {M : ℕ} (hM : 0 < M)
    (hbound : ∀ x, (∑ k, E k x).natAbs < M) :
    TP L (fun x => if (∑ k, E k x) = 0 then 1 else 0) (w * bits (Fin M)) := by
  let ζ := Complex.exp (2 * ↑Real.pi * Complex.I / M)
  have hζ : IsPrimitiveRoot ζ M := Complex.isPrimitiveRoot_exp M hM.ne'
  have hζ₀ : ζ ≠ 0 := Complex.exp_ne_zero _
  let P := L.prod (Layout.shared s (Fin M))
  let F (y : X × (Fin 4 → Fin M)) (k : Fin 4) := (ζ ^ (y.2 k).val) ^ E k y.1
  have hlocal (k : Fin 4) : P.At (s k) (fun y => F y k) := by
    intro y y' hy
    change L.rel (s k) y.1 y'.1 ∧ (Layout.shared s (Fin M)).rel (s k) y.2 y'.2 at hy
    have hk : y.2 k = y'.2 k := hy.2 k rfl
    simp only [F, hk, hE k _ _ hy.1]
  have hF : TP P (fun y => ∏ k, F y k) 0 := by
    simpa only [Finset.sum_const_zero] using
      (TP.prod (s := Finset.univ) (fun k _ => (hlocal k).tp))
  have hprod : TP P
      (fun y => shared (Fin 4) (Fin M) ℂ y.2 * ∏ k, F y k) (w * bits (Fin M)) := by
    simpa only [add_zero] using
      (((hw.tp s hs (Fin M)).pull (L.local_snd (Layout.shared s (Fin M)))).mul hF)
  refine (hprod.contract.smul ((M : ℂ)⁻¹)).congr (fun x => ?_)
  change (M : ℂ)⁻¹ * (∑ y : Fin 4 → Fin M, shared (Fin 4) (Fin M) ℂ y * ∏ k, F (x, y) k) =
    if (∑ k, E k x) = 0 then 1 else 0
  rw [Layout.sum_shared_mul]
  refine Eq.trans (congrArg ((M : ℂ)⁻¹ * ·) (Finset.sum_congr rfl (fun r _ => ?_)))
    (fourierZero hM hζ (hbound x))
  simp only [F, Fin.prod_univ_four, Fin.sum_univ_four, zpow_add₀ (pow_ne_zero r.val hζ₀)]

/-- Keep the coefficient of exponent zero using a polynomial curve.
This form of the specialization only needs a distance function. -/
private theorem tpInitial {S X : Type} [Dist S] [Finite X] {L : Layout S X}
    (U : X → ℂ) (E : X → ℤ) (hE : ∀ x, U x ≠ 0 → 0 ≤ E x) {p : ℝ}
    (h : ∀ z : ℂ, z ≠ 0 → TP L (fun x => U x * z ^ E x) p) :
    TP L (fun x => if E x = 0 then U x else 0) p := by
  let f (x : X) := Polynomial.C (U x) * Polynomial.X ^ (E x).toNat
  have heval (x : X) (z : ℂ) : (f x).eval z = U x * z ^ (E x).toNat := by
    simp [f]
  have h0 : TP L (fun x => (f x).eval 0) p := by
    apply TP.of_mem_zcl (A := {V | TP L V p}) (fun _ hV => hV)
    apply OAI.NumberTheory.Transcendence.polynomialCurve_zero_mem_zcl f
    intro z hz
    refine (h z hz).congr (fun x => ?_)
    rw [heval]
    by_cases hx : U x = 0
    · simp [hx]
    · rw [← zpow_natCast, Int.toNat_of_nonneg (hE x hx)]
  refine h0.congr (fun x => ?_)
  rw [heval]
  by_cases hx : U x = 0
  · simp [hx]
  by_cases hEx : E x = 0
  · simp [hEx]
  · have hpos := lt_of_le_of_ne (hE x hx) (Ne.symm hEx)
    simp [hEx, zero_pow (show (E x).toNat ≠ 0 by omega)]

private theorem tpCopyBlock {S X I : Type} [Dist S] [Finite X]
    [Fintype I] [Nonempty I] [DecidableEq I]
    {L : Layout S X} {T : X → ℂ} {p w : ℝ} {a b c d : S}
    {i j v u g h : X → I}
    (hi : L.At a i) (hj : L.At b j)
    (hv : L.At a v) (hu : L.At b u)
    (hg : L.At c g) (hh : L.At d h)
    (he : ∀ x, T x ≠ 0 → i x = j x)
    (hw : Width {a,b,c,d} w) (ht : TP L T p) :
    TP L (fun x => T x * (if v x = u x ∧ g x = i x ∧ h x = i x then 1 else 0))
      (p + w * (3 + bits I)) := by
  let N := Fintype.card I
  have hN : 0 < N := Fintype.card_pos
  let label (y : I) : ℤ := (Fintype.equivFin I y).val
  have hlabel (y : I) : 0 ≤ label y ∧ label y < (N : ℤ) := by
    exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (Fintype.equivFin I y).isLt⟩
  have hInj : Function.Injective label :=
    fun _ _ heq => (Fintype.equivFin I).injective (Fin.ext (Int.ofNat_inj.mp heq))
  let s : Fin 4 → S := ![a,b,c,d]
  have hs (k : Fin 4) : s k ∈ ({a,b,c,d} : Set S) := by
    fin_cases k <;> simp [s]
  let linear (x : X) := -2 * label (i x) - label (v x) + label (u x) +
    label (g x) + label (h x)
  let parts : Fin 4 → X → ℤ := ![fun x => -2 * label (i x) - label (v x),
    fun x => label (u x), fun x => label (g x), fun x => label (h x)]
  have hparts (x : X) : ∑ k, parts k x = linear x := by
    simp [parts, linear, Fin.sum_univ_four]
  have hlocal (k : Fin 4) : L.At (s k) (parts k) := by
    fin_cases k
    · intro x y hxy
      change L.rel a x y at hxy
      change -2 * label (i x) - label (v x) = -2 * label (i y) - label (v y)
      rw [hi x y hxy, hv x y hxy]
    · exact hu.then_apply label
    · exact hg.then_apply label
    · exact hh.then_apply label
  have hbound (x : X) : (∑ k, parts k x).natAbs < 8 * N := by
    rw [hparts]
    have hi' := hlabel (i x)
    have hv' := hlabel (v x)
    have hu' := hlabel (u x)
    have hg' := hlabel (g x)
    have hh' := hlabel (h x)
    dsimp only [linear]
    omega
  have hbits : bits (Fin (8 * N)) = 3 + bits I := by
    have hN₀ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    rw [bits_eq, Fintype.card_fin, Nat.cast_mul, Real.logb_mul (by norm_num) hN₀, bits_eq]
    have hlog : Real.logb 2 8 = 3 := by
      calc
        Real.logb 2 8 = Real.logb 2 ((2 : ℝ) ^ (3 : ℕ)) := by norm_num
        _ = 3 := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
    change Real.logb 2 8 + Real.logb 2 (N : ℝ) = 3 + Real.logb 2 (N : ℝ)
    rw [hlog]
  let mask (x : X) : ℂ := if linear x = 0 then 1 else 0
  have hmask : TP L mask (w * (3 + bits I)) := by
    rw [← hbits]
    exact (tpFourLinear hw s hs parts hlocal (by omega) hbound).congr
      (fun x => by rw [hparts])
  let energyA (x : X) := -2 * label (i x) ^ 2 - 2 * label (i x) * label (v x)
  let energyB (x : X) := 2 * label (j x) * label (u x)
  let energy (x : X) := energyA x + energyB x + label (g x) ^ 2 + label (h x) ^ 2
  have henergy (x : X) (hij : i x = j x) (hlin : linear x = 0) :
      energy x = (label (g x) - label (i x)) ^ 2 + (label (h x) - label (i x)) ^ 2 := by
    dsimp only [energy, energyA, energyB]
    rw [← hij]
    dsimp only [linear] at hlin
    linear_combination (2 * label (i x)) * hlin
  have hkeep (x : X) (hx : T x ≠ 0) :
      (energy x = 0 ∧ linear x = 0) ↔ (v x = u x ∧ g x = i x ∧ h x = i x) := by
    constructor
    · rintro ⟨hen, hlin⟩
      rw [henergy x (he x hx) hlin, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
        sq_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero, sub_eq_zero] at hen
      obtain ⟨hg', hh'⟩ := hen
      refine ⟨hInj ?_, hInj hg', hInj hh'⟩
      dsimp only [linear] at hlin
      linarith
    · rintro ⟨hvu, hgi, hhi⟩
      have hlin : linear x = 0 := by simp only [linear, hvu, hgi, hhi]; ring
      exact ⟨by simp [henergy x (he x hx) hlin, hgi, hhi], hlin⟩
  have hA : L.At a energyA := by
    intro x y hxy
    simp only [energyA, hi x y hxy, hv x y hxy]
  have hB : L.At b energyB := by
    intro x y hxy
    simp only [energyB, hj x y hxy, hu x y hxy]
  have hweight (z : ℂ) (hz : z ≠ 0) : TP L (fun x => z ^ energy x) 0 := by
    have hza := (hA.then_apply (fun t => z ^ t)).tp
    have hzb := (hB.then_apply (fun t => z ^ t)).tp
    have hzg := (hg.then_apply (fun t => z ^ (label t) ^ 2)).tp
    have hzh := (hh.then_apply (fun t => z ^ (label t) ^ 2)).tp
    simpa only [add_zero, energy, zpow_add₀ hz] using (((hza.mul hzb).mul hzg).mul hzh)
  refine (tpInitial (fun x => T x * mask x) energy ?_ (fun z hz => ?_)).congr (fun x => ?_)
  · intro x hx
    have hxT : T x ≠ 0 := fun h0 => hx (by simp [h0])
    have hlin : linear x = 0 := by
      by_contra hn
      exact hx (by simp [mask, hn])
    rw [henergy x (he x hxT) hlin]
    positivity
  · simpa only [add_zero] using (ht.mul hmask).mul (hweight z hz)
  · by_cases hx : T x = 0
    · simp [hx]
    simp only [← hkeep x hx]
    by_cases hen : energy x = 0 <;> by_cases hlin : linear x = 0 <;> simp [mask, hen, hlin]

private theorem atWord {S X I : Type} {L : Layout S X} {s : S} {f : X → I}
    {m : ℕ} (hf : L.At s f) : (L.pow m).At s (fun x k => f (x k)) :=
  fun x y hxy => funext fun k => hf (x k) (y k) (hxy k)

/-- Copy a label already shared on the support to two sites while checking
one more equality at the original sites. -/
theorem tp_copy_two {S X I : Type} [Dist S] [Finite X] [Fintype I] [Nonempty I] [DecidableEq I]
    {L : Layout S X} {T : X → ℂ} {p w : ℝ} {a b c d : S}
    {i j v u g h : X → I}
    (hi : L.At a i) (hj : L.At b j)
    (hv : L.At a v) (hu : L.At b u)
    (hg : L.At c g) (hh : L.At d h)
    (he : ∀ x, T x ≠ 0 → i x = j x)
    (hw : Width {a,b,c,d} w) (ht : TP L T p) :
    TP L (fun x => T x * (if v x = u x ∧ g x = i x ∧ h x = i x then 1 else 0))
      (p + w * bits I) := by
  apply TP.of_forall_lt
  intro q hq
  have hgap : 0 < q - (p + w * bits I) := sub_pos.mpr hq
  obtain ⟨m, hm⟩ := exists_nat_gt (3 * w / (q - (p + w * bits I)))
  have hmp : 0 < m := by
    have hnonneg : 0 ≤ 3 * w / (q - (p + w * bits I)) :=
      div_nonneg (mul_nonneg (by norm_num) hw.nonneg) hgap.le
    exact_mod_cast hnonneg.trans_lt hm
  have hcost : (m : ℝ) * p + w * (3 + bits (Fin m → I)) ≤ m * q := by
    have hsmall := (div_lt_iff₀ hgap).mp hm
    rw [bits_fun, Nat.card_fin]
    linarith only [hsmall]
  have heWord (x : Fin m → X) (hx : tpow T m x ≠ 0) :
      (fun k => i (x k)) = (fun k => j (x k)) := by
    rw [tpow_apply] at hx
    exact funext fun k => he (x k) (Finset.prod_ne_zero_iff.mp hx k (Finset.mem_univ k))
  have hblock := tpCopyBlock (atWord hi) (atWord hj) (atWord hv) (atWord hu)
    (atWord hg) (atWord hh) heWord hw (ht.tpow m)
  refine TP.of_tpow hmp ((hblock.mono hcost).congr (fun x => ?_))
  rw [tpow_apply, tpow_apply, Finset.prod_mul_distrib, Finset.prod_boole]
  have htest :
      ((fun k : Fin m => v (x k)) = (fun k => u (x k)) ∧
        (fun k : Fin m => g (x k)) = (fun k => i (x k)) ∧
        (fun k : Fin m => h (x k)) = (fun k => i (x k))) ↔
      ∀ k ∈ Finset.univ, v (x k) = u (x k) ∧ g (x k) = i (x k) ∧ h (x k) = i (x k) := by
    constructor
    · rintro ⟨hvu, hgi, hhi⟩ k hk
      exact ⟨congrFun hvu k, congrFun hgi k, congrFun hhi k⟩
    · intro hAll
      exact ⟨funext fun k => (hAll k (Finset.mem_univ k)).1,
        funext fun k => (hAll k (Finset.mem_univ k)).2.1,
        funext fun k => (hAll k (Finset.mem_univ k)).2.2⟩
  simp only [htest]
  split_ifs <;> rfl

end WalshRank.Bridge
