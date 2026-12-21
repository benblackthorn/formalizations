module

/- Extracted from Inner Product against Low Probabilistic Rank, commit 18bf05d.
   See PROVENANCE.md for the changes to the shared proofs. -/

public import OAITensorPrice
public import WGeoBase

import OAITensorPriceBasic
import OAITensorPriceSums
import WGeoAveraging

/-! # Tensor powers and sampling of Walsh phases -/

public section
noncomputable section
open Classical OAI.NumberTheory.Transcendence.Tensor

namespace WalshRank.Bridge

variable {A : Type} [AddCommGroup A] [Fintype A]

/-- The product Walsh character on a finite power of the index group. -/
@[expose] def Walsh.repeat (b : Walsh A) (m : ℕ) : Walsh (Fin m → A) where
  chi x y := ∏ i, b.chi (x i) (y i)
  add_self x := funext fun i => b.add_self (x i)
  symm x y := Finset.prod_congr rfl fun i _ => b.symm (x i) (y i)
  add x y z := by simp only [Pi.add_apply, b.add, Finset.prod_mul_distrib]
  unit x y := by simp only [norm_prod, b.unit, Finset.prod_const_one]
  star_eq x y := by simp only [star_prod, b.star_eq]
  sq x y := by simp only [← Finset.prod_mul_distrib, b.sq, Finset.prod_const_one]
  delta x := by
    rw [← Fintype.prod_sum]
    simp only [b.delta, Fintype.prod_ite_zero, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fun, Nat.cast_pow]
    simp only [show (∀ i, x i = 0) ↔ x = 0 from funext_iff.symm]

omit [AddCommGroup A] in
private theorem sum_prod_matrix {R : Type} [CommSemiring R] {m : ℕ}
    (f : Fin m → A → A → R) :
    (∑ x : Fin m → A, ∑ y : Fin m → A, ∏ i, f i (x i) (y i)) =
      ∏ i, ∑ x, ∑ y, f i x y := by
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun x _ => (Fintype.prod_sum (fun i y => f i (x i) y)).symm

private def tensorMat (X : PhaseMat A) (m : ℕ) : PhaseMat (Fin m → A) :=
  fun x y => ∏ i, X (x i) (y i)

private theorem coeff_tensorMat (b : Walsh A) (X : PhaseMat A) {m : ℕ}
    (x y : Fin m → A) :
    coeff (b.repeat m) (tensorMat X m) x y = ∏ i, coeff b X (x i) (y i) := by
  simp only [coeff, Walsh.repeat, tensorMat, ← Finset.prod_mul_distrib]
  rw [sum_prod_matrix (fun i u v => X u v * b.chi u v * b.chi (x i) u * b.chi (y i) v),
    Finset.prod_div_distrib]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Finset.prod_const,
    Finset.card_univ, ← pow_mul]
  rw [mul_comm m 2]

private theorem coeff_smul (b : Walsh A) (c : ℂ) (X : PhaseMat A) :
    coeff b (c • X) = c • coeff b X := by
  funext x y
  simp only [coeff, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_div_assoc]

private theorem coeff_sum {I : Type} [Fintype I] (b : Walsh A) (X : I → PhaseMat A) :
    coeff b (∑ i, X i) = ∑ i, coeff b (X i) := by
  funext x y
  simp only [coeff, Finset.sum_apply, Finset.sum_mul, Finset.sum_div]
  let f (u v : A) (i : I) :=
    (X i u v * b.chi u v * b.chi x u * b.chi y v) / (Fintype.card A : ℂ)^2
  change (∑ u, ∑ v, ∑ i, f u v i) = ∑ i, ∑ u, ∑ v, f u v i
  calc
    _ = ∑ u, ∑ i, ∑ v, f u v i :=
      Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

omit [AddCommGroup A] in
private theorem mass2_tensorMat (X : PhaseMat A) (m : ℕ) :
    mass2 (tensorMat X m) = mass2 X ^ m := by
  simp only [mass2, tensorMat, norm_prod, ← Finset.prod_pow]
  rw [sum_prod_matrix (fun _ u v => ‖X u v‖ ^ 2)]
  simp

omit [AddCommGroup A] [Fintype A] in
private theorem charged_apply (X : PhaseMat A) (z : Stage A) :
    charged X z =
      if z.1.1.1 = z.1.1.2 ∧ z.1.2.1 = z.1.2.2 ∧ z.2.1 = z.2.2
      then X z.1.1.1 z.1.2.1 else 0 := by
  simp only [charged, tmul_apply, phase, wire]
  split_ifs <;> simp_all

omit [AddCommGroup A] [Fintype A] in
private theorem charged_smul (c : ℂ) (X : PhaseMat A) :
    charged (c • X) = c • charged X := by
  funext z
  simp only [charged_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

omit [AddCommGroup A] [Fintype A] in
private theorem charged_sum {I : Type} [Fintype I] (X : I → PhaseMat A) (z : Stage A) :
    charged (∑ i, X i) z = ∑ i, charged (X i) z := by
  simp only [charged_apply, Finset.sum_apply]
  split_ifs <;> simp

omit [AddCommGroup A] in
private theorem tp_tensorMat (X : PhaseMat A) (s P : ℝ) (m : ℕ)
    (hX : TP (rectangle s A) (charged X) P) :
    TP (rectangle s (Fin m → A)) (charged (tensorMat X m)) (P * m) := by
  let splitStage (z : Stage (Fin m → A)) (i : Fin m) : Stage A :=
    (((z.1.1.1 i, z.1.1.2 i), (z.1.2.1 i, z.1.2.2 i)),
      ((z.2.1.1 i, z.2.1.2 i), (z.2.2.1 i, z.2.2.2 i)))
  have hlocal : (rectangle s (Fin m → A)).Local ((rectangle s A).pow m) splitStage := by
    intro p z w h i
    exact ⟨⟨⟨fun e => congrFun (h.1.1.1 e) i, fun e => congrFun (h.1.1.2 e) i⟩,
      ⟨fun e => congrFun (h.1.2.1 e) i, fun e => congrFun (h.1.2.2 e) i⟩⟩,
      ⟨fun e => Prod.ext (congrFun (congrArg Prod.fst (h.2.1 e)) i)
        (congrFun (congrArg Prod.snd (h.2.1 e)) i),
       fun e => Prod.ext (congrFun (congrArg Prod.fst (h.2.2 e)) i)
        (congrFun (congrArg Prod.snd (h.2.2 e)) i)⟩⟩
  rw [mul_comm]
  refine ((hX.tpow m).pull hlocal).congr fun z => ?_
  simp only [tpow_apply, charged_apply, splitStage, Fintype.prod_ite_zero, tensorMat]
  simp only [show (∀ i, z.1.1.1 i = z.1.1.2 i ∧ z.1.2.1 i = z.1.2.2 i ∧
      (z.2.1.1 i, z.2.1.2 i) = (z.2.2.1 i, z.2.2.2 i)) ↔
      z.1.1.1 = z.1.1.2 ∧ z.1.2.1 = z.1.2.2 ∧ z.2.1 = z.2.2 by
    simp only [Prod.ext_iff, funext_iff, forall_and]]
  split_ifs <;> rfl

-- Translate the matrix after removing its Walsh phase, then restore the phase.
private def shiftMat (b : Walsh A) (M : PhaseMat A) (a d : A) : PhaseMat A :=
  fun x y => M (x + a) (y + d) * b.chi x d * b.chi a y * b.chi a d

private theorem coeff_shiftMat (b : Walsh A) (M : PhaseMat A) (a d u v : A) :
    coeff b (shiftMat b M a d) u v = coeff b M u v * b.chi u a * b.chi v d := by
  have hphase (x y : A) :
      shiftMat b M a d x y * b.chi x y = M (x + a) (y + d) * b.chi (x + a) (y + d) := by
    simp only [shiftMat, b.add, b.chi_add_right]
    ring
  have hcancel (w x t : A) : b.chi w (x + t) * b.chi w t = b.chi w x := by
    rw [b.chi_add_right, mul_assoc, b.sq, mul_one]
  let f (x y : A) := M x y * b.chi x y * b.chi u x * b.chi v y * b.chi u a * b.chi v d
  have hsum : (∑ x, ∑ y, f (x + a) (y + d)) = ∑ x, ∑ y, f x y := by
    simp_rw [show ∀ x, (∑ y, f x (y + d)) = ∑ y, f x y from
      fun x => Equiv.sum_comp (Equiv.addRight d) (f x)]
    exact Equiv.sum_comp (Equiv.addRight a) (fun x => ∑ y, f x y)
  unfold coeff
  simp only [div_mul_eq_mul_div, Finset.sum_mul]
  congr 1
  refine (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_).trans hsum
  calc
    _ = (M (x + a) (y + d) * b.chi (x + a) (y + d)) *
        (b.chi u (x + a) * b.chi u a) * (b.chi v (y + d) * b.chi v d) := by
      rw [hphase, hcancel, hcancel]
    _ = f (x + a) (y + d) := by dsimp [f]; ring

private theorem tp_shiftMat (b : Walsh A) (M : PhaseMat A) (a d : A) (s p : ℝ)
    (hM : TP (rectangle s A) (charged M) p) :
    TP (rectangle s A) (charged (shiftMat b M a d)) p := by
  let L := rectangle s A
  let reindex (z : Stage A) : Stage A :=
    (((z.1.1.1 + a, z.1.1.2 + a), (z.1.2.1 + d, z.1.2.2 + d)), z.2)
  have hlocal : L.Local L reindex := by
    intro t z w h
    exact ⟨⟨⟨fun e => congrArg (· + a) (h.1.1.1 e), fun e => congrArg (· + a) (h.1.1.2 e)⟩,
      ⟨fun e => congrArg (· + d) (h.1.2.1 e), fun e => congrArg (· + d) (h.1.2.2 e)⟩⟩, h.2⟩
  have hx : L.At (top s) (fun z => b.chi z.1.1.1 d) :=
    fun _ _ h => congrArg (fun x => b.chi x d) (h.1.1.1 rfl)
  have hy : L.At (top (-s)) (fun z => b.chi a z.1.2.1) :=
    fun _ _ h => congrArg (b.chi a) (h.1.2.1 rfl)
  have hp := (((hM.pull hlocal).mul hx.tp).mul hy.tp).smul (b.chi a d)
  simp only [add_zero] at hp
  refine hp.congr fun z => ?_
  simp only [Pi.smul_apply, smul_eq_mul, charged_apply, reindex, add_left_inj, shiftMat]
  split_ifs <;> ring

/-- The unit mass at the origin of the coefficient array. -/
@[expose] def originMat {I : Type} [Zero I] : PhaseMat I :=
  fun x y => if x = 0 ∧ y = 0 then 1 else 0

theorem originMat_power (I : Type) [Zero I] (m : ℕ) :
    (originMat : PhaseMat (Fin m → I)) =
      (fun x y => if x = 0 ∧ y = 0 then 1 else 0) := by
  funext x y
  unfold originMat
  split_ifs <;> rfl

private theorem mean_coeff_shiftMat (b : Walsh A) (M : PhaseMat A)
    (hM : coeff b M 0 0 = 1) (x y : A) :
    (∑ z : Pair A, coeff b (shiftMat b M z.1 z.2) x y) / (Fintype.card (Pair A) : ℂ) =
      originMat x y := by
  simp only [coeff_shiftMat, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul,
    b.delta, Fintype.card_prod, Nat.cast_mul, originMat]
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy, hM, Fintype.card_ne_zero]

private theorem mass2_coeff_shiftMat (b : Walsh A) (M : PhaseMat A) (a d : A) :
    mass2 (coeff b (shiftMat b M a d)) = mass2 (coeff b M) := by
  simp only [mass2, coeff_shiftMat, norm_mul, b.unit, mul_one]

/-- A mean of `q` shifts of the normalized tensor power approximates the unit
mass at the origin in squared coefficient norm. -/
theorem tp_sample (b : Walsh A)
    (X : PhaseMat A) (s P : ℝ) (m q : ℕ) (hq : 0 < q)
    (hw : Width (rectangle s (Fin m → A)).supp (1+s))
    (hX : TP (rectangle s A) (charged X) P)
    (ha : coeff b X 0 0 ≠ 0) :
    ∃ Y : PhaseMat (Fin m → A),
      TP (rectangle s _) (charged Y) (P*m + (1+s)*bits (Fin q)) ∧
      mass2 (coeff (b.repeat m) Y - (fun x y => if x = 0 ∧ y = 0 then 1 else 0)) ≤
        (mass2 (coeff b X) / ‖coeff b X 0 0‖^2)^m / q := by
  -- Normalize each factor to divide the tensor power by (coeff b X 0 0)^m.
  let N : PhaseMat A := (coeff b X 0 0)⁻¹ • X
  let M := tensorMat N m
  let c := b.repeat m
  have hcoeff : coeff c M = tensorMat (coeff b N) m :=
    funext fun x => funext fun y => coeff_tensorMat b N x y
  have hN : coeff b N 0 0 = 1 := by
    simp only [N, coeff_smul, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ ha]
  have hM0 : coeff c M 0 0 = 1 := by
    simp only [hcoeff, tensorMat, Pi.zero_apply, hN, Finset.prod_const_one]
  have hmass : mass2 (coeff c M) = (mass2 (coeff b X) / ‖coeff b X 0 0‖ ^ 2) ^ m := by
    rw [hcoeff, mass2_tensorMat]
    dsimp only [N]
    rw [coeff_smul, mass2_smul, norm_inv, inv_pow, div_eq_inv_mul]
  have hM : TP (rectangle s (Fin m → A)) (charged M) (P * m) := by
    apply tp_tensorMat
    dsimp only [N]
    rw [charged_smul]
    exact hX.smul _
  let S (z : Pair (Fin m → A)) := shiftMat c M z.1 z.2
  obtain ⟨r, hr⟩ := sample_phaseMat (fun z => coeff c (S z)) originMat (mass2 (coeff c M))
    (mean_coeff_shiftMat c M hM0) (fun z => (mass2_coeff_shiftMat c M z.1 z.2).le) q hq
  refine ⟨(q : ℂ)⁻¹ • ∑ i, S (r i), ?_, ?_⟩
  · rw [charged_smul]
    have hsum := TP.sum hw (fun i : Fin q => tp_shiftMat c M (r i).1 (r i).2 s (P * m) hM)
    exact (hsum.congr fun z => (charged_sum (fun i => S (r i)) z).symm).smul _
  · rw [coeff_smul, coeff_sum, ← hmass, ← originMat_power A m]
    exact hr

end WalshRank.Bridge
