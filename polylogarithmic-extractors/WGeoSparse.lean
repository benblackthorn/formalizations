module

/- Extracted from Inner Product against Low Probabilistic Rank, commit 18bf05d.
   See PROVENANCE.md for the changes to the shared proofs. -/

public import OAITensorPrice
public import WGeoBase

import OAITensorLayoutBasic
import OAITensorPriceBasic
import OAITensorPriceWidth
import WGeoCopy
import WGeoRank

/-! # Supplying the rectangle by listing the support -/

public section

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

namespace WalshRank.Bridge

private theorem distVertical (x v v' : ℝ) :
    dist (xy x v) (xy x v') = |v - v'| := by
  simp [dist_xy, Real.sqrt_sq_eq_abs]

private theorem sparseWidth (s y : ℝ) (hy : y ≤ 1) :
    Width {xy 0 (1-y/2), xy 0 (y/2), bot s, top s}
      ((2 - y + Real.sqrt (s^2+y^2))/2) := by
  have hab : dist (xy 0 (1-y/2)) (xy 0 (y/2)) = 1-y := by
    rw [distVertical, abs_of_nonneg (by linarith)]
    ring
  have hdiag : Real.sqrt (s^2/4 + y^2/4) = Real.sqrt (s^2+y^2)/2 := by
    rw [← add_div, Real.sqrt_div (by positivity)]
    rw [show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hbc : dist (xy 0 (y/2)) (bot s) = Real.sqrt (s^2+y^2)/2 := by
    rw [bot, dist_xy, ← hdiag]
    congr 1
    ring
  have hda : dist (top s) (xy 0 (1-y/2)) = Real.sqrt (s^2+y^2)/2 := by
    rw [top, dist_xy, ← hdiag]
    congr 1
    ring
  convert width_quad (xy 0 (1-y/2)) (xy 0 (y/2)) (bot s) (top s) using 1
  rw [hab, hbc, dist_comm (bot s) (top s), dist_top_bot, hda]
  ring

theorem tpWireOfAt {P X I : Type} [Dist P] [Finite I]
    {L : Layout P X} {a b : P} {f g : X → I} (hf : L.At a f) (hg : L.At b g) :
    TP L (fun x => wire I ℂ (f x, g x)) (dist a b * bits I) :=
  (tp_wire a b I).pull (fun _ _ _ h => ⟨fun e => hf _ _ (e ▸ h), fun e => hg _ _ (e ▸ h)⟩)

private theorem sumSupport {A : Type} [Fintype A] (M : PhaseMat A) (r : Pair A) :
    (∑ k : {q : Pair A // M q.1 q.2 ≠ 0}, if k.val = r then M k.val.1 k.val.2 else 0) =
      M r.1 r.2 := by
  by_cases hr : M r.1 r.2 = 0
  · rw [hr]
    exact Finset.sum_eq_zero fun k _ => by
      split_ifs with hk
      · rwa [hk]
      · rfl
  · let k₀ : {q : Pair A // M q.1 q.2 ≠ 0} := ⟨r, hr⟩
    rw [Finset.sum_eq_single k₀]
    · simp [k₀]
    · intro k _ hk
      simp [show k.val ≠ r from fun e => hk (Subtype.ext e)]
    · simp

/-- Supply the charged rectangle by sending the matrix support label down its centre. -/
theorem tp_sparse {A : Type} [Fintype A]
    (M : PhaseMat A) (s y ρ : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hr : (Nat.card {z : A × A // M z.1 z.2 ≠ 0} : ℝ) ≤ (2:ℝ)^ρ) :
    TP (rectangle s A) (charged M)
      ((2 + y + Real.sqrt (s^2+y^2)) * bits A + (1-y)*ρ) := by
  let S := {z : Pair A // M z.1 z.2 ≠ 0}
  rcases isEmpty_or_nonempty S with hS | hS
  · refine (TP.zero _ _).congr (fun z => ?_)
    have hz : M z.1.1.1 z.1.2.1 = 0 := by
      by_contra hn
      exact hS.false ⟨(z.1.1.1, z.1.2.1), hn⟩
    simp [charged, phase, hz]
  have : Nonempty A := hS.map fun z => z.val.1
  let a := xy 0 (1-y/2)
  let b := xy 0 (y/2)
  let R := rectangle s A
  let K := (Layout.wire a b S).prod ((Layout.atom a (Pair A)).prod (Layout.atom b (Pair A)))
  let L := R.prod K
  let X := Stage A × ((S × S) × (Pair A × Pair A))
  have hsa : L.At a (fun x : X => x.2.1.1) := fun _ _ h => h.2.1.1 rfl
  have hsb : L.At b (fun x : X => x.2.1.2) := fun _ _ h => h.2.1.2 rfl
  have hva : L.At a (fun x : X => x.2.2.1) := fun _ _ h => h.2.2.1 rfl
  have hub : L.At b (fun x : X => x.2.2.2) := fun _ _ h => h.2.2.2 rfl
  have hTop : L.At cent (fun x : X => x.1.2.1) := fun _ _ h => h.1.2.1 rfl
  have hBot : L.At 0 (fun x : X => x.1.2.2) := fun _ _ h => h.1.2.2 rfl
  have hci : L.At (bot s) (fun x : X => x.1.1.1.2) := fun _ _ h => h.1.1.1.2 rfl
  have hdi : L.At (top s) (fun x : X => x.1.1.1.1) := fun _ _ h => h.1.1.1.1 rfl
  have hcj : L.At (bot (-s)) (fun x : X => x.1.1.2.2) := fun _ _ h => h.1.1.2.2 rfl
  have hdj : L.At (top (-s)) (fun x : X => x.1.1.2.1) := fun _ _ h => h.1.1.2.1 rfl
  have hr' : bits S ≤ ρ := (bits_le_iff S ρ).2 (by rwa [← Nat.card_eq_fintype_card])
  have hab : dist a b = 1-y := by
    rw [show dist a b = |(1-y/2) - y/2| from distVertical .., abs_of_nonneg (by linarith)]
    ring
  have hca : dist cent a = y/2 := by
    rw [cent, show dist (xy 0 1) a = |1 - (1-y/2)| from distVertical ..,
      abs_of_nonneg (by linarith)]
    ring
  have hb0 : dist b 0 = y/2 := by
    rw [← xy_zero, show dist b (xy 0 0) = |y/2 - 0| from distVertical ..,
      sub_zero, abs_of_nonneg (by linarith)]
  have hw := sparseWidth s y hy1
  have hw' : Width {a,b,bot (-s),top (-s)} ((2-y+Real.sqrt (s^2+y^2))/2) := by
    simpa only [neg_sq] using sparseWidth (-s) y hy1
  let value (k : S) := M k.val.1 k.val.2
  have hStart :=
    (tpWireOfAt hsa hsb).mul ((hsa.then_apply value).tp)
  have he {x : X} (hx : wire S ℂ x.2.1 * value x.2.1.1 ≠ 0) : x.2.1.1 = x.2.1.2 := by
    by_contra hn
    exact hx (by simp [wire, hn])
  have hi := tp_copy_two (hsa.then_apply (fun k => k.val.1)) (hsb.then_apply (fun k => k.val.1))
    (hva.then_apply Prod.fst) (hub.then_apply Prod.fst) hci hdi
    (fun _ hx => congrArg (fun k : S => k.val.1) (he hx)) hw hStart
  have hj := tp_copy_two (hsa.then_apply (fun k => k.val.2)) (hsb.then_apply (fun k => k.val.2))
    (hva.then_apply Prod.snd) (hub.then_apply Prod.snd) hcj hdj
    (fun _ hx => congrArg (fun k : S => k.val.2) (he (left_ne_zero_of_mul hx))) hw' hi
  have hFull := (hj.mul (tpWireOfAt hTop hva)).mul (tpWireOfAt hub hBot)
  refine (hFull.contract.mono ?_).congr (fun z => ?_)
  · rw [hab, hca, hb0, bits_prod]
    calc
      _ = (2 + y + Real.sqrt (s^2+y^2)) * bits A + (1-y) * bits S := by ring
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hr' (sub_nonneg.mpr hy1)) _
  · let copyI (k : S) (v u : Pair A) : ℂ :=
      if v.1 = u.1 ∧ z.1.1.2 = k.val.1 ∧ z.1.1.1 = k.val.1 then 1 else 0
    let copyJ (k : S) (v u : Pair A) : ℂ :=
      if v.2 = u.2 ∧ z.1.2.2 = k.val.2 ∧ z.1.2.1 = k.val.2 then 1 else 0
    calc
      _ = ∑ q : (S × S) × (Pair A × Pair A),
          if q.2.2 = z.2.2 then
            if z.2.1 = q.2.1 then
              if q.1.1 = q.1.2 then
                value q.1.1 * copyI q.1.1 q.2.1 q.2.2 * copyJ q.1.1 q.2.1 q.2.2
              else 0
            else 0
          else 0 := by
        apply Finset.sum_congr rfl
        intro q _
        change wire S ℂ q.1 * value q.1.1 * copyI q.1.1 q.2.1 q.2.2 *
          copyJ q.1.1 q.2.1 q.2.2 * wire (Pair A) ℂ (z.2.1, q.2.1) *
          wire (Pair A) ℂ (q.2.2, z.2.2) = _
        by_cases h₁ : z.2.1 = q.2.1 <;> by_cases h₂ : q.2.2 = z.2.2 <;>
          by_cases h₃ : q.1.1 = q.1.2 <;> simp [wire, h₁, h₂, h₃]
      _ = ∑ k : S, value k * copyI k z.2.1 z.2.2 * copyJ k z.2.1 z.2.2 := by
        simp only [Fintype.sum_prod_type (α₁ := S × S) (α₂ := Pair A × Pair A),
          Fintype.sum_prod_type (α₁ := S) (α₂ := S),
          Fintype.sum_prod_type (α₁ := Pair A) (α₂ := Pair A),
          Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      _ = charged M z := by
        have hdelta (k : S) : value k * copyI k z.2.1 z.2.2 * copyJ k z.2.1 z.2.2 =
            if (z.2.1 = z.2.2 ∧ (z.1.1.1 = z.1.1.2 ∧ z.1.2.1 = z.1.2.2)) ∧
              k.val = (z.1.1.1, z.1.2.1) then value k else 0 := by
          let I := z.2.1.1 = z.2.2.1 ∧ z.1.1.2 = k.val.1 ∧ z.1.1.1 = k.val.1
          let J := z.2.1.2 = z.2.2.2 ∧ z.1.2.2 = k.val.2 ∧ z.1.2.1 = k.val.2
          have hmatch : I ∧ J ↔
              (z.2.1 = z.2.2 ∧ (z.1.1.1 = z.1.1.2 ∧ z.1.2.1 = z.1.2.2)) ∧
                k.val = (z.1.1.1, z.1.2.1) := by
            simp only [I, J, Prod.ext_iff]
            grind
          change value k * (if I then 1 else 0) * (if J then 1 else 0) = _
          simp only [← hmatch]
          by_cases hi : I <;> by_cases hj : J <;> simp [hi, hj]
        simp_rw [hdelta]
        by_cases hp : z.1.1.1 = z.1.1.2 ∧ z.1.2.1 = z.1.2.2
        · by_cases hc : z.2.1 = z.2.2
          · simpa only [hp, hc, true_and, charged, tmul_apply, phase, wire, ite_true,
              mul_one, value]
              using sumSupport M (z.1.1.1, z.1.2.1)
          · simp [hc, charged, wire]
        · simp [hp, charged, phase]

end WalshRank.Bridge
