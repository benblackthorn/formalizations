module

public import Cyc22PrimeField
public import RFCentralUniversalFourierFour
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

namespace RF.Central11.CoefficientSaturation

open scoped BigOperators

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact
local notation "QKey" => ZMod 11

private def quartetShape (t : Fin 4) : Finset QKey :=
  Finset.univ.image (fixedLabel t)

private theorem quartet_shape_card (t : Fin 4) : (quartetShape t).card = 4 := by
  fin_cases t <;> decide

private theorem quartet_shape_sum (t : Fin 4) :
    ∑ x ∈ quartetShape t, x = 0 := by
  fin_cases t <;> decide

private def quartetAffine (t : Fin 4) (m c : QKey) : Finset QKey :=
  (quartetShape t).image (fun x => m*x+c)

private theorem quartet_affine_injective {m : QKey} (hm : m ≠ 0) (c : QKey) :
    Function.Injective (fun x : QKey => m*x+c) := by
  intro x y h
  exact mul_left_cancel₀ hm (add_right_cancel h)

private theorem quartet_affine_card (t : Fin 4) (m c : QKey) (hm : m ≠ 0) :
    (quartetAffine t m c).card = 4 := by
  rw [quartetAffine, Finset.card_image_of_injective _ (quartet_affine_injective hm c),
    quartet_shape_card]

private theorem quartet_affine_sum (t : Fin 4) (m c : QKey) (hm : m ≠ 0) :
    ∑ x ∈ quartetAffine t m c, x = 4*c := by
  calc
    _ = ∑ x ∈ quartetShape t, (m*x+c) := by
      unfold quartetAffine
      exact Finset.sum_image (quartet_affine_injective hm c).injOn
    _ = 4*c := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, quartet_shape_sum, mul_zero,
        Finset.sum_const, quartet_shape_card, zero_add, nsmul_eq_mul]
      rfl

/-- Only comparisons of four fixed scalar representatives under a
single nonzero relative dilation; never an enumeration of physical masks. -/
private def quartetScaleRelation (t u : Fin 4) (k : QKey) : Prop :=
  k ≠ 0 →
    (quartetShape t).image (fun x => k*x) = quartetShape u →
    t = u ∧ (k = 1 ∨ (t.val < 2 ∧ k = -1))

private theorem quartet_relation0 (u : Fin 4) (k : QKey) :
    quartetScaleRelation 0 u k := by
  unfold quartetScaleRelation
  revert u k
  decide +kernel

private theorem quartet_relation1 (u : Fin 4) (k : QKey) :
    quartetScaleRelation 1 u k := by
  unfold quartetScaleRelation
  revert u k
  decide +kernel

private theorem quartet_relation2 (u : Fin 4) (k : QKey) :
    quartetScaleRelation 2 u k := by
  unfold quartetScaleRelation
  revert u k
  decide +kernel

private theorem quartet_relation3 (u : Fin 4) (k : QKey) :
    quartetScaleRelation 3 u k := by
  unfold quartetScaleRelation
  revert u k
  decide +kernel

private theorem quartet_scaled_relation (t u : Fin 4) (k : QKey) :
    quartetScaleRelation t u k := by
  fin_cases t
  · exact quartet_relation0 u k
  · exact quartet_relation1 u k
  · exact quartet_relation2 u k
  · exact quartet_relation3 u k

/-- Symmetric representatives use positive scales 1..5 modulo sign;
asymmetric representatives use all nonzero scales 1..10. -/
private abbrev QuartetParameters :=
  (Fin 2 × Fin 5 × QKey) ⊕ (Fin 2 × Fin 10 × QKey)

private def quartetParamTag : QuartetParameters → Fin 4
  | .inl (i,_,_) => ⟨i.val, by omega⟩
  | .inr (i,_,_) => ⟨i.val+2, by omega⟩

private def quartetParamScale : QuartetParameters → QKey
  | .inl (_,j,_) => ((j.val+1 : ℕ) : QKey)
  | .inr (_,j,_) => ((j.val+1 : ℕ) : QKey)

private def quartetParamCenter : QuartetParameters → QKey
  | .inl (_,_,c) => c
  | .inr (_,_,c) => c

private theorem quartet_param_nonzero (p : QuartetParameters) :
    quartetParamScale p ≠ 0 := by
  rcases p with ⟨i,j,c⟩ | ⟨i,j,c⟩
  · intro h
    have e := congrArg ZMod.val h
    change (((j.val+1 : ℕ) : QKey).val) = 0 at e
    rw [ZMod.val_natCast_of_lt (by omega : j.val+1 < 11)] at e
    omega
  · intro h
    have e := congrArg ZMod.val h
    change (((j.val+1 : ℕ) : QKey).val) = 0 at e
    rw [ZMod.val_natCast_of_lt (by omega : j.val+1 < 11)] at e
    omega

private theorem quartet_param_small (p : QuartetParameters)
    (h : (quartetParamTag p).val < 2) : (quartetParamScale p).val ≤ 5 := by
  rcases p with ⟨i,j,c⟩ | ⟨i,j,c⟩
  · change (((j.val+1 : ℕ) : QKey).val) ≤ 5
    rw [ZMod.val_natCast_of_lt (by omega : j.val+1 < 11)]
    omega
  · change i.val+2 < 2 at h
    omega

private theorem quartet_param_read {p q : QuartetParameters}
    (ht : quartetParamTag p = quartetParamTag q)
    (hs : quartetParamScale p = quartetParamScale q)
    (hc : quartetParamCenter p = quartetParamCenter q) : p = q := by
  rcases p with ⟨i,j,c⟩ | ⟨i,j,c⟩ <;> rcases q with ⟨r,s,d⟩ | ⟨r,s,d⟩
  · have t := congrArg Fin.val ht
    change i.val = r.val at t
    have it : i = r := Fin.ext t
    have e := congrArg ZMod.val hs
    change (((j.val+1 : ℕ) : QKey).val) = (((s.val+1 : ℕ) : QKey).val) at e
    rw [ZMod.val_natCast_of_lt (by omega : j.val+1 < 11),
      ZMod.val_natCast_of_lt (by omega : s.val+1 < 11)] at e
    change c = d at hc
    exact congrArg Sum.inl (Prod.ext it (Prod.ext (show j = s by apply Fin.ext; omega) hc))
  · have e := congrArg Fin.val ht
    change i.val = r.val+2 at e
    omega
  · have e := congrArg Fin.val ht
    change i.val+2 = r.val at e
    omega
  · have e := congrArg Fin.val ht
    change i.val+2 = r.val+2 at e
    have it : i = r := Fin.ext (by omega)
    have f := congrArg ZMod.val hs
    change (((j.val+1 : ℕ) : QKey).val) = (((s.val+1 : ℕ) : QKey).val) at f
    rw [ZMod.val_natCast_of_lt (by omega : j.val+1 < 11),
      ZMod.val_natCast_of_lt (by omega : s.val+1 < 11)] at f
    change c = d at hc
    exact congrArg Sum.inr (Prod.ext it (Prod.ext (show j = s by apply Fin.ext; omega) hc))

private def quartetParamImage (p : QuartetParameters) : Finset QKey :=
  quartetAffine (quartetParamTag p) (quartetParamScale p) (quartetParamCenter p)

private theorem quartet_param_image_injective : Function.Injective quartetParamImage := by
  intro p q h
  change quartetAffine (quartetParamTag p) (quartetParamScale p) (quartetParamCenter p)
    = quartetAffine (quartetParamTag q) (quartetParamScale q) (quartetParamCenter q) at h
  have hc : quartetParamCenter p = quartetParamCenter q := by
    have e := congrArg (fun s : Finset QKey => ∑ x ∈ s, x) h
    rw [quartet_affine_sum _ _ _ (quartet_param_nonzero p),
      quartet_affine_sum _ _ _ (quartet_param_nonzero q)] at e
    exact mul_left_cancel₀ (by decide : (4 : QKey) ≠ 0) e
  let k := (quartetParamScale q)⁻¹ * quartetParamScale p
  have kn : k ≠ 0 :=
    mul_ne_zero (inv_ne_zero (quartet_param_nonzero q)) (quartet_param_nonzero p)
  have e := congrArg
    (fun s : Finset QKey => s.image
      (fun x => (quartetParamScale q)⁻¹ * (x-quartetParamCenter q))) h
  simp only [quartetAffine, Finset.image_image, Function.comp_def] at e
  have lp (x : QKey) :
      (quartetParamScale q)⁻¹ *
        (quartetParamScale p*x+quartetParamCenter p-quartetParamCenter q) = k*x := by
    rw [hc]
    unfold k
    ring
  have rq (x : QKey) :
      (quartetParamScale q)⁻¹ *
        (quartetParamScale q*x+quartetParamCenter q-quartetParamCenter q) = x := by
    rw [add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ (quartet_param_nonzero q), one_mul]
  simp only [lp, rq, Finset.image_id'] at e
  have rel := quartet_scaled_relation (quartetParamTag p) (quartetParamTag q) k
  unfold quartetScaleRelation at rel
  obtain ⟨ht,rest⟩ := rel kn e
  have hs : quartetParamScale p = quartetParamScale q := by
    rcases rest with one | ⟨small, neg⟩
    · apply mul_left_cancel₀ (inv_ne_zero (quartet_param_nonzero q))
      calc
        _ = (1 : QKey) := one
        _ = _ := (inv_mul_cancel₀ (quartet_param_nonzero q)).symm
    · have he : quartetParamScale p = -quartetParamScale q := by
        apply mul_left_cancel₀ (inv_ne_zero (quartet_param_nonzero q))
        calc
          _ = (-1 : QKey) := neg
          _ = _ := by rw [mul_neg, inv_mul_cancel₀ (quartet_param_nonzero q)]
      have hp := quartet_param_small p small
      have hq : (quartetParamTag q).val < 2 := by rw [← ht]; exact small
      have hq' := quartet_param_small q hq
      let : NeZero (quartetParamScale q) := ⟨quartet_param_nonzero q⟩
      have v := congrArg ZMod.val he
      rw [ZMod.val_neg_of_ne_zero] at v
      omega
  exact quartet_param_read ht hs hc

private def quartetBank : Finset (Finset QKey) := Finset.univ.image quartetParamImage

private theorem quartet_bank_card : quartetBank.card = 330 := by
  rw [quartetBank, Finset.card_image_of_injective _ quartet_param_image_injective,
    Finset.card_univ]
  simp [QuartetParameters, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card]

private theorem quartet_bank_all :
    quartetBank = Finset.powersetCard 4 (Finset.univ : Finset QKey) := by
  apply Finset.eq_of_subset_of_card_le
  · intro s hs
    change s ∈ Finset.univ.image quartetParamImage at hs
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, quartet_affine_card _ _ _ (quartet_param_nonzero p)⟩
  · rw [Finset.card_powersetCard, Finset.card_univ, ZMod.card, quartet_bank_card]; decide

/-- Every literal ordered quartet comes from one of the actual four fixed
representatives by independent affine relabelling and a permutation.
Only the representative-scale collisions are decided; exhaustiveness follows
from the injective parameter count and the cardinality of powersetCard. -/
theorem quartet_affine_fixed (a : Fin 4 → ZMod 11) (ha : Function.Injective a) :
    ∃ (t : Fin 4) (m c : ZMod 11) (σ : Equiv.Perm (Fin 4)),
      m ≠ 0 ∧ ∀ i, a i = m * fixedLabel t (σ i) + c := by
  classical
  let s : Finset QKey := Finset.univ.image a
  have hs : s.card = 4 := by
    change (Finset.univ.image a).card = 4
    rw [Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin]
  have hm : s ∈ quartetBank := by
    rw [quartet_bank_all]
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs⟩
  change s ∈ Finset.univ.image quartetParamImage at hm
  obtain ⟨p,_,hP⟩ := Finset.mem_image.mp hm
  have reach (i : Fin 4) :
      ∃ j : Fin 4,
        quartetParamScale p * fixedLabel (quartetParamTag p) j + quartetParamCenter p
          = a i := by
    have h : a i ∈ s := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    rw [← hP] at h
    change a i ∈ (quartetShape (quartetParamTag p)).image
      (fun x => quartetParamScale p*x+quartetParamCenter p) at h
    obtain ⟨x,hx,e⟩ := Finset.mem_image.mp h
    change x ∈ Finset.univ.image (fixedLabel (quartetParamTag p)) at hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨j,e⟩
  let fwd : Fin 4 → Fin 4 := fun i => Classical.choose (reach i)
  have read (i : Fin 4) :
      quartetParamScale p * fixedLabel (quartetParamTag p) (fwd i) +
        quartetParamCenter p = a i := Classical.choose_spec (reach i)
  have inj : Function.Injective fwd := by
    intro i j e
    apply ha
    rw [← read i, ← read j, e]
  let σ : Equiv.Perm (Fin 4) :=
    Equiv.ofBijective fwd ⟨inj,Finite.surjective_of_injective inj⟩
  exact ⟨quartetParamTag p,quartetParamScale p,quartetParamCenter p,σ,
    quartet_param_nonzero p,fun i => (read i).symm⟩

end RF.Central11.CoefficientSaturation
