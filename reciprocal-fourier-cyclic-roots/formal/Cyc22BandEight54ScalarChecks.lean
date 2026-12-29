module

public import Cyc22BandEight54Columns
import Mathlib.Order.Fin.Basic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators
open NoHole64

noncomputable section

local notation "F₁₁" => ZMod 11

/-- An integer order key, used only for comparisons. Its injectivity
on arbitrary finite sets is neither needed nor assumed. -/
@[expose] def orderKey (A B : Finset F₁₁) : ℕ := 2048*setScore A + setScore B

/-- Size, centering, overlap and scale ordering checks for a column representative. -/
@[expose] def ScoreGuard (c : Fin 96) : Prop :=
  (P c).card = 4 ∧ (N c).card = 4 ∧
  (∑ y ∈ P c,y) = 0 ∧ (∑ y ∈ N c,y) = 0 ∧
  (P c ∩ N c).card ≤ 2 ∧
  (c.val < 95 →
    let successor : Fin 96 := ⟨(c.val+1)%96,Nat.mod_lt _ (by decide)⟩
    orderKey (P successor) (N successor) < orderKey (P c) (N c)) ∧
  ∀ d : F₁₁, d ≠ 0 →
    let a := orderKey (mount 0 d (P c)) (mount 0 d (N c))
    a ≤ orderKey (P c) (N c) ∧
      (a = orderKey (P c) (N c) → d = 1 ∨ (nCols c = 5 ∧ d = -1))

theorem nRows_le (s : Fin 2) : nRows s ≤ 10 := by
  unfold nRows
  split <;> decide

theorem nCols_le (c : Fin 96) : nCols c ≤ 10 := by
  unfold nCols
  split <;> decide

theorem factor_val {n : ℕ} (h : n ≤ 10) (i : Fin n) :
    (factor i).val = i.val+1 :=
  ZMod.val_natCast_of_lt (by omega)

theorem factor_ne {n : ℕ} (h : n ≤ 10) (i : Fin n) : factor i ≠ 0 := by
  intro he
  have bad := factor_val h i
  rw [he,ZMod.val_zero] at bad
  omega

theorem small_ne (u : RowScale) : factor u.2 ≠ 0 := factor_ne (nRows_le u.1) u.2
theorem slope_ne (u : ColScale) : factor u.2 ≠ 0 := factor_ne (nCols_le u.1) u.2

private theorem tie_factor {n : ℕ} (hn : n ≤ 10) (i j : Fin n)
    (tie : factor j / factor i = 1 ∨ (n = 5 ∧ factor j / factor i = -1)) : i = j := by
  have hi := factor_ne hn i
  rcases tie with h | ⟨rfl,h⟩
  · have e := (div_eq_iff hi).mp h
    rw [one_mul] at e
    have hv := congrArg ZMod.val e
    rw [factor_val hn,factor_val hn] at hv
    exact Fin.ext (by omega)
  · have he := (div_eq_iff hi).mp h
    exact False.elim ((by decide : ∀ a b : Fin 5, factor b = -1 * factor a → False) i j he)

theorem unscale {X Y : Finset F₁₁} {d e : F₁₁} (hd : d ≠ 0)
    (h : mount 0 d X = mount 0 e Y) : mount 0 (e/d) Y = X := by
  apply mount_injective 0 d hd
  rw [h]
  unfold mount
  rw [Finset.image_image]
  apply congrArg (Finset.image · Y)
  funext y
  simp only [Function.comp_apply,zero_add,← mul_assoc,mul_div_cancel₀ _ hd]

theorem row_data : ∀ s, (shortSet s).card = 3 ∧ (∑ x ∈ shortSet s,x) = 0 := by
  decide

theorem row_injective : Function.Injective shortScaled := by
  rintro ⟨s,i⟩ ⟨t,j⟩ h
  have all : ∀ a b : Fin 2, ∀ i : Fin (nRows a), ∀ j : Fin (nRows b),
      shortScaled ⟨a,i⟩ = shortScaled ⟨b,j⟩ → a = b ∧ i.val = j.val := by
    decide
  obtain ⟨rfl,eq⟩ := all s t i j h
  have hji : i = j := Fin.ext eq
  subst j
  rfl

theorem score_injective (ok : ∀ c, ScoreGuard c) :
    Function.Injective (fun c => orderKey (P c) (N c)) := by
  apply StrictAnti.injective
  apply Fin.strictAnti_iff_succ_lt.mpr
  intro i
  have s := (ok i.castSucc).2.2.2.2.2.1 i.isLt
  have successor : (⟨(i.castSucc.val+1)%96,Nat.mod_lt _ (by decide)⟩ : Fin 96) = i.succ := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)
  dsimp only at s
  rw [successor] at s
  exact s

theorem col_injective (ok : ∀ c, ScoreGuard c) : Function.Injective columnScaled := by
  have compare (u v : ColScale) (same : columnScaled u = columnScaled v) :
      orderKey (P u.1) (N u.1) ≤ orderKey (P v.1) (N v.1) ∧
      (orderKey (P u.1) (N u.1) = orderKey (P v.1) (N v.1) →
        factor v.2 / factor u.2 = 1 ∨
          (nCols v.1 = 5 ∧ factor v.2 / factor u.2 = -1)) := by
    have hp : mount 0 (factor v.2 / factor u.2) (P v.1) = P u.1 :=
      unscale (slope_ne u) (congrArg Prod.fst same)
    have hn : mount 0 (factor v.2 / factor u.2) (N v.1) = N u.1 :=
      unscale (slope_ne u) (congrArg Prod.snd same)
    have h := (ok v.1).2.2.2.2.2.2 _ (div_ne_zero (slope_ne v) (slope_ne u))
    dsimp only at h
    rw [hp,hn] at h
    exact h
  rintro ⟨c,i⟩ ⟨d,j⟩ e
  have a := compare ⟨c,i⟩ ⟨d,j⟩ e
  have b := compare ⟨d,j⟩ ⟨c,i⟩ e.symm
  have eq := le_antisymm a.1 b.1
  have same : c = d := score_injective ok eq
  subst d
  have m : i = j := tie_factor (nCols_le c) i j (a.2 eq)
  subst j
  rfl

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
