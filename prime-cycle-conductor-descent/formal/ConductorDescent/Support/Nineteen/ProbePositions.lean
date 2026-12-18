module

public import ConductorDescent.Statements.NineteenColumns
import ConductorDescent.Support.Nineteen.ComparisonFormula
import ConductorDescent.SmallNorm.ThreePentagons
import ConductorDescent.Interval.PowerImages

/-!
# Reading the two sites used by a pentagon
-/

public section

namespace ConductorDescent.Statements

open Order19

open Boundary
open scoped Classical

variable {D : Multiset ℂ} {B : Row} {X : Finset Time} {w v y : ℂ}

private theorem positions (legal : AllLetters 7 D) (hy : y ∈ roots 7)
    (nw : w ≠ 0) (nv : v ≠ 0) (ne : w ≠ v) {a : ℂ}
    (part : SmallNorm.PartialBlock 5 a (atSites B X))
    (first : y * w ∈ atSites B X) (second : y * v ∈ atSites B X) :
    ∃ x ∈ X, ∃ t ∈ X, x ≠ t ∧ B x = y * w ∧ B t = y * v ∧
      ∀ d ∈ roots 7, (SmallNorm.strip B D X.val w v d).toAdd =
        (x.toAdd - t.toAdd) * (D.count (y * d) : ZMod 19) := by
  rw [mul_comm] at first second
  obtain ⟨x,hx,e₁,h₁⟩ := SmallNorm.weighted_site (B := B) (X := X.val) legal nw part first hy
  obtain ⟨t,ht,e₂,h₂⟩ := SmallNorm.weighted_site (B := B) (X := X.val) legal nv part second hy
  refine ⟨x,hx,t,ht,?_,e₁.trans (mul_comm _ _),e₂.trans (mul_comm _ _),?_⟩
  · intro h
    exact ne (mul_right_cancel₀ (letter_ne_zero (by decide : 7 ≠ 0) hy)
      (e₁.symm.trans ((congrArg B h).trans e₂)))
  intro d hd
  rw [SmallNorm.strip,h₁ d hd,h₂ d hd,toAdd_div,toAdd_pow,toAdd_pow,nsmul_eq_mul,
    nsmul_eq_mul,mul_comm d y,← mul_sub,mul_comm]

private theorem directed (legal : AllLetters 7 D) (hy : y ∈ roots 7)
    (nw : w ≠ 0) (nv : v ≠ 0) (ne : w ≠ v) (same : w ^ 5 = v ^ 5)
    (away : w ^ 35 ≠ (w⁻¹) ^ 35) (eq : atSites B X = cycleBag 5 (y * w)) :
    ∃ x ∈ X, ∃ t ∈ X, x ≠ t ∧ B x = y * w ∧ B t = y * v ∧
      ∀ d ∈ roots 7, variation B D X w v d =
        (x.toAdd - t.toAdd) * (D.count (y * d) : ZMod 19) := by
  have nz := mul_ne_zero (letter_ne_zero (by decide : 7 ≠ 0) hy) nw
  have part : SmallNorm.PartialBlock 5 (y * w) (atSites B X) := by
    rw [eq]
    exact SmallNorm.full_block (by decide) nz
  have left : y * w ∈ atSites B X := by
    rw [eq]
    exact cycle_mem (by decide) nz rfl
  have right : y * v ∈ atSites B X := by
    rw [eq]
    exact cycle_mem (by decide) nz (by rw [mul_pow,mul_pow,same])
  obtain ⟨x,hx,t,ht,h,e₁,e₂,read⟩ := positions (B := B) (X := X) legal hy nw nv ne part left right
  refine ⟨x,hx,t,ht,h,e₁,e₂,fun d hd => ?_⟩
  have rev : (v⁻¹) ^ 35 = (w⁻¹) ^ 35 := by
    rw [inv_pow,inv_pow,show (35 : ℕ) = 5 * 7 by decide,pow_mul,pow_mul,same]
  have out : (y * w) ^ 35 ≠ (v⁻¹) ^ 35 := by
    rw [mul_pow,show y ^ 35 = 1 from letter_of_dvd (by decide) hy,one_mul,rev]
    exact away
  have miss := SmallNorm.strip_miss (B := B) (X := X.val) (d := d⁻¹) legal (inv_ne_zero nv)
    (inv_ne_zero nw) rev part out (invPhase ⟨d,hd⟩).2
  rw [variation_eq,SmallNorm.profile,miss,mul_one,read d hd]

/-- In a full or punctured pentagon centred at y, take a nonidentity fifth root w.
The letters y*w and y/w occupy distinct sites. Their site difference multiplies
a symmetric column. -/
theorem symmetric_contributions_at_nineteen :
  ∀ D : Multiset ℂ, (∀ z ∈ D, z ∈ roots 7) → ∀ (B : Row) (X : Finset Time),
    ∀ y ∈ roots 7, (atSites B X = cycleBag 5 y ∨ atSites B X = (cycleBag 5 y).erase y) →
    ∀ w ∈ roots 5, w ≠ 1 →
      ∃ x ∈ X, ∃ v ∈ X, x ≠ v ∧ B x = y * w ∧ B v = y * w⁻¹ ∧
        ∀ d ∈ roots 7, variation B D X w w⁻¹ d =
          (x.toAdd - v.toAdd) * ((D.count (y * d) : ZMod 19) + D.count (y / d)) := by
  intro D legal B X y hy form w hw ne
  have hit : SmallNorm.TestedBlock y (atSites B X) := by
    rcases form with eq | eq
    · rw [eq]
      exact SmallNorm.tested_full (letter_ne_zero (by decide : 7 ≠ 0) hy)
    rw [eq]
    exact SmallNorm.tested_puncture hy
  have nw := letter_ne_zero (by decide : 5 ≠ 0) hw
  have five : w ^ 5 = 1 := hw
  have outside : w ^ 7 ≠ 1 := by
    intro e
    exact ne (Interval.equal_powers (by decide : Nat.Coprime 5 7) (by decide)
      (five.trans (one_pow _).symm) (e.trans (one_pow _).symm))
  have diff : w ≠ w⁻¹ := by
    intro e
    have h : w ^ 2 = 1 := by rw [pow_two,congrArg (w * ·) e,mul_inv_cancel₀ nw]
    exact ne (Interval.equal_powers (by decide : Nat.Coprime 2 5) (by decide)
      (h.trans (one_pow _).symm) (five.trans (one_pow _).symm))
  have left := hit.hit (y * w) (by rw [mul_pow,five,mul_one])
    (by rw [mul_pow,show y ^ 7 = 1 from hy,one_mul]; exact outside)
  have right := hit.hit (y * w⁻¹) (by rw [mul_pow,inv_pow,five,inv_one,mul_one])
    (by rw [mul_pow,show y ^ 7 = 1 from hy,one_mul,inv_pow]; exact inv_ne_one.mpr outside)
  obtain ⟨x,hx,t,ht,h,e₁,e₂,read⟩ := positions (B := B) (X := X) legal hy nw
    (inv_ne_zero nw) diff hit.part left right
  refine ⟨x,hx,t,ht,h,e₁,e₂,fun d hd => ?_⟩
  rw [variation_eq,SmallNorm.profile,inv_inv,toAdd_mul,read d hd,read d⁻¹ (invPhase ⟨d,hd⟩).2,
    ← mul_add,← div_eq_mul_inv]

theorem symmetric_contributions_at_nineteen_statement : SymmetricContributionsAtNineteen :=
  symmetric_contributions_at_nineteen

/-- Outside the base case the two directions at a fixed 35th power separate.
The site difference reverses sign on the inverse translate. -/
theorem directed_contributions_at_nineteen :
  ∀ D : Multiset ℂ, (∀ z ∈ D, z ∈ roots 7) → ∀ (B : Row) (X : Finset Time),
    ∀ w v : ℂ, w ≠ 0 → v ≠ 0 → w ≠ v → w / v ∈ roots 5 → w ^ 35 ≠ (w⁻¹) ^ 35 →
    ∀ y ∈ roots 7,
      (atSites B X = cycleBag 5 (y * w) →
        ∃ x ∈ X, ∃ t ∈ X, x ≠ t ∧ B x = y * w ∧ B t = y * v ∧
          ∀ d ∈ roots 7, variation B D X w v d =
            (x.toAdd - t.toAdd) * (D.count (y * d) : ZMod 19)) ∧
      (atSites B X = cycleBag 5 (y / w) →
        ∃ x ∈ X, ∃ t ∈ X, x ≠ t ∧ B x = y / w ∧ B t = y / v ∧
          ∀ d ∈ roots 7, variation B D X w v d =
            (t.toAdd - x.toAdd) * (D.count (y / d) : ZMod 19)) := by
  intro D legal B X w v nw nv ne ratio away y hy
  have same : w ^ 5 = v ^ 5 := by
    have h : (w / v) ^ 5 = 1 := ratio
    rw [div_pow] at h
    exact (div_eq_one_iff_eq (pow_ne_zero _ nv)).mp h
  refine ⟨directed legal hy nw nv ne same away,fun eq => ?_⟩
  have rev : (v⁻¹) ^ 5 = (w⁻¹) ^ 5 := by rw [inv_pow,inv_pow,same]
  have out : (v⁻¹) ^ 35 ≠ ((v⁻¹)⁻¹) ^ 35 := by
    rw [inv_inv,inv_pow,show (35 : ℕ) = 5 * 7 by decide,pow_mul,← same,← pow_mul]
    rw [inv_pow] at away
    exact away.symm
  have nz := letter_ne_zero (by decide : 7 ≠ 0) hy
  have full : atSites B X = cycleBag 5 (y * v⁻¹) := by
    rw [eq,div_eq_mul_inv]
    exact SmallNorm.same_cycle (by decide) (mul_ne_zero nz (inv_ne_zero nw))
      (mul_ne_zero nz (inv_ne_zero nv)) (by rw [mul_pow,mul_pow,rev])
  obtain ⟨t,ht,x,hx,nt,e₁,e₂,read⟩ := directed (B := B) (X := X) legal hy
    (inv_ne_zero nv) (inv_ne_zero nw) (fun h => ne (inv_inj.mp h).symm) rev out full
  refine ⟨x,hx,t,ht,nt.symm,?_,?_,fun d hd => ?_⟩
  · rwa [div_eq_mul_inv]
  · rwa [div_eq_mul_inv]
  have h := read d⁻¹ (invPhase ⟨d,hd⟩).2
  rwa [variation_eq,SmallNorm.profile,inv_inv,inv_inv,inv_inv,mul_comm,← div_eq_mul_inv,
    ← SmallNorm.profile,← variation_eq] at h

theorem directed_contributions_at_nineteen_statement : DirectedContributionsAtNineteen :=
  directed_contributions_at_nineteen

end ConductorDescent.Statements
