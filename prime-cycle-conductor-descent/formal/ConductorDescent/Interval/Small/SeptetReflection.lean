module

import ConductorDescent.Basic.ListIdentities
public import ConductorDescent.Interval.Small.SeptetTwoSplits

/-!
# Reflecting the cube of a ratio
-/

public section

namespace ConductorDescent.Interval.Small.Septet

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}


variable {a b c d z w : ℂ}

private theorem reflect (pm : ¬5 ∣ 3 * r) (nz : z ≠ 0) (zp : (z ^ r) ^ 5 = 1) :
    ∃ w : ℂ, w ≠ 0 ∧ w ^ r = z ^ r ∧ w ^ 5 = (z ^ 5)⁻¹ := by
  obtain ⟨l, hl⟩ : ∃ l : ℕ, r * l ≡ 1 [MOD 5] := by
    have nd : ¬5 ∣ r := fun h => pm (dvd_mul_of_dvd_right h _)
    by_cases h : r % 5 = 1
    · exact ⟨1,by simpa [Nat.ModEq] using h⟩
    by_cases h' : r % 5 = 2
    · exact ⟨3,by unfold Nat.ModEq; omega⟩
    by_cases h'' : r % 5 = 3
    · exact ⟨2,by unfold Nat.ModEq; omega⟩
    exact ⟨4,by unfold Nat.ModEq; omega⟩
  have e : ((z ^ r) ^ l) ^ r = z ^ r := by
    rw [pow_right_comm, ← pow_mul, pow_eq_pow_of_modEq hl zp, pow_one]
  refine ⟨z⁻¹ * ((z ^ r) ^ l) ^ 2,by positivity,?_,?_⟩
  · rw [mul_pow, inv_pow, pow_right_comm _ 2 r, e, sq, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ nz), one_mul]
  rw [mul_pow, inv_pow, pow_right_comm _ 2 5, pow_right_comm (z ^ r) l 5, zp, one_pow,
    one_pow, mul_one]

/-- If z^r is a nonidentity fifth root, the pooled count of cube ratios at z equals
that at some w with w^r = z^r and w^5 = (z^5)⁻¹. -/
@[expose]
def Reflected (r : ℕ) (A B : G → ℂ) : Prop :=
  ∀ z : ℂ, z ≠ 0 → z ^ r ≠ 1 → (z ^ r) ^ 5 = 1 →
    ∃ w : ℂ, w ^ r = z ^ r ∧ w ^ 5 = (z ^ 5)⁻¹ ∧
      links 3 z (rowBag A) (rowBag A) + links 3 z (rowBag B) (rowBag B) =
      links 3 w (rowBag A) (rowBag A) + links 3 w (rowBag B) (rowBag B)

theorem Reflected.symm (h : Reflected r A B) : Reflected r B A := by
  intro z nz ne zp
  obtain ⟨w,p,q,e⟩ := h z nz ne zp
  exact ⟨w,p,q,(add_comm ..).trans (e.trans (add_comm ..))⟩

variable [Group G]

theorem mirror (hk : 0 < k) (lay : Layer 5 (3 * r) A B) (pm : ¬5 ∣ 3 * r)
    (eight : powerCount (3 * r) 1 (rowBag (correctedList A B t)) = 8)
    (h : Lag k 5 (rowBag (correctedList A B t))) (nz : z ^ r ≠ 1) (nw : w ^ r ≠ 1)
    (same : z ^ 5 = w ^ 5) :
    powerCount 3 z (rowBag (correctedList A B t)) =
      powerCount 3 w (rowBag (correctedList A B t)) := by
  obtain ⟨_, a, _, b, _, c, hc, d, hd, eq⟩ := h
  rw [show 10 - 5 = 5 by decide] at eq
  have bound := lay.powers t
  rw [eq] at bound eight ⊢
  have cp := bound c (by simp [cycle_origin (by decide : Nat.Prime 5)])
  have dp := bound d (by simp [cycle_origin (by decide : Nat.Prime 5)])
  simp only [powerCount_add, count_full (by decide : Nat.Prime 3) lay.1,
    uniform_block hk (by decide) pm hc cp (one_pow _),
    uniform_block hk (by decide) pm hd dp (one_pow _)] at eight
  have both : a ^ (3*r) = 1 ∧ b ^ (3*r) = 1 := by split_ifs at eight <;> first | omega | tauto
  have miss {a z : ℂ} (h : a ^ (3*r) = 1) (ne : z ^ r ≠ 1) : a ^ 3 ≠ z := by
    rintro rfl
    exact ne ((pow_mul ..).symm.trans h)
  simp only [powerCount_add, count_full (by decide : Nat.Prime 3) (dvd_refl 3),
    ite_eq_right (miss both.1 nz), ite_eq_right (miss both.2 nz),
    ite_eq_right (miss both.1 nw), ite_eq_right (miss both.2 nw),
    count_coprime hk hc (by decide) (by decide : Nat.Coprime 5 3),
    count_coprime hk hd (by decide) (by decide : Nat.Coprime 5 3), same]

theorem reflected (hk : 0 < k) (l : IsRow k A) (b : IsRow k B)
    (lay : Layer 5 (3 * r) A B) (pm : ¬5 ∣ 3 * r)
    (eight : ∀ t ≠ 1, powerCount (3 * r) 1 (rowBag (correctedList A B t)) = 8)
    (h : Pattern k 5 A B) : Reflected r A B := by
  intro z nz ne zp
  obtain ⟨w, nw, wr, wf⟩ := reflect pm nz zp
  refine ⟨w, wr, wf, ?_⟩
  have diff : z ≠ 1 := fun e => ne (by rw [e, one_pow])
  have opp : (w⁻¹) ^ r ≠ 1 := by rwa [inv_pow, wr, inv_ne_one]
  have one : w⁻¹ ≠ 1 := fun e => opp (by rw [e, one_pow])
  have same : z ^ 5 = (w⁻¹) ^ 5 := by rw [inv_pow, wf, inv_inv]
  rw [links_reverse nw 3 (rowBag A), links_reverse nw 3 (rowBag B),
    ← count_nonidentity hk l b nz diff, ← count_nonidentity hk l b (inv_ne_zero nw) one]
  apply sum_congr rfl
  intro t ht
  have nt := (mem_erase.mp ht).1
  exact mirror hk lay pm (eight t nt) (h t nt) ne opp same

end ConductorDescent.Interval.Small.Septet
