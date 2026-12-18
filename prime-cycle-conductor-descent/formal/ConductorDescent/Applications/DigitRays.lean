module

public import ConductorDescent.Applications.DigitTail

/-!
# Listing all lines over the field of five elements

Group the representatives by their last nonzero coordinate.
That coordinate is one. The earlier coordinates run through
every assignment, built a block of five copies at a time.
-/

public section

namespace ConductorDescent.DigitCheck

/-- All assignments to n coordinates, one coordinate j at a time. -/
@[expose]
def cube (w : ℕ) : ℕ → ℕ → Lanes
  | 0, _ => blank
  | n + 1, j =>
    if j = n then collect (w * 5 ^ n) (fun i => uniform (w * 5 ^ n) i) 5
    else broadcast (w * 5 ^ n) 5 (cube w n j)

/-- Number of normalized nonzero vectors on e coordinates. -/
@[expose]
def space : ℕ → ℕ
  | 0 => 0
  | e + 1 => space e + 5 ^ e

/-- Representatives of all lines on e coordinates. -/
@[expose]
def rays (w : ℕ) : ℕ → ℕ → Lanes
  | 0, _ => blank
  | e + 1, j => splice (w * space e) (rays w e j)
      (if j = e then uniform (w * 5 ^ e) 1 else cube w e j)

variable {w p : ℕ}

theorem cube_covers (hp : p < w) (n : ℕ) (f : Word) :
    ∃ o < 5 ^ n, ∀ j, coeff w p o (cube w n j) = if j < n then f j else 0 := by
  induction n with
  | zero =>
    exact ⟨0, by decide, fun j => by simp [cube, coeff, at_blank]⟩
  | succ n ih =>
    obtain ⟨o, ho, he⟩ := ih
    have hv := ZMod.val_lt (f n)
    refine ⟨(f n).val * 5 ^ n + o, ?_, fun j => ?_⟩
    · rw [pow_succ]
      exact field_bound ho hv
    rw [grid, cube]
    by_cases hj : j = n
    · subst j
      rw [ite_eq_left rfl, coeff_collect (field_bound hp ho) hv,
        ite_eq_left (Nat.lt_succ_self _), at_uniform (field_bound hp ho), ZMod.natCast_zmod_val]
    rw [ite_eq_right hj, coeff_broadcast (field_bound hp ho) hv, ← coeff, he]
    split <;> split <;> first | rfl | omega

theorem space_mono : Monotone space := by
  apply monotone_nat_of_le_succ
  intro t
  rw [space]
  exact Nat.le_add_right _ _

theorem in_space {n e o : ℕ} (hn : n < e) (ho : o < 5 ^ n) : space n + o < space e := by
  have hs := space_mono hn
  rw [space] at hs
  omega

private theorem in_block {n e o : ℕ} (hp : p < w) (hn : n < e) (ho : o < 5 ^ n)
    (j : ℕ) : coeff w p (space n + o) (rays w e j) =
      if j = n then 1 else coeff w p o (cube w n j) := by
  induction e with
  | zero => omega
  | succ e ih =>
    rw [rays]
    by_cases he : n = e
    · subst e
      rw [high_coeff]
      split
      · exact at_uniform (field_bound hp ho) _
      rfl
    have hl : n < e := by omega
    rw [low_coeff hp (in_space hl ho)]
    exact ih hl

theorem NormalTail.covers {k e : ℕ} {y : Word}
    (h : NormalTail k (k + e) y) (hp : p < w) :
    ∃ o < space e, ∀ j < e, coeff w p o (rays w e j) = y (k + j) := by
  obtain ⟨a, hk, ha, he, hx⟩ := h
  have hn : a - k < e := by omega
  obtain ⟨o, ho, hc⟩ := cube_covers hp (a - k) (fun i => y (k + i))
  refine ⟨_, in_space hn ho, fun j hj => ?_⟩
  rw [in_block hp hn ho, hc]
  split
  · rename_i hje
    rw [hje, Nat.add_sub_of_le hk, he]
  split
  · rfl
  exact (hx _ (by omega) (by omega)).symm

end ConductorDescent.DigitCheck
