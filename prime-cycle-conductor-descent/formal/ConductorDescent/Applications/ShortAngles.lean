module

public import ConductorDescent.Applications.UnitAngles
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Simultaneous approximation on finitely many phases

Partition the circle into four quarter arcs, each with a single endpoint.
Two small powers land in the same arcs at every phase. Subtract their
arguments to obtain representatives strictly between minus and plus pi
over two. The representatives respect equal quotients.
-/

public section

namespace ConductorDescent

open Real

/-- Representatives of the arguments after raising every phase to power
`d`. The strict bound controls differences of representatives. -/
@[expose]
def ShortAngles (S : Finset ℂ) (d : ℕ) (h : ℂ → ℝ) : Prop :=
  h 1 = 0 ∧ ∀ z ∈ S, |h z| < π / 2 ∧ (‖z‖ = 1 → turn (h z) = z ^ d)

/-- Number the quarter arcs from minus pi to pi. -/
@[expose]
noncomputable def quarter (z : ℂ) : Fin 4 :=
  if z.arg ≤ -π / 2 then 0 else if z.arg ≤ 0 then 1 else if z.arg ≤ π / 2 then 2 else 3

private theorem same_quarter {x y : ℂ} (h : quarter x = quarter y) :
    |x.arg - y.arg| < π / 2 := by
  have hx := Complex.arg_mem_Ioc x
  have hy := Complex.arg_mem_Ioc y
  rw [abs_lt]
  unfold quarter at h
  split_ifs at h <;> try contradiction
  all_goals constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

private theorem collide (S : Finset ℂ) {r : ℕ} (hr : (S.erase 1).card ≤ r) :
    ∃ j k : ℕ, k < j ∧ j ≤ 4 ^ r ∧ ∀ z ∈ S, quarter (z ^ j) = quarter (z ^ k) := by
  let f (j : Fin (4 ^ r + 1)) (z : ↥(S.erase 1)) := quarter ((z : ℂ) ^ j.val)
  have hc : Fintype.card (↥(S.erase 1) → Fin 4) < Fintype.card (Fin (4 ^ r + 1)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Fintype.card_fin]
    exact Nat.lt_succ_of_le (Nat.pow_le_pow_right (by decide) hr)
  obtain ⟨j, k, hn, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  have hq (z : ℂ) (hz : z ∈ S) : quarter (z ^ j.val) = quarter (z ^ k.val) := by
    by_cases h : z = 1
    · rw [h, one_pow, one_pow]
    exact congrFun he ⟨z, Finset.mem_erase.mpr ⟨h, hz⟩⟩
  rcases lt_or_gt_of_ne hn with hj | hk
  · exact ⟨k.val, j.val, hj, Nat.le_of_lt_succ k.isLt, fun z hz => (hq z hz).symm⟩
  · exact ⟨j.val, k.val, hk, Nat.le_of_lt_succ j.isLt, hq⟩

/-- With at most `r` nonidentity phases, some power between one and
`4 ^ r` admits simultaneous small representatives. -/
theorem short_angles (S : Finset ℂ) {r : ℕ} (hr : (S.erase 1).card ≤ r) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 4 ^ r ∧ ∃ h : ℂ → ℝ, ShortAngles S d h := by
  obtain ⟨j, k, hkj, hj, he⟩ := collide S hr
  refine ⟨j - k, by omega, by omega, fun z => (z ^ j).arg - (z ^ k).arg, ?_, ?_⟩
  · simp only [one_pow, sub_self]
  intro z hz
  refine ⟨same_quarter (he z hz), fun hn => ?_⟩
  have hnz : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  rw [turn_sub, turn_arg (by rw [norm_pow, hn, one_pow]),
    turn_arg (by rw [norm_pow, hn, one_pow]), pow_sub₀ _ hnz hkj.le, div_eq_mul_inv]

variable {S : Finset ℂ} {d : ℕ} {h : ℂ → ℝ}

private theorem ShortAngles.sub_lt (ha : ShortAngles S d h)
    {z w : ℂ} (hz : z ∈ S) (hw : w ∈ S) : |h z - h w| < π := by
  have hs := add_lt_add (ha.2 z hz).1 (ha.2 w hw).1
  rw [add_halves] at hs
  exact lt_of_le_of_lt (abs_sub _ _) hs

/-- Equal quotients give equal real differences of the short representatives. -/
theorem ShortAngles.differences (ha : ShortAngles S d h) {x y z w : ℂ}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hw : w ∈ S)
    (nx : ‖x‖ = 1) (ny : ‖y‖ = 1) (nz : ‖z‖ = 1) (nw : ‖w‖ = 1)
    (he : x / y = z / w) : h x - h y = h z - h w := by
  apply turn_inj (ha.sub_lt hx hy) (ha.sub_lt hz hw)
  rw [turn_sub, turn_sub, (ha.2 _ hx).2 nx, (ha.2 _ hy).2 ny, (ha.2 _ hz).2 nz,
    (ha.2 _ hw).2 nw, ← div_pow, ← div_pow, he]

/-- Real lifts of the powered labels respecting equality of ratios.
Such lifts need not all lie within a quarter turn of zero. -/
structure CompatibleAngles (S : Finset ℂ) (d : ℕ) (h : ℂ → ℝ) : Prop where
  fixed : h 1 = 0
  recover : ∀ z ∈ S, ‖z‖ = 1 → turn (h z) = z ^ d
  differences : ∀ {x y z w : ℂ}, x ∈ S → y ∈ S → z ∈ S → w ∈ S →
    ‖x‖ = 1 → ‖y‖ = 1 → ‖z‖ = 1 → ‖w‖ = 1 →
    x / y = z / w → h x - h y = h z - h w

/-- Short representatives always give compatible lifts. -/
theorem ShortAngles.compatible (ha : ShortAngles S d h) : CompatibleAngles S d h :=
  ⟨ha.1, fun z hz => (ha.2 z hz).2, ha.differences⟩

end ConductorDescent
