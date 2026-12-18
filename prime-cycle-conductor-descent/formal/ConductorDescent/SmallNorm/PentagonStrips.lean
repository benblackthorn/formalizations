module

public import ConductorDescent.SmallNorm.PositionBlocks
public import ConductorDescent.SmallNorm.SevenFrame
import ConductorDescent.Interval.PowerImages

/-!
# Reading one site per pentagon

Inside a pentagon all fifth powers agree. At a fixed seventh
power at most one letter remains. The ratio from comparing two
such sites is raised to the membership indicator at the chosen
seventh-root label.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval

universe u

variable {G : Type u} [CommGroup G] {B : G → ℂ} {X : Multiset G} {D : Multiset ℂ}
  {w v d a y : ℂ}

theorem weighted_miss {m : ℕ} (legal : AllLetters m D) (nw : w ≠ 0)
    (hd : d ∈ roots m) (nd : d ≠ 0) (miss : ∀ x ∈ X.map B, x ^ m ≠ w ^ m) :
    weighted B D X (d / w) = 1 := by
  apply weighted_empty
  intro i hi hit
  have h := target_label legal (div_ne_zero nd nw) _ hit
  rw [div_pow, show d ^ m = 1 from hd, one_div, inv_inv] at h
  exact miss _ (Multiset.mem_map_of_mem B hi) h

theorem profile_miss (legal : AllLetters 7 D) (nw : w ≠ 0) (nv : v ≠ 0)
    (hd : d ∈ roots 7) (miss : ∀ x ∈ X.map B,
      x ^ 7 ≠ w ^ 7 ∧ x ^ 7 ≠ v ^ 7 ∧ x ^ 7 ≠ (v⁻¹) ^ 7 ∧ x ^ 7 ≠ (w⁻¹) ^ 7) :
    profile B D X w v d = 1 := by
  have nd := letter_ne_zero (by decide : 7 ≠ 0) hd
  have hi : d⁻¹ ∈ roots 7 := (invPhase ⟨d, hd⟩).2
  rw [profile, strip, strip, weighted_miss legal nw hd nd (fun x h => (miss x h).1),
    weighted_miss legal nv hd nd (fun x h => (miss x h).2.1),
    weighted_miss legal (inv_ne_zero nv) hi (inv_ne_zero nd) (fun x h => (miss x h).2.2.1),
    weighted_miss legal (inv_ne_zero nw) hi (inv_ne_zero nd) (fun x h => (miss x h).2.2.2),
    div_one, mul_one]

theorem weighted_site (legal : AllLetters 7 D) (nw : w ≠ 0)
    (part : PartialBlock 5 a (X.map B)) (hit : w * y ∈ X.map B) (hy : y ∈ roots 7) :
    ∃ i ∈ X, B i = w * y ∧
      ∀ d ∈ roots 7, weighted B D X (d / w) = i ^ D.count (d * y) := by
  classical
  obtain ⟨i, hi, eq⟩ := Multiset.mem_map.mp hit
  refine ⟨i, hi, eq, fun d hd => ?_⟩
  let R := X.erase i
  have form : X = i ::ₘ R := (Multiset.cons_erase hi).symm
  rw [form, Multiset.map_cons] at part
  have out : ∀ x ∈ R.map B, x ^ 7 ≠ w ^ 7 := by
    intro x hx same
    have left := part.2 _ (Multiset.mem_cons_self _ _)
    have right := part.2 _ (Multiset.mem_cons_of_mem hx)
    have fifth := right.trans left.symm
    have seventh : x ^ 7 = B i ^ 7 := by
      rw [eq, mul_pow, show y ^ 7 = 1 from hy, mul_one, same]
    exact (Multiset.nodup_cons.mp part.1).1
      ((equal_powers (by decide : Nat.Coprime 5 7) (by decide) fifth seventh) ▸ hx)
  have empty := weighted_miss legal nw hd (letter_ne_zero (by decide : 7 ≠ 0) hd) out
  rw [form, weighted, Multiset.map_cons, Multiset.prod_cons, eq,
    ← mul_assoc, div_mul_cancel₀ _ nw]
  exact mul_eq_left.mpr empty

theorem read_strip (legal : AllLetters 7 D) (nw : w ≠ 0) (nv : v ≠ 0) (ne : w ≠ v)
    (part : PartialBlock 5 a (X.map B)) (hy : y ∈ roots 7) (hw : w * y ∈ X.map B)
    (hv : v * y ∈ X.map B) :
    ∃ t : G, t ≠ 1 ∧ ∀ d ∈ roots 7, strip B D X w v d = t ^ D.count (d * y) := by
  obtain ⟨i, _, hi, first⟩ := weighted_site legal nw part hw hy
  obtain ⟨j, _, hj, second⟩ := weighted_site legal nv part hv hy
  refine ⟨i / j, ?_, fun d hd => ?_⟩
  · intro one
    have eq := div_eq_one.mp one
    exact ne (mul_right_cancel₀ (letter_ne_zero (by decide : 7 ≠ 0) hy)
      (hi.symm.trans ((congrArg B eq).trans hj)))
  rw [strip, first d hd, second d hd, div_pow]

theorem strip_miss (legal : AllLetters 7 D) (nw : w ≠ 0) (nv : v ≠ 0)
    (same : w ^ 35 = v ^ 35) (part : PartialBlock 5 a (X.map B))
    (miss : a ^ 35 ≠ w ^ 35) (hd : d ∈ roots 7) : strip B D X w v d = 1 := by
  have letters : AllLetters 35 D := fun x hx => letter_of_dvd (by decide) (legal x hx)
  have get (x) (hx : x ∈ X.map B) : x ^ 35 = a ^ 35 := by
    change x ^ (5 * 7) = a ^ (5 * 7)
    rw [pow_mul, pow_mul, part.2 x hx]
  have root : d ∈ roots 35 := letter_of_dvd (by decide) hd
  have nd := letter_ne_zero (by decide : 7 ≠ 0) hd
  rw [strip, weighted_miss letters nw root nd (fun x h => by rw [get _ h]; exact miss),
    weighted_miss letters nv root nd (fun x h => by rw [get _ h, ← same]; exact miss), div_one]

end ConductorDescent.SmallNorm
