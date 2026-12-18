module

public import ConductorDescent.Boundary.Roots
import ConductorDescent.Interval.Alphabet

/-!
# Splitting an integral sum at a prime factor

For `k = r m`, take a multiplier `η` whose `m`th power generates the
`r`th roots. The powers of `η` represent the cosets of the `m`th roots.
A power automorphism fixing these smaller roots leaves every coefficient fixed.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

variable {r m : ℕ}

/-- Recombine the slice sums using a prescribed multiplier. -/
@[expose]
noncomputable def wave (c : Fin r → ℂ) (η : ℂ) : ℂ := ∑ i, c i * η ^ i.val

/-- Group a signed sum by the cosets of the smaller alphabet. -/
theorem expand_slices (hr : 0 < r) (hm : 0 < m) {η : ℂ} (hη : IsPrimitiveRoot (η ^ m) r)
    {z : ℂ} (hz : z ∈ AddSubgroup.closure (roots (r * m))) :
    ∃ c : Fin r → ℂ, (∀ i, c i ∈ AddSubgroup.closure (roots m)) ∧ wave c η = z := by
  have : NeZero r := ⟨hr.ne'⟩
  induction hz using AddSubgroup.closure_induction with
  | mem a ha =>
    have power : (a ^ m) ^ r = 1 := by rw [← pow_mul, mul_comm]; exact ha
    obtain ⟨j, hj, eq⟩ := hη.eq_pow_of_pow_eq_one power
    let u : Fin r := ⟨j, hj⟩
    have hn : η ^ j ≠ 0 := by
      intro h
      have f : (η ^ m) ^ j ≠ 0 := pow_ne_zero j (hη.ne_zero hr.ne')
      rw [pow_right_comm, h] at f
      exact f (zero_pow hm.ne')
    have lower : a / η ^ j ∈ roots m := by
      change (a / η ^ j) ^ m = 1
      rw [div_pow, pow_right_comm η, ← eq, div_self (pow_ne_zero _ (hη.ne_zero hr.ne'))]
    refine ⟨fun i => if i = u then a / η ^ j else 0, ?_, ?_⟩
    · intro i
      dsimp only
      split
      · exact AddSubgroup.subset_closure lower
      exact zero_mem _
    simp [wave, ite_mul, u, hn]
  | zero => exact ⟨fun _ => 0, fun _ => zero_mem _, by simp [wave]⟩
  | add a b _ _ ia ib =>
    obtain ⟨c, hc, ec⟩ := ia
    obtain ⟨d, hd, ed⟩ := ib
    exact ⟨fun i => c i + d i, fun i => add_mem (hc i) (hd i),
      by simp only [← ec, ← ed, wave, add_mul, sum_add_distrib]⟩
  | neg a _ ia =>
    obtain ⟨c, hc, ec⟩ := ia
    exact ⟨fun i => -c i, fun i => neg_mem (hc i),
      by simp only [← ec, wave, neg_mul, sum_neg_distrib]⟩

private theorem fixed_lower {u : ℕ} (fixed : u ≡ 1 [MOD m])
    {σ : Subfield.closure (roots (r * m)) ≃+* Subfield.closure (roots (r * m))}
    (act : ∀ a : Subfield.closure (roots (r * m)),
      (a : ℂ) ∈ roots (r * m) → (σ a : ℂ) = (a : ℂ) ^ u)
    {z : ℂ} (hz : z ∈ AddSubgroup.closure (roots m)) :
    ∃ x : Subfield.closure (roots (r * m)), (x : ℂ) = z ∧ σ x = x := by
  induction hz using AddSubgroup.closure_induction with
  | mem a ha =>
    have h := letter_of_dvd (Nat.dvd_mul_left m r) ha
    refine ⟨⟨a, Subfield.subset_closure h⟩, rfl, Subtype.ext ?_⟩
    exact (act _ h).trans ((pow_eq_pow_of_modEq fixed ha).trans (pow_one a))
  | zero => exact ⟨0, rfl, map_zero σ⟩
  | add a b _ _ ia ib =>
    obtain ⟨x, hx, ex⟩ := ia
    obtain ⟨y, hy, ey⟩ := ib
    exact ⟨x + y, by rw [← hx, ← hy]; rfl, by rw [map_add, ex, ey]⟩
  | neg a _ ia =>
    obtain ⟨x, hx, ex⟩ := ia
    exact ⟨-x, by rw [← hx]; rfl, by rw [map_neg, ex]⟩

private theorem move_wave {u : ℕ} (fixed : u ≡ 1 [MOD m])
    {σ : Subfield.closure (roots (r * m)) ≃+* Subfield.closure (roots (r * m))}
    (act : ∀ a : Subfield.closure (roots (r * m)),
      (a : ℂ) ∈ roots (r * m) → (σ a : ℂ) = (a : ℂ) ^ u)
    {c : Fin r → ℂ} (hc : ∀ i, c i ∈ AddSubgroup.closure (roots m))
    {η : ℂ} (hη : η ∈ roots (r * m)) :
    ∃ w : Subfield.closure (roots (r * m)),
      (w : ℂ) = wave c η ∧ (σ w : ℂ) = wave c (η ^ u) := by
  choose x hx ex using fun i => fixed_lower fixed act (hc i)
  let y : Subfield.closure (roots (r * m)) := ⟨η, Subfield.subset_closure hη⟩
  have ey : (σ y : ℂ) = η ^ u := act y hη
  refine ⟨∑ i, x i * y ^ i.val, ?_, ?_⟩
  · simp [wave, hx, y]
  simp [wave, ex, hx, ey]

/-- A unit power fixing the smaller alphabet preserves the squared modulus two
identity with the new multiplier. -/
theorem move_two (hk : 0 < r * m)
    {c : Fin r → ℂ} (hc : ∀ i, c i ∈ AddSubgroup.closure (roots m))
    {η : ℂ} (hη : η ∈ roots (r * m)) (two : wave c η * star (wave c η) = 2)
    {u : ℕ} (cop : u.Coprime (r * m)) (fixed : u ≡ 1 [MOD m]) :
    wave c (η ^ u) * star (wave c (η ^ u)) = 2 := by
  obtain ⟨σ, _, _, act⟩ := alphabet_powers _ u hk cop
  obtain ⟨x, hx, ex⟩ := move_wave fixed act hc hη
  have stable {z : ℂ} (hz : z ∈ AddSubgroup.closure (roots m)) :
      star z ∈ AddSubgroup.closure (roots m) := by
    induction hz using AddSubgroup.closure_induction with
    | mem a ha =>
      apply AddSubgroup.subset_closure
      change star a ^ m = 1
      rw [← star_pow, ha, star_one]
    | zero => simp
    | add a b _ _ ia ib => rw [star_add]; exact add_mem ia ib
    | neg a _ ia => rw [star_neg]; exact neg_mem ia
  have hs : star η ∈ roots (r * m) := by
    change star η ^ (r * m) = 1
    rw [← star_pow, hη, star_one]
  obtain ⟨y, hy, ey⟩ := move_wave fixed act (fun i => stable (hc i)) hs
  have eq (a : ℂ) : wave (fun i => star (c i)) (star a) = star (wave c a) := by
    simp only [wave, star_sum, star_mul', star_pow]
  rw [eq] at hy
  rw [← star_pow, eq] at ey
  let f := (Subfield.closure (roots (r * m))).subtype
  have prod : x * y = 2 := by
    apply f.injective
    rw [map_mul, map_ofNat]
    exact (congrArg₂ (· * ·) hx hy).trans two
  rw [← ey, ← ex]
  change f (σ x) * f (σ y) = 2
  rw [← map_mul, ← map_mul, prod, map_ofNat, map_ofNat]

end ConductorDescent.SmallNorm
