module

public import ConductorDescent.SmallNorm.WaveVectors
public import ConductorDescent.SmallNorm.OddWaves

/-!
# Restricting the Gram matrix to a five-cycle

For a central involution take the sum and the difference of
opposite translates. If the involution has a nonzero coefficient,
the difference tests have diagonal one. Otherwise both tests have
diagonal two.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Wave

universe u

variable {k q n : ℕ} {G : Type u} [Group G] {A B L : G → ℂ}
  {I : Type u} [Fintype I] {e : G → I → ℂ} {g t : G}

/-- A generator of a five-cycle and a commuting involution. -/
structure Step (g t : G) : Prop where
  five : orderOf g = 5
  two : orderOf t = 2
  comm : Commute t g

theorem Step.square (r : Step g t) : Step (g ^ 2) t where
  five := by rw [orderOf_pow' g (by decide : 2 ≠ 0), r.five]; decide
  two := r.two
  comm := r.comm.pow_right _

theorem Step.inv (r : Step g t) : t⁻¹ = t := by
  apply inv_eq_of_mul_eq_one_right
  rw [← sq, ← r.two, pow_orderOf_eq_one]

theorem Step.fourth (r : Step g t) : (g ^ 2) ^ 2 = g⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_mul, ← pow_succ]
  exact (show g ^ 5 = 1 by rw [← r.five, pow_orderOf_eq_one])

theorem Step.reverse (r : Step g t) : g⁻¹ * t = (g * t)⁻¹ := by
  rw [mul_inv_rev, r.inv, r.comm.inv_right.eq]

private noncomputable def folded (e : G → I → ℂ) (t : G) (c : ℂ) (x : G) : I → ℂ :=
  e x + c • e (x * t)

private theorem shifted (r : Step g t) (f : Frame q n L e)
    {c : ℂ} (real : star c = c) (unit : c * c = 1) (x : G) :
    dotVec (folded e t c x) (folded e t c (x * g)) =
      (2 * q : ℂ) * (L g ^ n + c * L (g * t) ^ n) := by
  have ng : g ≠ 1 := fun a => by have h := r.five; simp [a] at h
  have nt : g * t ≠ 1 := by
    intro eq
    have same := eq_inv_of_mul_eq_one_left eq
    rw [r.inv] at same
    have bad := r.five
    rw [same, r.two] at bad
    contradiction
  have swap : x * g * t = x * t * g := by rw [mul_assoc, mul_assoc, r.comm.eq]
  have back : x * t * (g * t) = x * g := by
    rw [← mul_assoc, ← swap, mul_assoc (x * g), ← sq, ← r.two, pow_orderOf_eq_one, mul_one]
  simp only [folded, left_sum, right_sum, left_scaled, right_scaled, real]
  rw [f.shift _ _ ng, mul_assoc x g, f.shift _ _ nt, ← mul_assoc x g, swap, f.shift _ _ ng]
  have through := f.shift (x * t) (g * t) nt
  rw [back] at through
  rw [through, mul_add c, ← mul_assoc c c, unit]
  ring

private theorem diagonal (r : Step g t) (f : Frame q n L e)
    {c : ℂ} (real : star c = c) (unit : c * c = 1) (x : G) :
    dotVec (folded e t c x) (folded e t c x) =
      (2 * q : ℂ) * (2 + c * L t ^ n) := by
  have nt : t ≠ 1 := fun a => by have h := r.two; simp [a] at h
  have through := f.shift (x * t) t nt
  rw [mul_assoc, ← sq, ← r.two, pow_orderOf_eq_one, mul_one] at through
  simp only [folded, left_sum, right_sum, left_scaled, right_scaled, real]
  rw [f.diagonal, f.diagonal, f.shift _ _ nt, through, mul_add c, ← mul_assoc c c, unit]
  ring

private theorem chain (r : Step g t) (f : Frame q n L e) (pos : 0 < q)
    {c : ℂ} (real : star c = c) (unit : c * c = 1) {d : ℕ} (diag : 2 + c * L t ^ n = d) :
    Chain (folded e t c 1) (folded e t c g) (folded e t c (g ^ 2)) (folded e t c (g ^ 3))
      (2 * q) d (L g ^ n + c * L (g * t) ^ n) (L (g ^ 2) ^ n + c * L (g ^ 2 * t) ^ n) := by
  have phase := shifted r f real unit
  have second := shifted r.square f real unit
  have norm := diagonal r f real unit
  rw [diag] at norm
  have close : g ^ 3 * g ^ 2 = 1 := by
    rw [← pow_add, show 3 + 2 = 5 from rfl, ← r.five, pow_orderOf_eq_one]
  constructor
  · positivity
  · simpa using norm 1
  · simpa using norm g
  · simpa using norm (g ^ 2)
  · simpa using phase 1
  · simpa [sq] using phase g
  · rw [show g ^ 3 = g ^ 2 * g from pow_succ g 2]
    push_cast
    exact phase (g ^ 2)
  · simpa using second 1
  · simpa [← pow_succ'] using second g
  rw [flip]
  have last := second (g ^ 3)
  rw [close] at last
  rw [last, star_mul', star_mul', star_ofNat, star_natCast]
  push_cast
  rfl

variable [Fintype G]

theorem Source.tests (h : Source k q A B L) (r : Step g t) (zero : L t = 0) :
    Tests k (L g) (L (g * t)) (L (g ^ 2)) (L (g ^ 2 * t)) := by
  intro n cop
  obtain ⟨I, inst, e, f⟩ := h.frame cop
  constructor
  · simpa only [neg_one_mul, ← sub_eq_add_neg] using (chain r f h.prime.pos
      (c := -1) (by simp) (by simp) (d := 2) (by simp [zero, (h.npos cop).ne'])).bend
  simpa only [one_mul] using (chain r f h.prime.pos
    (c := 1) (by simp) (by simp) (d := 2) (by simp [zero, (h.npos cop).ne'])).bend

theorem Source.sharp (h : Source k q A B L) (r : Step g t) (one : L t = 1) :
    Sharp k (L g) (L (g * t)) (L (g ^ 2)) (L (g ^ 2 * t)) := by
  intro n cop
  obtain ⟨I, inst, e, f⟩ := h.frame cop
  simpa only [neg_one_mul, ← sub_eq_add_neg] using (chain r f h.prime.pos
    (c := -1) (by simp) (by simp) (d := 1) (by norm_num [one])).tight

end ConductorDescent.SmallNorm.Time.Ten.Wave
