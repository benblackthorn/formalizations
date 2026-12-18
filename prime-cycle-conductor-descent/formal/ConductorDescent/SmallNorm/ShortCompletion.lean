module

public import ConductorDescent.SmallNorm.SevenRows
public import ConductorDescent.SmallNorm.FifteenthFactor
import ConductorDescent.SmallNorm.IntegralSums
import ConductorDescent.SmallNorm.Nonzero
import ConductorDescent.SmallNorm.OddClassification
import ConductorDescent.SmallNorm.SingleTail
import ConductorDescent.Interval.Parameters

/-!
# Completing the companion with at most four letters

There is a four-term representative of either sign of the
fifteenth-root factor. Kronecker's theorem identifies the
quotient of two factors with a signed root, so a phase leaves
at most four prescribed terms to add in either alphabet.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary

universe u

variable {k : ℕ} {w u z : ℂ} {D : Multiset ℂ}

/-- The four letters realizing the fifteenth-root factor. -/
@[expose]
noncomputable def fifteenBag (u w : ℂ) : Multiset ℂ := {1, w ^ 2, u, u⁻¹}

theorem fifteen_sum (u : ℂ) (hw : IsPrimitiveRoot w 3) :
    (fifteenBag u w).sum = factor15 u w := by
  simp [fifteenBag, factor15]
  linear_combination third_relation hw

theorem fifteen_letters (dv : 15 ∣ k) (hu : IsPrimitiveRoot u 5) (hw : IsPrimitiveRoot w 3) :
    AllLetters k (fifteenBag u w) := by
  have x : u ∈ roots k := letter_of_dvd ((by decide : 5 ∣ 15).trans dv) hu.pow_eq_one
  have y : w ∈ roots k := letter_of_dvd ((by decide : 3 ∣ 15).trans dv) hw.pow_eq_one
  intro a ha
  simp [fifteenBag] at ha
  rcases ha with rfl | rfl | rfl | rfl
  exacts [one_pow _, letter_pow y, x, (invPhase ⟨_, x⟩).2]

theorem factor_negative (hu : IsPrimitiveRoot u 5) (hw : IsPrimitiveRoot w 3) :
    factor15 u w + factor15 (u ^ 2) (w ^ 2) = 0 := by
  have nz := hu.ne_zero (by decide)
  have inv : u⁻¹ = u ^ 4 := by
    symm
    apply (mul_eq_one_iff_eq_inv₀ nz).mp
    rw [← pow_succ, hu.pow_eq_one]
  have sq : (u ^ 2)⁻¹ = u ^ 3 := by
    symm
    apply (mul_eq_one_iff_eq_inv₀ (pow_ne_zero _ nz)).mp
    rw [← pow_add, hu.pow_eq_one]
  rw [factor15, factor15, inv, sq]
  linear_combination fifth_relation hu.pow_eq_one (hu.ne_one (by decide)) - third_relation hw

private theorem divide_factor (hu : IsPrimitiveRoot u 5) (hw : IsPrimitiveRoot w 3)
    (norm : z * star z = 2) (dv : z ∈ multiples 15 (factor15 u w)) :
    ∃ x ∈ roots 15, ∃ a b : ℂ, IsPrimitiveRoot a 5 ∧ IsPrimitiveRoot b 3 ∧
      x * z + (fifteenBag a b).sum = 0 := by
  obtain ⟨y, hy, rfl⟩ := multiple_iff.mp dv
  have unit : y * star y = 1 := by
    rw [star_mul', mul_mul_mul_comm, factor_two hu hw] at norm
    linear_combination norm / 2
  rcases signed_root (by decide : Odd 15) hy unit with pos | neg
  · have nz := letter_ne_zero (by decide : 15 ≠ 0) pos
    have sq := hw.pow_of_coprime 2 (by decide)
    refine ⟨y⁻¹, (invPhase ⟨_, pos⟩).2, _, _, hu.pow_of_coprime 2 (by decide), sq, ?_⟩
    rw [mul_comm (factor15 u w), inv_mul_cancel_left₀ nz, fifteen_sum _ sq, factor_negative hu hw]
  have nz := letter_ne_zero (by decide : 15 ≠ 0) neg
  refine ⟨(-y)⁻¹, (invPhase ⟨_, neg⟩).2, _, _, hu, hw, ?_⟩
  rw [fifteen_sum _ hw, mul_comm (factor15 u w), ← mul_assoc,
    show (-y)⁻¹ * y = -1 from by simpa using congrArg Neg.neg (inv_mul_cancel₀ nz)]
  ring

/-- Every integral fifteenth-root sum of squared modulus two can
be completed by four letters after a fifteenth-root phase. -/
theorem fifteen_completion (hz : z ∈ AddSubgroup.closure (roots 15)) (norm : z * star z = 2) :
    ∃ x ∈ roots 15, ∃ a b : ℂ, IsPrimitiveRoot a 5 ∧ IsPrimitiveRoot b 3 ∧
      x * z + (fifteenBag a b).sum = 0 := by
  have hu := root_primitive 5 (by decide)
  have hw := root_primitive 3 (by decide)
  rcases fifteen_factor hu hw hz norm with left | right
  · exact divide_factor hu hw norm left
  exact divide_factor hu (hw.pow_of_coprime 2 (by decide)) norm right

/-- The two types of short lists of marks. -/
@[expose]
def Marks (k : ℕ) (D : Multiset ℂ) : Prop :=
  (7 ∣ k ∧ ∃ S : Finset (Fin 7), SeventhPart S ∧ D = seventhBag S) ∨
  (15 ∣ k ∧ ∃ u w : ℂ, IsPrimitiveRoot u 5 ∧ IsPrimitiveRoot w 3 ∧ D = fifteenBag u w)

variable {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

theorem short_completion (ho : Odd k) (pair : (A, B) ∈ legendrePairs k G)
    (zero : rowSum A = 0) :
    ∃ a ∈ roots k, ∃ D, Marks k D ∧ rowSum (phase a B) + D.sum = 0 := by
  rcases companion ho pair zero with ⟨sd, a, ha, S, part, eq⟩ | ⟨dv, a, ha, span⟩
  · have opposite : SeventhPart Sᶜ := by
      obtain ⟨T, triple, shape, h | h⟩ := part
      · exact ⟨T, triple, shape, .inr (by rw [h])⟩
      exact ⟨T, triple, shape, .inl (by rw [h, compl_compl])⟩
    refine ⟨a, ha, _, .inl ⟨sd, _, opposite, rfl⟩, ?_⟩
    rw [eq]
    exact eq_neg_iff_add_eq_zero.mp (neg_eq_iff_eq_neg.mp (seventh_complement S).symm)
  have norm := (partner ho.pos (phase_second ho.pos pair ha) zero).2
  obtain ⟨x, hx, u, w, hu, hw, eq⟩ := fifteen_completion span norm
  refine ⟨x * a, Interval.root_mul (letter_of_dvd dv hx) ha, _,
    .inr ⟨dv, u, w, hu, hw, rfl⟩, ?_⟩
  rwa [rowSum_phase, mul_assoc, ← rowSum_phase]

end ConductorDescent.SmallNorm
