module

public import ConductorDescent.Interval.SevenAntipodes
import ConductorDescent.Interval.TriangleChain

/-!
# The two complete sets of directions cannot coexist

The bound on all the cubes at all lags can be taken inverse-closed.
It cannot contain all fifth roots and all seventh roots at once.
-/

public section

namespace ConductorDescent.Interval.Triangles

open Boundary Finset

open scoped Classical

universe w

variable {G : Type w} [Group G] [Fintype G]
variable {k : ℕ} {P : (G → ℂ) × (G → ℂ)}

/-- The common restrictions on the cubes of the pooled products. -/
@[expose]
def Restricted (S : Finset ℂ) : Prop :=
  S.card ≤ 13 ∧ (∀ z ∈ S, z⁻¹ ∈ S) ∧ 1 ∈ S ∧
    (∀ z ∈ S, ∀ p : ℕ, z ^ p = (z ^ p)⁻¹ → z ^ p = 1) ∧
    ¬ (Full 5 S ∧ Full 7 S)

omit [Group G] [Fintype G] in
private theorem label_row {n : ℕ} {A : G → ℂ} {a b : ℂ}
    (lab : MarkedLabels A a b) (ha : a ^ n = 1) (hb : b ^ n = 1) : IsRow (3 * n) A := by
  intro x
  change A x ^ (3 * n) = 1
  rw [pow_mul]
  rcases lab.1 x with eq | eq | eq <;> rw [eq] <;> first | exact ha | exact hb | exact one_pow _

theorem restricted_support (ko : Odd k) (dv : 3 ∣ k) (n : Fintype.card G = 8)
    (hp : P ∈ normalizedPairs k G) :
    ∃ S, Restricted S ∧ ∀ t, ∀ z ∈ rowBag (correctedList P.1 P.2 t), z ^ 3 ∈ S := by
  obtain ⟨a, b, ha, hb, lt⟩ := two_labels ko dv n hp.1.1 hp.2.1
  obtain ⟨c, d, hc, hd, rt⟩ := two_labels ko dv n hp.1.2.1 hp.2.2
  obtain ⟨size, inv, all⟩ := bounded ko.pos.ne' (P := P) hp.1.1 hp.1.2.1 lt.1 rt.1
  refine ⟨_, ⟨size, inv, mem_insert_self _ _, ?_, ?_⟩, all⟩
  · intro z hz p eq
    have h : z ∈ roots k := by
      simp only [mem_insert, mem_union] at hz
      rcases hz with rfl | l | r
      · exact one_pow k
      · exact power_ratios ha hb z l
      · exact power_ratios hc hd z r
    have letter : z ^ p ∈ roots k := letter_pow h
    by_contra ne
    exact no_square ko letter ne ((pow_two _).trans
      ((congrArg (z ^ p * ·) eq).trans (mul_inv_cancel₀ (letter_ne_zero ko.pos.ne' letter))))
  · rintro ⟨five, seven⟩
    have na := letter_ne_zero ko.pos.ne' ha
    have nb := letter_ne_zero ko.pos.ne' hb
    have nc := letter_ne_zero ko.pos.ne' hc
    have nd := letter_ne_zero ko.pos.ne' hd
    rcases separate_labels na nb nc nd five seven with
      ⟨a7, b7, c5, d5, six⟩ | ⟨c7, d7, a5, b5, six⟩
    · exact marked_impossible n (label_row lt a7 b7) (label_row rt c5 d5) hp.1.2.2
        a7 b7 lt (mark_sources na nb six)
    · exact marked_impossible n (label_row rt c7 d7) (label_row lt a5 b5)
        (fun t ne => (add_comm _ _).trans (hp.1.2.2 t ne)) c7 d7 rt (mark_sources nc nd six)

end ConductorDescent.Interval.Triangles
