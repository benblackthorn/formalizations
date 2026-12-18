module

public import ConductorDescent.Interval.TriangleRows
public import ConductorDescent.Statements.Cycles
import ConductorDescent.Boundary.Splitting

/-!
# The thirteen possible cubes

The three phase cubes on one row give at most six directed ratios
besides one. The union for the two rows is closed under inversion.
This bound applies simultaneously to every lag and to the corrections.
-/

public section

namespace ConductorDescent.Interval.Triangles

open Boundary

universe w

variable {G : Type w} [Group G] [Fintype G]
variable {k : ℕ} {A : G → ℂ}

/-- The six directed ratios among positions labelled `1`, `a` and `b`,
with duplicates removed. -/
@[expose]
noncomputable def ratios (a b : ℂ) : Finset ℂ :=
  {a, a⁻¹, b, b⁻¹, a / b, b / a}

theorem ratios_size (a b : ℂ) : (ratios a b).card ≤ 6 := by
  unfold ratios
  iterate 5 apply (Finset.card_insert_le _ _).trans; apply Nat.succ_le_succ
  exact (Finset.card_singleton _).le

theorem ratios_inv {a b z : ℂ} (hit : z ∈ ratios a b) : z⁻¹ ∈ ratios a b := by
  simp only [ratios, Finset.mem_insert, Finset.mem_singleton] at hit ⊢
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

omit [Group G] in
theorem row_labels (ko : Odd k) (dv : 3 ∣ k) (n : Fintype.card G = 8)
    (ha : IsRow k A) (sa : rowSum A = -1) :
    ∃ a b : ℂ, ∀ x, A x ^ 3 = 1 ∨ A x ^ 3 = a ∨ A x ^ 3 = b := by
  obtain ⟨a, b, eq⟩ := inventory ko dv n ha sa
  refine ⟨a ^ 3, b ^ 3, fun x => ?_⟩
  have hit : A x ∈ rowBag A := Multiset.mem_map_of_mem _ (Finset.mem_univ_val x)
  rw [eq, Multiset.mem_cons, Multiset.mem_cons, Multiset.mem_add] at hit
  rcases hit with l | m | n | r
  · exact .inl ((congrArg (· ^ 3) l).trans (root_primitive 3 (by decide)).pow_eq_one)
  · left
    rw [m, pow_right_comm, (root_primitive 3 (by decide)).pow_eq_one, one_pow]
  · exact .inr (.inl (cycle_power (by decide) n))
  · exact .inr (.inr (cycle_power (by decide) r))

omit [Group G] [Fintype G] in
private theorem ratio_or_one (hk : k ≠ 0) (ha : IsRow k A)
    {a b : ℂ} (lab : ∀ x, A x ^ 3 = 1 ∨ A x ^ 3 = a ∨ A x ^ 3 = b)
    (x y : G) :
    (A x * star (A y)) ^ 3 = 1 ∨ (A x * star (A y)) ^ 3 ∈ ratios a b := by
  have nz := pow_ne_zero 3 (letter_ne_zero hk (ha y))
  rw [star_eq_inv hk (ha y), ← div_eq_mul_inv, div_pow]
  rcases lab y with hy | hy | hy <;> rw [hy] at nz ⊢ <;>
    rcases lab x with hx | hx | hx <;> rw [hx] <;> simp [ratios, nz]

/-- An inverse-closed bound on the cubes of a list. -/
@[expose]
def Support (X : Multiset ℂ) : Prop :=
  ∃ S : Finset ℂ, S.card ≤ 13 ∧ (∀ z ∈ S, z⁻¹ ∈ S) ∧ ∀ z ∈ X, z ^ 3 ∈ S

/-- The same bound works for prescribed labels and all lags. -/
theorem bounded (hk : k ≠ 0) {P : (G → ℂ) × (G → ℂ)} (ha : IsRow k P.1) (hb : IsRow k P.2)
    {a b c d : ℂ} (lt : ∀ x, P.1 x ^ 3 = 1 ∨ P.1 x ^ 3 = a ∨ P.1 x ^ 3 = b)
    (rt : ∀ x, P.2 x ^ 3 = 1 ∨ P.2 x ^ 3 = c ∨ P.2 x ^ 3 = d) :
    let S := insert 1 (ratios a b ∪ ratios c d)
    S.card ≤ 13 ∧ (∀ z ∈ S, z⁻¹ ∈ S) ∧
      ∀ t, ∀ z ∈ rowBag (correctedList P.1 P.2 t), z ^ 3 ∈ S := by
  refine ⟨?_, ?_, ?_⟩
  · refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (ratios_size _ _) (ratios_size _ _))
  · intro z hit
    rw [Finset.mem_insert, Finset.mem_union] at hit ⊢
    rcases hit with rfl | h | h
    · exact .inl inv_one
    · exact .inr (.inl (ratios_inv h))
    · exact .inr (.inr (ratios_inv h))
  · intro t z hit
    rw [Finset.mem_insert, Finset.mem_union]
    obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hit
    rcases x with (_ | x) | (_ | x)
    · exact .inl (one_pow _)
    · exact (ratio_or_one hk ha lt x (x * t)).imp id Or.inl
    · exact .inl (one_pow _)
    · exact (ratio_or_one hk hb rt x (x * t)).imp id Or.inr

theorem support (ko : Odd k) (dv : 3 ∣ k) (n : Fintype.card G = 8) {P : (G → ℂ) × (G → ℂ)}
    (hp : P ∈ normalizedPairs k G) (t : G) :
    Support (rowBag (correctedList P.1 P.2 t)) := by
  obtain ⟨a, b, lt⟩ := row_labels ko dv n hp.1.1 hp.2.1
  obtain ⟨c, d, rt⟩ := row_labels ko dv n hp.1.2.1 hp.2.2
  obtain ⟨size, inv, all⟩ := bounded ko.pos.ne' (P := P) hp.1.1 hp.1.2.1 lt rt
  exact ⟨_, size, inv, all t⟩

end ConductorDescent.Interval.Triangles
