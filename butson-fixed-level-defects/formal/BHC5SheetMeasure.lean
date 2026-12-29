module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.SetTheory.Cardinal.Finite

public section

/-! Finite reweighting for Corollary 5. the caller identifies
the actual compact lifts and supplies the indicated Haar identities for f
and the constant 1. No additivity on arbitrary functions is assumed. -/

noncomputable section
open scoped Classical
namespace Butson.SheetMeasure

variable {D P K : Type*} [Group D] [Group P] [Field K]

/-- Kernel of projection to the first factor, viewed inside the second group. -/
abbrev vertical (L : Subgroup (D × P)) : Subgroup P :=
  L.comap (MonoidHom.inr D P)

theorem vertical_iff {L : Subgroup (D × P)} {t : P} :
    t ∈ vertical L ↔ ((1 : D), t) ∈ L := by
  rw [vertical, Subgroup.mem_comap, MonoidHom.inr_apply]

theorem projected_iff {L : Subgroup (D × P)} (x : L) :
    (x.1.1, (1 : P)) ∈ L ↔ x.1.2 ∈ vertical L := by
  rw [vertical_iff]
  constructor
  · intro h
    have hx := L.mul_mem (L.inv_mem h) x.property
    change (x.1.1⁻¹ * x.1.1, (1 : P)⁻¹ * x.1.2) ∈ L at hx
    simpa using hx
  · intro h
    have hx := L.mul_mem x.property (L.inv_mem h)
    change (x.1.1 * (1 : D)⁻¹, x.1.2 * x.1.2⁻¹) ∈ L at hx
    simpa using hx

/-- Lift a function to one sheet and extend it by zero elsewhere. -/
@[expose] def part (L : Subgroup (D × P)) (z : D → K) (t : P) (x : L) : K :=
  if x.1.2 = t then z x.1.1 else 0

/-- Restrict to the base points over the identity and put zero off this set. -/
@[expose] def cut (L : Subgroup (D × P)) (z : D → K) (g : D) : K :=
  if (g, (1 : P)) ∈ L then z g else 0

theorem divisor [Finite P] {C G : Subgroup (D × P)} (sub : C ≤ G) {q : ℕ}
    (order : Nat.card P = q) :
    Nat.card (vertical C) ∣ Nat.card (vertical G) ∧
    Nat.card (vertical G) ∣ q ∧
    ∃ m : ℕ, 0 < m ∧ m ∣ q ∧
      Nat.card (vertical G) = Nat.card (vertical C) * m := by
  have le : vertical C ≤ vertical G := by
    intro t ht
    exact vertical_iff.mpr (sub (vertical_iff.mp ht))
  have d := Subgroup.card_dvd_of_le le
  have e : Nat.card (vertical G) ∣ q := by
    rw [← order]
    exact Subgroup.card_subgroup_dvd_card (vertical G)
  refine ⟨d, e, ?_⟩
  obtain ⟨m, hm⟩ := d
  refine ⟨m, Nat.pos_of_ne_zero ?_, dvd_trans ?_ e, hm⟩
  · intro zero
    have pos : 0 < Nat.card (vertical G) := Nat.card_pos
    rw [zero, mul_zero] at hm
    exact (Nat.ne_of_gt pos) hm
  · exact ⟨Nat.card (vertical C), hm.trans (mul_comm _ _)⟩

variable [Fintype P]

private theorem on_vertical (L : Subgroup (D × P)) (z : D → K) :
    (fun x : L => ∑ t : vertical L, part L z t.1 x) =
      (fun x : L => cut L z x.1.1) := by
  funext x
  unfold cut
  by_cases h : x.1.2 ∈ vertical L
  · let t : vertical L := ⟨x.1.2, h⟩
    rw [ite_eq_left ((projected_iff x).mpr h),
      Finset.sum_eq_single_of_mem t (Finset.mem_univ t)]
    · unfold part; exact ite_eq_left rfl
    · intro b _ hb
      unfold part
      apply ite_eq_right
      intro e
      exact hb (Subtype.ext e.symm)
  · rw [ite_eq_right (mt (projected_iff x).mp h)]
    apply Finset.sum_eq_zero
    intro t _
    unfold part
    apply ite_eq_right
    intro e
    exact h (e.symm ▸ t.property)

/-- μ integrates on the lifted subgroup. ν integrates on the projected group
using test functions on D. Only the two stated test functions are used. -/
structure Laws (L : Subgroup (D × P)) (f : D → K)
    (μ : (L → K) → K) (ν : (D → K) → K) : Prop where
  /-- The lifted average gives mass one to the whole group. -/
  normalized : μ (fun _ => 1) = 1
  /-- Sheet averages of the test function and of one are invariant under left translation. -/
  translate : ∀ (a : L) (t : P) (z : D → K), z = f ∨ z = (fun _ => 1) →
    μ (fun x => part L z t (a * x)) = μ (part L z t)
  /-- The base average on the identity sheet agrees with its pullback to the lift. -/
  push : ∀ z : D → K, z = f ∨ z = (fun _ => 1) →
    ν (cut L z) = μ (fun x => cut L z x.1.1)
  /-- The average distributes over the finite sum of sheets indexed by the kernel. -/
  byKernel : ∀ z : D → K, z = f ∨ z = (fun _ => 1) →
    μ (fun x => ∑ t : vertical L, part L z t.1 x) = ∑ t : vertical L, μ (part L z t.1)
  /-- The average distributes over all sheet indicators. -/
  full : μ (fun x => ∑ t : P, part L (fun _ => 1) t x) =
    ∑ t : P, μ (part L (fun _ => 1) t)

variable {L : Subgroup (D × P)} {f : D → K} {μ : (L → K) → K} {ν : (D → K) → K}

private theorem translate_to_one (h : Laws L f μ ν) (z : D → K) (hz : z = f ∨ z = (fun _ => 1))
    (g : D) (t : P) (ht : (g, t) ∈ L) (fixed : ∀ y, z (g * y) = z y) :
    μ (part L z t) = μ (part L z 1) := by
  rw [← h.translate ⟨(g, t), ht⟩ t z hz]
  apply congrArg μ
  funext x
  change (if t * x.1.2 = t then z (g * x.1.1) else 0) =
    (if x.1.2 = 1 then z x.1.1 else 0)
  have e : t * x.1.2 = t ↔ x.1.2 = 1 := by
    constructor
    · intro he
      exact mul_left_cancel (he.trans (mul_one t).symm)
    · intro he
      rw [he, mul_one]
  simp only [e, fixed]

theorem Laws.local_weight (h : Laws L f μ ν) (z : D → K) (hz : z = f ∨ z = (fun _ => 1)) :
    ν (cut L z) = (Nat.card (vertical L) : K) * μ (part L z 1) := by
  have same (t : vertical L) : μ (part L z t.1) = μ (part L z 1) :=
    translate_to_one h z hz 1 t.1 (vertical_iff.mp t.property) (fun y => by rw [one_mul])
  rw [h.push z hz, ← on_vertical L z, h.byKernel z hz]
  simp only [same, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

end Butson.SheetMeasure
end
