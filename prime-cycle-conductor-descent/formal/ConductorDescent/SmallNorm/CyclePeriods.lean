module

public import ConductorDescent.Boundary.Shortage

/-!
# Eliminating periods by taking ratios

The functions from ℂ to G form a group under pointwise multiplication.
Taking a ratio at two translates keeps every period and eliminates
the functions having that translation as a period.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary

universe u

variable {G : Type u} [CommGroup G] {P Q : ℕ → Prop} {f : ℂ → G} {p : ℕ}

/-- Multiplicative combinations of functions constant on translates
of the specified root groups. -/
@[expose]
def periodGroup (G : Type u) [CommGroup G] (P : ℕ → Prop) : Subgroup (ℂ → G) :=
  Subgroup.closure {g | ∃ p, P p ∧ ∀ z : ℂ, ∀ x ∈ roots p, g z = g (z * x)}

theorem period_mem (ok : P p) (fixed : ∀ z : ℂ, ∀ x ∈ roots p, f z = f (z * x)) :
    f ∈ periodGroup G P := Subgroup.subset_closure ⟨p, ok, fixed⟩

/-- Testing against a single translation. -/
@[expose]
noncomputable def difference (x : ℂ) : (ℂ → G) →* (ℂ → G) :=
  MonoidHom.mk' (fun g z => g z / g (z * x)) (by
    intro f g
    ext z
    exact (div_mul_div_comm _ _ _ _).symm)

theorem difference_apply (x z : ℂ) (f : ℂ → G) :
    difference x f z = f z / f (z * x) := rfl

theorem difference_mem (h : f ∈ periodGroup G P) {x : ℂ} (hx : x ∈ roots p)
    (rest : ∀ i, P i → i ≠ p → Q i) : difference x f ∈ periodGroup G Q := by
  suffices periodGroup G P ≤ (periodGroup G Q).comap (difference x) from this h
  apply (Subgroup.closure_le _).mpr
  rintro g ⟨i, good, fixed⟩
  rw [SetLike.mem_coe, Subgroup.mem_comap]
  by_cases same : i = p
  · subst i
    have eq : difference x g = 1 := by
      funext z
      exact div_eq_one.mpr (fixed z x hx)
    rw [eq]
    exact Subgroup.one_mem _
  apply period_mem (rest _ good same)
  intro z u hu
  rw [difference_apply, difference_apply, mul_right_comm z u x, ← fixed _ u hu, ← fixed _ u hu]

theorem single_period (h : f ∈ periodGroup G P) (only : ∀ i, P i → i = p)
    (z : ℂ) {x : ℂ} (hx : x ∈ roots p) : f z = f (z * x) := by
  unfold periodGroup at h
  induction h using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨i, good, fixed⟩ := hg
    exact fixed z x ((only _ good).symm ▸ hx)
  | one => rfl
  | mul g l _ _ a b => exact congrArg₂ (· * ·) a b
  | inv g _ a => exact congrArg Inv.inv a

theorem rectangle_period (h : f ∈ periodGroup G (fun i => i = 5 ∨ i = 7))
    {v : ℂ} (hv : v ∈ roots 5) {d e : ℂ} (hd : d ∈ roots 7) (he : e ∈ roots 7)
    (w : ℂ) : difference v f (d / w) = difference v f (e / w) := by
  have down := difference_mem h hv (Q := (· = 7)) fun _ ok ne => ok.resolve_left ne
  have shift : e / d ∈ roots 7 := by
    change (e / d) ^ 7 = 1
    rw [div_pow, show e ^ 7 = 1 from he, show d ^ 7 = 1 from hd, one_div, inv_one]
  have nz := letter_ne_zero (by decide : 7 ≠ 0) hd
  have eq := single_period down (fun _ h => h) (d / w) shift
  rw [div_mul_div_comm, mul_comm w d, mul_div_mul_left _ _ nz] at eq
  exact eq

end ConductorDescent.SmallNorm
