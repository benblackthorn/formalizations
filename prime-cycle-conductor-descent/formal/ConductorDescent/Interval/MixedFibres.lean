module

public import ConductorDescent.Interval.MixedRows
import ConductorDescent.Interval.PrimeInventory
import ConductorDescent.Boundary.Roots

/-!
# Conductors and projection fibres of the mixed class

Every ratio occurs in each row. Projection leaves both placements
unchanged and removes the common choice of exchange and power.
-/

public section

namespace ConductorDescent.Interval.Mixed

open Boundary

variable {k : ℕ} {ξ : ℂ}

private theorem base_ratios (h : IsPrimitiveRoot ξ 15) (b : Bool) (j : Fin 4)
    {z : ℂ} (hz : z ∈ roots 15) :
    ∃ x y, base ξ b j x = z * base ξ b j y := by
  obtain ⟨s, hs, rfl⟩ := h.eq_pow_of_pow_eq_one hz
  obtain ⟨x, y, eq⟩ := code_differences b j ⟨s, hs⟩
  refine ⟨Multiplicative.ofAdd x, Multiplicative.ofAdd y, ?_⟩
  change ξ ^ (code b j x).val = ξ ^ s * ξ ^ (code b j y).val
  rw [eq, Fin.val_add, ← pow_add]
  exact pow_eq_pow_of_modEq (Nat.mod_modEq _ 15) h.pow_eq_one

private theorem placed_ratios (h : IsPrimitiveRoot ξ 15) (b : Bool) (j : Fin 4)
    (i : Placement) {z : ℂ} (hz : z ∈ roots 15) :
    ∃ x y, place i (base ξ b j) x = z * place i (base ξ b j) y := by
  let t : CyclicTime 8 := Multiplicative.ofAdd i.2
  cases e : i.1
  · obtain ⟨x, y, eq⟩ := base_ratios h b j hz
    exact ⟨x * t⁻¹, y * t⁻¹, by simpa [place, e, t] using eq⟩
  · have conj : star z ∈ roots 15 := by
      change star z ^ 15 = 1
      rw [← star_pow, hz, star_one]
    obtain ⟨x, y, eq⟩ := base_ratios h b j conj
    exact ⟨x⁻¹ * t⁻¹, y⁻¹ * t⁻¹, by simpa [place, e, t, adjoint] using congrArg star eq⟩

private theorem placed_conductor (h : IsPrimitiveRoot ξ 15) (b : Bool) (j : Fin 4)
    (i : Placement) : rowConductor (place i (base ξ b j)) = 15 := by
  have letters : IsRow 15 (place i (base ξ b j)) := by
    intro x
    rw [placed_value h]
    exact letter_pow h.pow_eq_one
  have full : rootsOfUnity 15 ℂ ≤ ratioGroup (place i (base ξ b j)) := by
    intro z hz
    obtain ⟨x, y, eq⟩ := placed_ratios h b j i ((mem_rootsOfUnity' 15 z).mp hz)
    have ne := letter_ne_zero (by decide : 15 ≠ 0) (letters y)
    exact Subgroup.subset_closure ⟨x, y, ne, ((div_eq_iff ne).mpr eq).symm⟩
  rw [rowConductor, le_antisymm (ratios_le_roots letters) full, Complex.card_rootsOfUnity]

/-- Both original row conductors are exactly fifteen throughout the orbit. -/
theorem conductors (h : IsPrimitiveRoot ξ 15) (P : CyclicPair 8) (hp : P ∈ orbit ξ) :
    rowConductor P.1 = 15 ∧ rowConductor P.2 = 15 := by
  obtain ⟨⟨⟨b, j⟩, u, v⟩, rfl⟩ := hp
  exact ⟨placed_conductor h b j u, placed_conductor h (!b) j v⟩

/-- The list has precisely 2048 ordered pairs. -/
theorem orbit_size (h : IsPrimitiveRoot ξ 15) : (orbit ξ).encard = 2048 := by
  rw [orbit, (pair_injective h).encard_range, ENat.card_eq_coe_fintype_card]
  norm_num [Lift, Positions, Placement]

/-- The image is the entire larger ternary class. -/
theorem projection_image (h : IsPrimitiveRoot ξ 15) (hk : 0 < k) (dv : 15 ∣ k) :
    projectAtEight k '' orbit ξ = Ternary.large (ξ ^ 5) := by
  ext P
  constructor
  · rintro ⟨_, ⟨⟨u, v⟩, rfl⟩, rfl⟩
    exact ⟨v, (project_pair h hk dv u v).symm⟩
  · rintro ⟨v, rfl⟩
    exact ⟨_, ⟨((false, 0), v), rfl⟩, project_pair h hk dv _ _⟩

/-- Each projected pair in that class has eight mixed lifts in this orbit. -/
theorem orbit_fibre (h : IsPrimitiveRoot ξ 15) (hk : 0 < k) (dv : 15 ∣ k)
    {P : CyclicPair 8} (hp : P ∈ Ternary.large (ξ ^ 5)) :
    {Q ∈ orbit ξ | projectAtEight k Q = P}.encard = 8 := by
  obtain ⟨v, rfl⟩ := hp
  let f : Lift → CyclicPair 8 := fun u => pair ξ u v
  have inj : Function.Injective f := by
    intro a b eq
    exact congrArg Prod.fst (pair_injective h (a₁ := (a, v)) (a₂ := (b, v)) eq)
  have eq : {Q ∈ orbit ξ | projectAtEight k Q = imagePair (ξ ^ 5) v} = Set.range f := by
    ext Q
    constructor
    · rintro ⟨⟨⟨u, w⟩, rfl⟩, proj⟩
      have same := (project_pair h hk dv u w).symm.trans proj
      have root : IsPrimitiveRoot (ξ ^ 5) 3 := h.pow (by decide) rfl
      obtain rfl := image_injective root same
      exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨⟨(u, v), rfl⟩, project_pair h hk dv u v⟩
  change {Q ∈ orbit ξ | projectAtEight k Q = imagePair (ξ ^ 5) v}.encard = 8
  rw [eq, inj.encard_range, ENat.card_eq_coe_fintype_card]
  norm_num [Lift]

end ConductorDescent.Interval.Mixed
