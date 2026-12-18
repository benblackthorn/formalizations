module

public import ConductorDescent.Interval.SevenException

/-!
# The seven slices have disjoint cube labels

After a common rotation and the prescribed seventh-root multiplier,
taking the fifth power of each cube recovers the slice index. The
seventh power distinguishes the five labels within one slice.
-/

public section

namespace ConductorDescent.Interval.Triangles

open Boundary Finset

variable {S : Finset ℂ} {X : Multiset ℂ} {Y : Fin 7 → Multiset ℂ}
  {θ a b : ℂ} {i j : Fin 7}

/-- The multiplier on the ith seventh-root slice. -/
@[expose]
noncomputable def rotation (i : Fin 7) : ℂ := (root (7 * 15) ^ 15) ^ i.val

/-- The corresponding position of a cube label after a common rotation. -/
@[expose]
noncomputable def placeCube (θ : ℂ) (i : Fin 7) (z : ℂ) : ℂ := (θ * rotation i) ^ 3 * z

private theorem primitive_seven : IsPrimitiveRoot (root (7 * 15) ^ 15) 7 :=
  (root_primitive (7 * 15) (by decide)).pow (by decide) (by decide)

theorem placeCube_injective (nz : θ ≠ 0) (i : Fin 7) : Function.Injective (placeCube θ i) :=
  mul_right_injective₀ (pow_ne_zero _ (mul_ne_zero nz
    (pow_ne_zero _ (primitive_seven.ne_zero (by decide)))))

theorem fifth_label (letters : AllLetters 15 X) (hit : a ∈ powerImage 3 X) : a ^ 5 = 1 := by
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hit)
  exact (pow_mul _ 3 5).symm.trans (letters _ hz)

theorem index_by_fifth (nz : θ ≠ 0) (ha : a ^ 5 = 1) (hb : b ^ 5 = 1) :
    (placeCube θ i a) ^ 5 = (placeCube θ j b) ^ 5 ↔ i = j := by
  have prim := primitive_seven.pow_of_coprime 15 (by decide)
  have value (x : ℂ) (k : Fin 7) (hx : x ^ 5 = 1) :
      (placeCube θ k x) ^ 5 = θ ^ 15 * ((root (7 * 15) ^ 15) ^ 15) ^ k.val := by
    rw [placeCube, mul_pow, hx, mul_one, ← pow_mul, mul_pow, rotation,
      pow_right_comm (root (7 * 15) ^ 15) k.val]
  rw [value _ _ ha, value _ _ hb, mul_right_inj' (pow_ne_zero 15 nz)]
  exact ⟨fun e => Fin.ext (prim.pow_inj i.isLt j.isLt e), by rintro rfl; rfl⟩

theorem label_by_seventh (nz : θ ≠ 0) (ha : a ^ 5 = 1) (hb : b ^ 5 = 1) :
    (placeCube θ i a) ^ 7 = (placeCube θ j b) ^ 7 ↔ a = b := by
  have value (x : ℂ) (k : Fin 7) : (placeCube θ k x) ^ 7 = (θ ^ 7) ^ 3 * x ^ 7 := by
    rw [placeCube, mul_pow, pow_right_comm (θ * rotation k), mul_pow,
      show rotation k ^ 7 = 1 from letter_pow primitive_seven.pow_eq_one, mul_one]
  rw [value, value, mul_right_inj' (pow_ne_zero _ (pow_ne_zero _ nz))]
  exact ⟨fun e => equal_powers (by decide : Nat.Coprime 5 7) (by decide)
    (ha.trans hb.symm) e, by rintro rfl; rfl⟩

theorem placed (parts : X = ∑ i, (Y i).map (fun z => rotation i * z))
    (sub : ∀ z ∈ X, (θ * z) ^ 3 ∈ S) (i : Fin 7) (a : ℂ) (ha : a ∈ powerImage 3 (Y i)) :
    placeCube θ i a ∈ S := by
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp ha)
  rw [placeCube, ← mul_pow, mul_assoc]
  apply sub
  rw [parts]
  exact Multiset.mem_sum.mpr ⟨i, mem_univ i, Multiset.mem_map_of_mem _ hz⟩

end ConductorDescent.Interval.Triangles
