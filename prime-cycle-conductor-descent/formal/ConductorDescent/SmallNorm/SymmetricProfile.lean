module

public import ConductorDescent.SmallNorm.PentagonProbe

/-!
# The base case of the three-pentagon test

In a test at inverse fifth coordinates the reverse orientation
uses the same two sites. Each block therefore contributes a
symmetric column. A pentagon with a fifth power of its own
gives a nontrivial coefficient on a column occurring only once.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

universe u

variable {G : Type u} [CommGroup G] {B : G → ℂ} {X Y Z : Multiset G}
  {w a b c : ℂ} {D : Multiset ℂ} {four : Bool}

private theorem read_base (test : Probe w w⁻¹) (F : SevenFrame D four)
    (block : TestedBlock a (X.map B)) (same : a ^ 35 = w ^ 35) :
    ∃ i, (w * F.label i) ^ 5 = a ^ 5 ∧ ∃ t : G, t ≠ 1 ∧
      ∀ j, profile B D X w w⁻¹ (F.step j) = t ^ symmetric four i j := by
  obtain ⟨i, eq, t, ne, read⟩ := test.read block F same
  refine ⟨i, eq, t, ne, fun j => ?_⟩
  rw [profile, inv_inv, (read j).1, (read j).2, symmetric, zpow_add]

private theorem read_other (test : Probe w w⁻¹) (F : SevenFrame D four)
    (block : TestedBlock b (Y.map B)) {i : Fin 7} (miss : (w * F.label i) ^ 5 ≠ b ^ 5) :
    ∃ j, i ≠ j ∧ ∃ t : G, ∀ d, profile B D Y w w⁻¹ (F.step d) = t ^ symmetric four j d := by
  by_cases same : b ^ 35 = w ^ 35
  · obtain ⟨j, eq, t, _, read⟩ := read_base test F block same
    exact ⟨j, fun e => miss (e.symm ▸ eq), t, read⟩
  obtain ⟨j, ne⟩ := exists_ne i
  refine ⟨j, ne.symm, 1, fun d => ?_⟩
  have inv : (F.step d)⁻¹ ∈ roots 7 := (invPhase ⟨_, F.move d⟩).2
  have empty {z : ℂ} (hz : z ∈ roots 7) :=
    strip_miss F.legal test.left test.right test.power block.part same hz
  rw [profile, inv_inv, empty (F.move d), empty inv, one_zpow, mul_one]

theorem symmetric_test [Fintype G] (size : Fintype.card G = 19)
    (law : RectangleLaw (moment B D)) (test : Probe w w⁻¹) (F : SevenFrame D four)
    {L : Multiset G} (eq : univ.val = L + (X + (Y + Z)))
    (empty : ∀ d ∈ roots 7, profile B D L w w⁻¹ d = 1)
    (first : TestedBlock a (X.map B)) (second : TestedBlock b (Y.map B))
    (third : TestedBlock c (Z.map B)) (same : a ^ 35 = w ^ 35)
    (ab : a ^ 5 ≠ b ^ 5) (ac : a ^ 5 ≠ c ^ 5) : False := by
  obtain ⟨u, rel⟩ := block_relation law test.left test.ratio eq empty
  obtain ⟨i, hi, x, ne, read⟩ := read_base test F first same
  obtain ⟨j, ij, y, r⟩ := read_other test F second (hi ▸ ab)
  obtain ⟨k, ik, z, s⟩ := read_other test F third (hi ▸ ac)
  apply ne
  apply detect_symmetric size four ij ik (y := y) (z := z) (v := u)
  intro d
  rw [← read, ← r, ← s]
  exact rel _ (F.move d)

end ConductorDescent.SmallNorm
