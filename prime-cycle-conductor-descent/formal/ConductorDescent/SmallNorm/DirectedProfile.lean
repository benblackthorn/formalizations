module

public import ConductorDescent.SmallNorm.PentagonProbe

/-!
# The nonbase case of the three-pentagon test

The two orientations now occur at different thirty-fifth powers.
Each block contributes at most one directed column. Again a
distinguished fifth power yields an isolated coefficient.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

universe u

variable {G : Type u} [CommGroup G] {B : G → ℂ} {X Y Z : Multiset G}
  {w v a b c : ℂ} {D : Multiset ℂ}

private theorem read_positive (test : Probe w v) (F : SevenFrame D true)
    (block : TestedBlock a (X.map B)) (diff : w ^ 35 ≠ (v⁻¹) ^ 35)
    (same : a ^ 35 = w ^ 35) :
    ∃ i, (w * F.label i) ^ 5 = a ^ 5 ∧ ∃ t : G, t ≠ 1 ∧
      ∀ j, profile B D X w v (F.step j) = t ^ directed (false, i) j := by
  obtain ⟨i, eq, t, ne, read⟩ := test.read block F same
  refine ⟨i, eq, t, ne, fun j => ?_⟩
  have inv : (F.step j)⁻¹ ∈ roots 7 := (invPhase ⟨_, F.move j⟩).2
  have back := test.reverse
  rw [profile, (read j).1, strip_miss F.legal back.left back.right back.power block.part
    (same ▸ diff) inv, mul_one]
  rfl

private theorem read_side (test : Probe w v) (F : SevenFrame D true)
    (block : TestedBlock b (Y.map B)) (diff : w ^ 35 ≠ (v⁻¹) ^ 35)
    {i : Fin 7} (miss : (w * F.label i) ^ 5 ≠ b ^ 5) :
    ∃ p, (false, i) ≠ p ∧ ∃ t : G, ∀ d, profile B D Y w v (F.step d) = t ^ directed p d := by
  by_cases same : b ^ 35 = w ^ 35
  · obtain ⟨j, eq, t, _, read⟩ := read_positive test F block diff same
    refine ⟨(false, j), ?_, t, read⟩
    intro h
    have ji : j = i := (congrArg Prod.snd h).symm
    exact miss (ji ▸ eq)
  have empty (d : Fin 7) := strip_miss F.legal test.left test.right test.power
    block.part same (F.move d)
  have back := test.reverse
  by_cases other : b ^ 35 = (v⁻¹) ^ 35
  · obtain ⟨j, _, t, _, read⟩ := back.read block F other
    refine ⟨(true, j), by simp, t, fun d => ?_⟩
    rw [profile, empty, one_mul, (read d).2]
    rfl
  refine ⟨(true, i), by simp, 1, fun d => ?_⟩
  have inv : (F.step d)⁻¹ ∈ roots 7 := (invPhase ⟨_, F.move d⟩).2
  rw [profile, empty, strip_miss F.legal back.left back.right back.power block.part other inv,
    one_mul, one_zpow]

theorem directed_test [Fintype G] (size : Fintype.card G = 19)
    (law : RectangleLaw (moment B D)) (test : Probe w v) (F : SevenFrame D true)
    {L : Multiset G} (eq : univ.val = L + (X + (Y + Z)))
    (empty : ∀ d ∈ roots 7, profile B D L w v d = 1)
    (first : TestedBlock a (X.map B)) (second : TestedBlock b (Y.map B))
    (third : TestedBlock c (Z.map B)) (same : a ^ 35 = w ^ 35)
    (diff : w ^ 35 ≠ (v⁻¹) ^ 35) (ab : a ^ 5 ≠ b ^ 5) (ac : a ^ 5 ≠ c ^ 5) : False := by
  obtain ⟨u, rel⟩ := block_relation law test.left test.ratio eq empty
  obtain ⟨i, hi, x, ne, read⟩ := read_positive test F first diff same
  obtain ⟨j, ij, y, r⟩ := read_side test F second diff (hi ▸ ab)
  obtain ⟨k, ik, z, s⟩ := read_side test F third diff (hi ▸ ac)
  apply ne
  apply detect_directed size ij ik (y := y) (z := z) (v := u)
  intro d
  rw [← read, ← r, ← s]
  exact rel _ (F.move d)

end ConductorDescent.SmallNorm
