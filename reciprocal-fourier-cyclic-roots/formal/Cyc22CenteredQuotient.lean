module

public import Cyc22CenteredStabilizer
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Prod

/-! Count actual ordered orbit blocks, including the possibility that there are none. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter

/-- Orbit of a mask pair under independent rotations. -/
@[expose] noncomputable def block (p : Masks) : Finset Masks :=
  Finset.univ.image fun g : Spins => act g p

/-- Distinct rotation orbits represented by the centred sites. -/
@[expose] noncomputable def blocks (q : C22ProjectiveRoot) : Finset (Finset Masks) :=
  (centered q).image block

theorem mem_block (p r : Masks) : r ∈ block p ↔ ∃ g : Spins, act g p = r := by
  simp only [block, Finset.mem_image, Finset.mem_univ, true_and]

theorem mem_blocks (q : C22ProjectiveRoot) (B : Finset Masks) :
    B ∈ blocks q ↔ ∃ p ∈ centered q, block p = B :=
  Finset.mem_image

theorem block_card (q : C22ProjectiveRoot) {p : Masks} (hp : p ∈ centered q) :
    (block p).card = 100 := by
  have inj : Function.Injective (fun g : Spins => act g p) := by
    intro g h he
    have hg : act (-h + g) p = p := by
      change act g p = act h p at he
      rw [act_add, he, ← act_add, neg_add_cancel, act_zero]
    have heq := stabilizer_trivial q hp hg
    rw [add_comm, ← sub_eq_add_neg] at heq
    exact sub_eq_zero.mp heq
  rw [block, Finset.card_image_of_injective _ inj, Finset.card_univ]
  change Fintype.card ((ZMod 5 × ZMod 2) × (ZMod 5 × ZMod 2)) = 100
  simp only [Fintype.card_prod, ZMod.card]

theorem block_of_mem {p r : Masks} (h : r ∈ block p) : block r = block p := by
  obtain ⟨g, rfl⟩ := (mem_block _ _).mp h
  apply Finset.ext
  intro x
  rw [mem_block, mem_block p]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k + g, act_add k g p⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k - g, by rw [← act_add, sub_add_cancel]⟩

private theorem identify (q : C22ProjectiveRoot) {B : Finset Masks} (hb : B ∈ blocks q)
    {x : Masks} (hx : x ∈ B) : block x = B := by
  obtain ⟨p, _, rfl⟩ := (mem_blocks q B).mp hb
  exact block_of_mem hx

private theorem separate (q : C22ProjectiveRoot) :
    (↑(blocks q) : Set (Finset Masks)).PairwiseDisjoint id := by
  intro B hB C hC hne
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact hne ((identify q hB hx).symm.trans (identify q hC hy))

theorem partition (q : C22ProjectiveRoot) : (blocks q).biUnion id = centered q := by
  apply Finset.ext
  intro p
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨B, hB, hp⟩
    obtain ⟨r, hr, rfl⟩ := (mem_blocks q B).mp hB
    obtain ⟨g, rfl⟩ := (mem_block r p).mp hp
    exact act_centered q g hr
  · intro hp
    exact ⟨block p, (mem_blocks q _).mpr ⟨p, hp, rfl⟩,
      (mem_block p p).mpr ⟨0, act_zero p⟩⟩

theorem centered_factor (q : C22ProjectiveRoot) :
    (centered q).card = 100 * (blocks q).card := by
  calc
    _ = ((blocks q).biUnion id).card := congrArg Finset.card (partition q).symm
    _ = ∑ B ∈ blocks q, B.card := Finset.card_biUnion (separate q)
    _ = ∑ _B ∈ blocks q, (100 : ℕ) := by
      apply Finset.sum_congr rfl
      intro B hB
      obtain ⟨p, hp, rfl⟩ := (mem_blocks q B).mp hB
      exact block_card q hp
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]

theorem one_double_factor (q : C22ProjectiveRoot) :
    ((repeated q).filter fun p => doubles p.2 = 1).card = 12100 * (blocks q).card := by
  rw [one_double_card q (physical_shiftLoss q), centered_factor, ← Nat.mul_assoc]

/-- Still to prove: the right side. No nonempty assumption is built into the partition. -/
theorem one_orbit_iff (q : C22ProjectiveRoot) :
    ((repeated q).filter fun p => doubles p.2 = 1).card = 12100 ↔
      (blocks q).card = 1 := by
  rw [one_double_factor]
  omega

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter
