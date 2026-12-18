module

public import ConductorDescent.Interval.SevenSites.Shape
import ConductorDescent.Interval.SevenSites.Read
import ConductorDescent.Interval.SevenSites.Lag
import ConductorDescent.Interval.SevenSites.Orient
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Primitive binary rephasings have three possible shapes
-/

public section

namespace ConductorDescent.Interval.SevenSites

open BinaryHeights

universe u

variable {G : Type u} [Group G] [Fintype G] {P : OrderedRows G} {U : SiteHeights G}
    {a b : Line.Triple}

private theorem restricted (e : Site ≃ G) (he : ∀ i j, e (i+j) = e i * e j)
    (pair : P ∈ normalizedPairs 2 G) (A : CycleHeights 2 P.1 U.1 a)
    (B : CycleHeights 2 P.2 U.2 b) (pres : PreservesPooledLags P U) : Restricted a b := by
  choose s hs using fun i => both (pair.1.1 (e i))
  choose r hr using fun i => both (pair.1.2.1 (e i))
  have zero (c : Line.Triple) : Respects c (fun _ => 0) := by intro i j; simp
  have z := opposite e he hs hr pair A B pres rfl (zero a) (zero b)
  obtain ⟨os,or'⟩ := oriented (stock_zero e hs A (fun _ => 0) rfl)
    (stock_zero e hr B (fun _ => 0) rfl) z
  intro f hz ha hb
  have zz : (-f) 0 = 0 := by simp [hz]
  have m := raw_match os or' (stock_zero e hs A f hz) (stock_zero e hs A (-f) zz)
    (stock_zero e hr B f hz) (stock_zero e hr B (-f) zz)
    (opposite e he hs hr pair A B pres hz ha hb)
  obtain ⟨size,u,hx,hy⟩ := m
  rw [mass_eq e hs A f hz, mass_eq e hr B f hz] at size
  exact ⟨by omega, u, level_of_flat e A f hx,
    hy.imp (level_of_flat e B f) (level_of_flat e B f)⟩

/-- Up to the two row signs and two permutations, the same k slots
move by one unit in both rows. -/
theorem classify (size : Fintype.card G = 7) (pair : P ∈ normalizedPairs 2 G)
    (A : CycleHeights 2 P.1 U.1 a) (B : CycleHeights 2 P.2 U.2 b)
    (prim : ∀ d : ℕ, (∀ i, (d : ℤ) ∣ a i) → (∀ i, (d : ℤ) ∣ b i) → d = 1)
    (pres : PreservesPooledLags P U) :
    ∃ k, 1 ≤ k ∧ k ≤ 3 ∧ MatchesTriple a (movingHeights k) ∧ MatchesTriple b (movingHeights k) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let e : CyclicTime 7 ≃* G :=
    mulEquivOfPrimeCardEq (p := 7) (Nat.card_eq_fintype_card.trans (ZMod.card 7))
      (Nat.card_eq_fintype_card.trans size)
  let c : Site ≃ G := Multiplicative.ofAdd.trans e.toEquiv
  exact three_shapes (restricted c (fun i j => e.map_mul (.ofAdd i) (.ofAdd j)) pair A B pres) prim

end ConductorDescent.Interval.SevenSites
