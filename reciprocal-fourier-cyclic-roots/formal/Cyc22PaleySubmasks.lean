module

public import Cyc22PaleyCount
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- A Cartesian product of shores, accessed by membership and cardinality
without expanding the finite lists of ordered pairs. -/
def shadowProduct (A B : Finset Shore) : Finset Masks := A ×ˢ B

theorem mem_shadowProduct {A B : Finset Shore} {U V : Shore} :
    (U,V) ∈ shadowProduct A B ↔ U ∈ A ∧ V ∈ B := Finset.mem_product

theorem card_shadowProduct {A B : Finset Shore} {m n : ℕ} (a : A.card = m) (b : B.card = n) :
    (shadowProduct A B).card = m*n := by
  rw [shadowProduct,Finset.card_product,a,b]

theorem subkeys {U W : Shore} (hw : W ⊆ U) (e : Fin 2) : keys W e ⊆ keys U e :=
  fun _ h => mem_keys.mpr (hw (mem_keys.mp h))

/-- Extend one genuine row relation by zeros, retaining only some
columns. No hypothesis on any freely tagged rank function. -/
theorem extend_positive (q : C22ProjectiveRoot) {W V U T : Shore}
    (hw : W ⊆ U) (ht : T ⊆ V) (hp : 0 < loss q (sites (W,V))) :
    0 < loss q (sites (U,T)) := by
  simp only [loss_sites] at hp
  have hk : (c22OrderedFourierMinor q W V).rank < W.card := by omega
  obtain ⟨A,B,v⟩ := physical_channels hk
  exact positive_of_channels (A := A) (B := B)
    ⟨fun i h => subkeys hw 0 (v.left i h),fun i h => subkeys hw 1 (v.right i h),
      fun i h => v.plus i (subkeys ht 0 h),fun i h => v.minus i (subkeys ht 1 h),v.nontrivial⟩

theorem parent_stats {q : C22ProjectiveRoot} {U V : Shore}
    (hp : (U,V) ∈ positiveSites q 7 10) :
    U.card = 7 ∧ majority U = 6 ∧ doubles U = 1 ∧
    V.card = 10 ∧ majority V = 5 ∧ doubles V = 0 := by
  obtain ⟨r,v,rfl,rfl⟩ := positive_has_codes hp
  obtain ⟨hu,ha,hj⟩ := row_stats r
  exact ⟨hu,ha,hj,col_stats v⟩

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
