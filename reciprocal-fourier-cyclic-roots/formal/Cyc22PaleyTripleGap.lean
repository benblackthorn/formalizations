module

public import Cyc22PaleyCentredPowers
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- In the double branch r is the common column, while h,k are
the actual missing columns. In the reverse branch all three are
the omitted row residues. -/
structure TripleGap (P N : Keys) (h k r : F) : Prop where
  pos : P.card = 4
  neg : N.card = 4
  apart : Disjoint P N
  hk : h ≠ k
  hr : h ≠ r
  kr : k ≠ r
  holes : (P ∪ N)ᶜ = {h,k,r}

/-- Monic cubic vanishing at the three designated positions. -/
@[expose] def gapKernel (h k r i : F) : F := (i-h)*(i-k)*(i-r)

/-- Vanishing signed moments of the cubic through degree two. -/
abbrev TripleMoments (P N : Keys) (h k r : F) : Prop :=
  ∀ j : ℕ, j ≤ 2 → signSum P N (fun i => gapKernel h k r i * i^j) = 0

variable {P N : Keys} {h k r : F}

theorem TripleGap.cover (g : TripleGap P N h k r) :
    (P ∪ N) ∪ {h,k,r} = Finset.univ := by
  rw [← g.holes]
  apply Finset.ext
  intro i
  rw [Finset.mem_union,Finset.mem_compl]
  exact ⟨fun _ => Finset.mem_univ _,fun _ => Classical.em _⟩

theorem TripleGap.separate (g : TripleGap P N h k r) : Disjoint (P ∪ N) {h,k,r} := by
  rw [← g.holes]
  exact Finset.disjoint_left.mpr fun _ hi hj => Finset.mem_compl.mp hj hi

theorem TripleGap.gone (g : TripleGap P N h k r) {i : F} (hi : i ∉ P ∪ N) :
    gapKernel h k r i = 0 := by
  have he := Finset.mem_compl.mpr hi
  rw [g.holes,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl|rfl|rfl <;> simp [gapKernel]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
