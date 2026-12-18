module

public import ConductorDescent.Interval.Peak.TwoLevels
import ConductorDescent.Interval.Normalization

/-!
# Removing the auxiliary slot coordinates from the statement
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

open Boundary

namespace Balanced

/-- A partition into one block of size p−1, labelled none, and three blocks of size p. -/
@[expose] def Blocks (p : ℕ) (I : G → Idx) : Prop :=
  ∀ i, (univ.filter (fun x => I x = i)).card + (if i = none then 1 else 0) = p

/-- Number of directed transitions of a given difference at a fixed lag. -/
@[expose] noncomputable def transitions (I : G → Idx) (a : Fin 3 → ℤ) (d : ℤ) (t : G) :=
  (univ.filter fun x => (I x).elim 0 a - (I (x*t)).elim 0 a = d).card

variable {I J : G → Idx} {a b : Fin 3 → ℤ}

omit [Group G] in
theorem Blocks.assign (h : Blocks p I) (pos : 0 < p) :
    ∃ R : Slots p (Fin 3) G, R.slot = I := by
  let : Fintype (Phase p) := (Set.finite_of_encard_eq_coe (encard_roots pos)).fintype
  have sz : Fintype.card (Phase p) = p := by
    have card := encard_roots pos
    rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card] at card
    exact Nat.cast_injective card
  let q : Option G → Idx := fun x => x.elim none I
  have size (i : Idx) : Fintype.card {x // q x = i} = Fintype.card (Phase p) := by
    rw [Fintype.card_subtype,sz,card_filter,Fintype.sum_option,add_comm]
    rw [← h i,card_filter]
    refine congrArg₂ (· + ·) (sum_congr rfl fun x _ => ?_) ?_
    · simp only [q,Option.elim_some]
      congr 1
    simp only [q,Option.elim_none,eq_comm (a := i)]
    congr 1
  let e (i : Idx) := Fintype.equivOfCardEq (size i)
  let base := (Equiv.sigmaFiberEquiv q).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaEquivProd _ _))
  let white : Phase p := ⟨1,one_pow p⟩
  let perm := Equiv.swap (base none).2 white
  let coord := base.trans (Equiv.prodCongr (Equiv.refl _) perm)
  have eq : (coord none).2 = white := Equiv.swap_apply_left _ _
  exact ⟨⟨coord,rfl,congrArg Subtype.val eq⟩,rfl⟩

/-- The uncoloured two-level theorem. The two odd heights on a given
row agree. The remaining full block has height zero. -/
theorem uncoloured (pp : p.Prime) (lo : 11 ≤ p) (n : Fintype.card G = 4*p-1)
    (l : Blocks p I) (r : Blocks p J) (f : (oddSites a).card = 2) (g : (oddSites b).card = 2)
    (h : ∀ d, d ≠ 0 → ∀ t, p ∣ transitions I a d t + transitions J b d t) :
    (∃ x, Odd x ∧ MatchesTriple a ![x,x,0]) ∧ (∃ y, Odd y ∧ MatchesTriple b ![y,y,0]) := by
  obtain ⟨R,rfl⟩ := l.assign pp.pos
  obtain ⟨S,rfl⟩ := r.assign pp.pos
  apply two_levels pp lo n f g (R := R) (S := S)
  intro d hd t
  have eq (T : Slots p (Fin 3) G) (u : Fin 3 → ℤ) :
      T.terms u d t = transitions T.slot u d t := by
    unfold Slots.terms transitions
    apply congrArg Finset.card
    congr 1
  rw [eq,eq]
  exact h d hd t

end Balanced

end ConductorDescent.Interval.Peak
