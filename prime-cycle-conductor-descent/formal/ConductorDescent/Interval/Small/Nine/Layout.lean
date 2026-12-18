module

public import ConductorDescent.Interval.Small.Nine.Order

/-!
# Matching sorted fibres to an ordered list
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

open Boundary SmallNorm Finset Strict Time
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}

/-- The listed order is fixed by the choice of a partition. The high
coordinate in each fibre is directed by one bit and starts at r. -/
structure Layout (e : Fin 3 × Fin 3 ≃ Fin 9) where
  /-- The sorted list of three occurrence numbers in each fibre. -/
  v : Fin 3 → List ℕ
  /-- High coordinate of the first listed occurrence in each fibre. -/
  r : Fin 3 → Fin 3
  /-- Orientation bits specifying which fibres are read in reverse. -/
  b : ℕ
  size : b < 8
  tri : (v 0,v 1,v 2) ∈ trios
  len : ∀ i, (v i).length = 3
  pos : ∀ i j, atSite (v i) (signedIndex (flip b i) j).val = (e (i,r i+j)).val

variable {e : Fin 3 × Fin 3 ≃ Fin 9}

theorem arrange (z : e (0,0) = 0) : Nonempty (Layout e) := by
  obtain ⟨a,b,c,h,u,v,w⟩ := partition e z
  let l (i : Fin 3) := if i=0 then a else if i=1 then b else c
  have perm (i : Fin 3) : (l i).Perm (layer e i) := by
    fin_cases i
    · exact u
    · exact v
    exact w
  choose r f ok using fun i => order_layer e i (l i) (perm i)
  obtain ⟨n,s,he⟩ := encode f
  refine ⟨⟨l,r,n,s,h, fun i => (perm i).length_eq, ?_⟩⟩
  intro i j
  rw [he]
  exact ok i j

/-- Identity or negation of the internal coordinate according to the orientation bit. -/
@[expose]
def orientEquiv (b : Bool) : Fin 3 ≃ Fin 3 where
  toFun := signedIndex b
  invFun := signedIndex b
  left_inv x := by cases b <;> simp [signedIndex]
  right_inv x := by cases b <;> simp [signedIndex]

theorem Layout.bound (l : Layout e) (i : Fin 3) : Within (l.v i) := by
  intro j
  obtain ⟨k,rfl⟩ := (orientEquiv (flip l.b i)).surjective j
  change atSite _ (signedIndex _ k).val < 9
  rw [l.pos]
  exact Fin.isLt _

theorem orient_val (b : ℕ) (i : Fin 3) (j : ℕ) :
    loc b i.val j = 3*i.val + (signedIndex (flip b i) (Fin.ofNat 3 j)).val := by
  have neg (k : Fin 3) : (-k).val = (2*k.val)%3 := by fin_cases k <;> rfl
  have val : (Fin.ofNat 3 j).val = j%3 := rfl
  rw [loc, Nat.mul_comm i.val, signedIndex, flip]
  by_cases h : (b >>> i.val) % 2 = 0
  · simp [h]
  simp only [h, ↓reduceIte, bne_iff_ne, ne_eq, not_false_eq_true, neg, val]
  rw [Nat.mul_mod_mod]

end ConductorDescent.Interval.Small.NineSites
