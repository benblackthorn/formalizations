module

public import ConductorDescent.Basic.LabelSets
public import ConductorDescent.Interval.Small.Nine.Grid
public import ConductorDescent.Interval.Small.Nine.Partitions

/-!
# Orienting the three positions in a fibre
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

open Boundary SmallNorm Finset Strict Time
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}

private theorem oriented (k : Fin 3 → Fin 3) (h : Function.Injective k) :
    ∃ r : Fin 3, ∃ b : Bool, ∀ j, k (r+j) = signedIndex b j := by
  let v (a b c i : Fin 3) := if i=0 then a else if i=1 then b else c
  have form (i : Fin 3) : k i = v (k 0) (k 1) (k 2) i := by fin_cases i <;> rfl
  have every : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      ∃ r : Fin 3, ∃ s : Bool, ∀ j, v a b c (r+j) = signedIndex s j := by decide +kernel
  obtain ⟨r,s,eq⟩ := every _ _ _ (h.ne (by decide : (0 : Fin 3) ≠ 1))
    (h.ne (by decide : (0 : Fin 3) ≠ 2)) (h.ne (by decide : (1 : Fin 3) ≠ 2))
  exact ⟨r,s,fun j => (form _).trans (eq j)⟩

theorem order_layer (e : Fin 3 × Fin 3 ≃ Fin 9) (i : Fin 3) (a : List ℕ)
    (h : a.Perm (layer e i)) :
    ∃ r : Fin 3, ∃ b : Bool, ∀ j, atSite a (signedIndex b j).val = (e (i,r+j)).val := by
  have len : a.length = 3 := h.length_eq
  have pos (j : Fin 3) : ∃ k : Fin 3, atSite a k.val = (e (i,j)).val := by
    have mem : (e (i,j)).val ∈ a := by
      rw [h.mem_iff, layer]
      fin_cases j <;> simp
    obtain ⟨k,lt,eq⟩ := List.getElem_of_mem mem
    exact ⟨⟨k, len ▸ lt⟩, by simp [atSite, List.getElem?_eq_getElem lt, eq]⟩
  choose k sk using pos
  have inj : Function.Injective k := by
    intro x y eq
    have axy := (sk x).symm.trans ((congrArg (fun t : Fin 3 => atSite a t.val) eq).trans (sk y))
    exact congrArg Prod.snd (e.injective (Fin.ext axy))
  obtain ⟨r,b,hb⟩ := oriented k inj
  refine ⟨r,b,fun j => ?_⟩
  rw [← hb, sk]

/-- Read the bit that reverses the orientation of fibre i. -/
@[expose]
def flip (b : ℕ) (i : Fin 3) : Bool := (b >>> i.val) % 2 != 0

theorem encode (x : Fin 3 → Bool) : ∃ b < 8, ∀ i, flip b i = x i := by
  let v (a b c : Bool) (i : Fin 3) := if i=0 then a else if i=1 then b else c
  have every : ∀ a b c : Bool, ∃ k : Fin 8, ∀ i, flip k.val i = v a b c i := by decide +kernel
  obtain ⟨b, hb⟩ := every (x 0) (x 1) (x 2)
  refine ⟨b.val,b.isLt,fun i => (hb i).trans ?_⟩
  fin_cases i <;> rfl

end ConductorDescent.Interval.Small.NineSites
