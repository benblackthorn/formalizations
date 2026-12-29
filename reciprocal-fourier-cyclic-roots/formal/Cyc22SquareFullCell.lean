module

public import Cyc22OrbitCanonicalPartition
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.List.OfFn

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

/-- Bit i records the physical site i, not its CRT residue. -/
@[expose] def bandBit (U : Finset (Fin 22)) (i : Fin 22) : ℕ :=
  if i ∈ U then 1 else 0

/-- Binary encoding of the band membership bits. -/
@[expose] def bandWord (U : Finset (Fin 22)) : ℕ :=
  Nat.ofDigits 2 (List.ofFn (bandBit U))

private theorem bits_lt (U : Finset (Fin 22)) :
    ∀ d ∈ List.ofFn (bandBit U), d < 2 := by
  refine (List.forall_mem_ofFn_iff (P := fun d => d < 2) (f := bandBit U)).mpr ?_
  intro i
  unfold bandBit
  split <;> decide

theorem bandWord_injective : Function.Injective bandWord := by
  intro U V h
  have he : bandBit U = bandBit V :=
    List.ofFn_injective (Nat.ofDigits_inj_of_len_eq (by decide : 1 < 2)
      (by rw [List.length_ofFn, List.length_ofFn]) (bits_lt U) (bits_lt V) h)
  apply Finset.ext
  intro i
  have hb := congrFun he i
  by_cases hu : i ∈ U <;> by_cases hv : i ∈ V <;> simp [bandBit,hu,hv] at hb ⊢

/-- Full 220-map orbit. It is a union, not a sum of two layer sizes.
This is different from the earlier ordered-tie representative set. -/
def fullCell (U : Finset (Fin 22)) : Finset (Finset (Fin 22)) :=
  c22OrbitLayer U 0 ∪ c22OrbitLayer U 1

theorem fullCell_eq (U : Finset (Fin 22)) :
    fullCell U = c22OrbitLayer U 0 ∪ c22OrbitLayer U 1 := by
  unfold fullCell
  exact Eq.refl _

theorem full_mem {U V : Finset (Fin 22)} :
    V ∈ fullCell U ↔ ∃ p : ZMod 2, V ∈ c22OrbitLayer U p := by
  rw [fullCell, Finset.mem_union]
  constructor
  · rintro (h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  · rintro ⟨p,h⟩
    have hp : ∀ k : ZMod 2, k = 0 ∨ k = 1 := by decide
    rcases hp p with rfl | rfl
    · exact .inl h
    · exact .inr h

theorem full_self (U : Finset (Fin 22)) : U ∈ fullCell U :=
  full_mem.mpr ⟨0,(c22OrbitLayer_mem U U 0).mpr ⟨(1,0),c22OrbitMove_id U⟩⟩

theorem full_symm {U V : Finset (Fin 22)} (hv : V ∈ fullCell U) :
    U ∈ fullCell V := by
  obtain ⟨p,hp⟩ := full_mem.mp hv
  exact full_mem.mpr ⟨p,c22OrbitLayer_symm hp⟩

theorem full_trans {U V W : Finset (Fin 22)}
    (hv : V ∈ fullCell U) (hw : W ∈ fullCell V) : W ∈ fullCell U := by
  obtain ⟨p,hp⟩ := full_mem.mp hv
  obtain ⟨t,ht⟩ := full_mem.mp hw
  exact full_mem.mpr ⟨p+t,c22OrbitLayer_trans hp ht⟩

theorem full_move {U V : Finset (Fin 22)} (hv : V ∈ fullCell U) :
    ∃ g : C22OrbitMotion, ∃ p : ZMod 2, c22OrbitMove g p U = V := by
  obtain ⟨p,h⟩ := full_mem.mp hv
  obtain ⟨g,hg⟩ := (c22OrbitLayer_mem U V p).mp h
  exact ⟨g,p,hg⟩

theorem full_size {U V : Finset (Fin 22)} (hv : V ∈ fullCell U) : V.card = U.card := by
  obtain ⟨g,p,rfl⟩ := full_move hv
  exact c22OrbitMove_card g p U

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
