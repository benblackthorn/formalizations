module

public import Cyc22Shared93SignedMask
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section

open scoped BigOperators

namespace Cyc22.Shared93.Dual

open Orbit

variable {q : ℂ} {L H : Shore}

private theorem kernel_vector (bad : (block q L H).rank < L.card) :
    ∃ v : ↥L → ℂ, (∃ i, v i ≠ 0) ∧ (block q L H).transpose.mulVecLin v = 0 := by
  let K := LinearMap.ker (block q L H).transpose.mulVecLin
  by_contra dead
  have van (v : ↥K) (i : ↥L) : v.val i = 0 := by
    by_contra live
    exact dead ⟨v.val,⟨i,live⟩,LinearMap.mem_ker.mp v.property⟩
  let E : ↥K ≃ₗ[ℂ] (Fin 0 → ℂ) :=
    { toFun := fun _ => 0
      invFun := fun _ => 0
      left_inv := by
        intro v
        apply Subtype.ext
        exact funext (fun i => (van v i).symm)
      right_inv := by intro v; exact funext (fun i => Fin.elim0 i)
      map_add' := by intro v w; exact funext (fun i => Fin.elim0 i)
      map_smul' := by intro z v; exact funext (fun i => Fin.elim0 i) }
  have size := (block q L H).transpose.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin] at size
  change (block q L H).transpose.rank + Module.finrank ℂ ↥K =
      Module.finrank ℂ (↥L → ℂ) at size
  rw [Matrix.rank_transpose, E.finrank_eq, Module.finrank_pi,
    Module.finrank_pi, Fintype.card_coe, show Fintype.card (Fin 0) = 0 by decide] at size
  omega

theorem supported_left (bad : (block q L H).rank < L.card) :
    ∃ u : Site → ℂ, (∃ i ∈ L, u i ≠ 0) ∧ (∀ i ∉ L, u i = 0) ∧
      ∀ j ∈ H, (∑ i ∈ L, u i * entry q i j) = 0 := by
  obtain ⟨v,⟨i,nz⟩,zero⟩ := kernel_vector bad
  let u (k : Site) := if h : k ∈ L then v ⟨k,h⟩ else 0
  have atRow (k : ↥L) : u k.val = v k := by simp [u,k.property]
  refine ⟨u, ⟨i.val,i.property,?_⟩, fun k hk => dite_eq_right hk, ?_⟩
  · rw [atRow]
    exact nz
  · intro j hj
    let col : ↥H := ⟨j,hj⟩
    calc
      _ = ∑ k : ↥L, u k.val * entry q k.val j :=
        Finset.sum_subtype (p := fun k => k ∈ L) L (fun _ => Iff.rfl)
          (fun k => u k * entry q k j)
      _ = (block q L H).transpose.mulVecLin v col := by
        rw [Matrix.mulVecLin_apply]
        change _ = ∑ k : ↥L, entry q k.val j * v k
        apply Finset.sum_congr rfl
        intro k _
        rw [atRow,mul_comm]
      _ = 0 := congrFun zero col

theorem relation_of_rank {l f : Bool} {X Y M N : Finset Key}
    (low : presents L l X Y) (high : presents H f M N)
    (bad : (block q L H).rank < L.card) : relation q X Y M N l f := by
  obtain ⟨u,⟨i,hi,nz⟩,_,zero⟩ := supported_left bad
  apply (relation_iff q X Y M N l f).mpr
  refine ⟨fun x => u (label l x),fun y => u (label (!l) y), ?_, ?_⟩
  · obtain ⟨b,t,rfl⟩ := address_cases i
    by_cases h : b=l
    · subst b
      exact .inl ⟨t,(low.zero t).mp hi,nz⟩
    · have h' : b = !l := by cases b <;> cases l <;> first | rfl | exact (h rfl).elim
      rw [h'] at hi nz
      exact .inr ⟨t,(low.one t).mp hi,nz⟩
  · intro b t ht
    let j := label (bitAt f b) t
    have hj : j ∈ H := (high b t).mpr ht
    exact (low.split (fun i => u i * entry q i j)).2.symm.trans (zero j hj)

end Cyc22.Shared93.Dual
