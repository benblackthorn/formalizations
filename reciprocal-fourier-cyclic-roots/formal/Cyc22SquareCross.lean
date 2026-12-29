module

public import Cyc22SquareJoining
public import Cyc22LiteralResidualComplementInvariant
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Card

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

theorem shore_bound (U : Shore) : U.card ≤ 22 := by
  simpa only [Fintype.card_fin] using U.card_le_univ

theorem shore_size (U : Shore) : (Uᶜ).card + U.card = 22 := by
  simpa only [Fintype.card_fin] using Finset.card_compl_add_card U

theorem opposite_keys (U : Shore) (s : Fin 2) : keys (Uᶜ) s = (keys U s)ᶜ := by
  apply Finset.ext
  intro i
  rw [mem_keys,Finset.mem_compl,Finset.mem_compl,mem_keys]

theorem opposite_majority (U : Shore) :
    majority (Uᶜ) + U.card = 11 + majority U := by
  have ht := key_total U
  have he := key_bound (keys U 0)
  have ho := key_bound (keys U 1)
  rw [← key_majority,← key_majority,opposite_keys,opposite_keys,key_compl,key_compl]
  omega

theorem opposite_doubles (U : Shore) :
    doubles (Uᶜ) + U.card = 11 + doubles U := by
  have ht := key_sizes U
  have hb := key_bound (keys U 0 ∪ keys U 1)
  rw [← key_inter (Uᶜ),opposite_keys,opposite_keys,← Finset.compl_union,key_compl]
  omega

/-- Swap selected tags. In the ordered residual coordinates this
is *both* a transpose and a simultaneous complement. -/
@[expose] def cross (p : Masks) : Masks := (p.2ᶜ,p.1ᶜ)

theorem cross_involutive : Function.Involutive cross := by
  intro p
  simp only [cross,compl_compl]

theorem cross_shape {p : Masks} {m n : ℕ} (hp : p ∈ shape m n) :
    cross p ∈ shape (22-n) (22-m) := by
  obtain ⟨hu,hv⟩ := mem_shape.mp hp
  rw [mem_shape]
  change (p.2ᶜ).card = 22-n ∧ (p.1ᶜ).card = 22-m
  rw [Finset.card_compl,Finset.card_compl,Fintype.card_fin,hu,hv]
  exact ⟨rfl,rfl⟩

theorem cross_fits (p : Masks) : Fits (cross p) ↔ Fits p := by
  have h₁ := opposite_majority p.1
  have h₂ := opposite_majority p.2
  have h₃ := opposite_doubles p.1
  have h₄ := opposite_doubles p.2
  have hs := shore_size p.1
  change (majority (p.2ᶜ) + doubles (p.1ᶜ) ≤ (p.1ᶜ).card ∧
    doubles (p.2ᶜ) + majority (p.1ᶜ) ≤ (p.1ᶜ).card) ↔ Fits p
  unfold Fits
  omega

theorem cross_score (q : C22ProjectiveRoot) (p : Masks) :
    c22LiteralResidualSignedDeficit q (cross p) = c22LiteralResidualSignedDeficit q p :=
  (deficit_swap q (p.1ᶜ,p.2ᶜ)).trans (c22LiteralResidualSignedDeficit_compl q p.1 p.2)

/-- Signed residual deficit on admissible mask pairs and zero elsewhere. -/
@[expose] def restrictedScore (q : C22ProjectiveRoot) (p : Masks) : ℤ :=
  if Fits p then c22LiteralResidualSignedDeficit q p else 0

theorem cross_restricted (q : C22ProjectiveRoot) (p : Masks) :
    restrictedScore q (cross p) = restrictedScore q p := by
  by_cases hf : Fits p
  · rw [restrictedScore,restrictedScore,ite_eq_left hf,
      ite_eq_left ((cross_fits p).mpr hf),cross_score]
  · have he := mt (cross_fits p).mp hf
    rw [restrictedScore,restrictedScore,ite_eq_right hf,ite_eq_right he]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
