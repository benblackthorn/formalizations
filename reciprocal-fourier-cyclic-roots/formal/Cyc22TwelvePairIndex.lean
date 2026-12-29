module

public import Cyc22TwelveSite
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

namespace DoubleIndex

/-- The row code keeps the actual majority parity and the unordered two minority keys.
    The column code keeps the doubled key, the unordered nonzero relative holes
    and the overall sign encoded by its parity bit. -/
abbrev Pairs := ↥(Finset.powersetCard 2 (Finset.univ : Finset K))
/-- Pairs of nonzero missing offsets. -/
abbrev Holes := ↥(Finset.powersetCard 2 ((Finset.univ : Finset K).erase 0))
/-- Row address pairing the majority side with a residue pair. -/
abbrev Row := Fin 2 × Pairs
/-- Column address giving the double, two holes and a sign bit. -/
abbrev Col := K × Holes × Fin 2

theorem pair_size (s : Pairs) : s.val.card = 2 :=
  (Finset.mem_powersetCard.mp s.property).2

theorem hole_size (h : Holes) : h.val.card = 2 :=
  (Finset.mem_powersetCard.mp h.property).2

theorem hole_zero (h : Holes) : 0 ∉ h.val := by
  intro h₀
  exact (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp h.property).1 h₀)).1 rfl

theorem row_size : Fintype.card Row = 110 := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Finset.card_powersetCard,
    Finset.card_univ,show Fintype.card K = 11 by simp [K,ZMod.card]]; decide

theorem col_size : Fintype.card Col = 990 := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,
    Finset.card_powersetCard,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,show Fintype.card K = 11 by simp [K,ZMod.card]]; decide

/-- Sites selected by a set of residues for each parity. -/
@[expose] def material (D : Fin 2 → Finset K) : Shore :=
  Finset.univ.filter fun i => residue i ∈ D (parity i)

theorem slices (D : Fin 2 → Finset K) (e : Fin 2) : keys (material D) e = D e := by
  ext x
  rw [mem_keys]
  change site e x ∈ material D ↔ _
  simp [material,residue_site,parity_site]

theorem by_keys {U V : Shore} (h : ∀ e, keys U e = keys V e) : U = V := by
  ext i
  have he : residue i ∈ keys U (parity i) ↔ residue i ∈ keys V (parity i) := by rw [h]
  rw [mem_keys,mem_keys] at he
  change site (parity i) (residue i) ∈ U ↔ site (parity i) (residue i) ∈ V at he
  rwa [site_of_coord] at he

theorem fork (b e : Fin 2) : b = e ∨ b = opp e := by
  have := opp_ne e
  omega

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming parity_cases → bits

theorem signed_bit (b : Fin 2) : bit b = 1 ∨ bit b = -1 := by
  rcases bits b with rfl | rfl
  · exact Or.inl bit_zero
  · exact Or.inr bit_one

theorem bit_unique : Function.Injective bit := by
  intro b e h
  rcases bits b with rfl | rfl <;> rcases bits e with rfl | rfl
    <;> first | rfl | norm_num [bit_zero,bit_one] at h

theorem bit_surj {s : ℂ} (h : s = 1 ∨ s = -1) : ∃ b, bit b = s :=
  h.elim (fun e => ⟨0,bit_zero.trans e.symm⟩) (fun e => ⟨1,bit_one.trans e.symm⟩)

theorem product_sign {x y : ℂ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x*y = 1 ∨ x*y = -1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

end DoubleIndex

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
