module

public import Cyc22SquareFullCover
public import Cyc22SquareForced
import Mathlib.Data.Finset.Image

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

/-- Cardinality outside the larger parity layer. -/
@[expose] def bandMinority (U : Shore) : ℕ := U.card - majority U

private theorem width_read (U : Shore) :
    majority U = max (c22OrbitWidth U 0) (c22OrbitWidth U 1) := by
  have h₀ : ∀ i : Fin 22, c22OrbitParity i = 0 ↔ i.val % 2 = 0 := by decide
  have h₁ : ∀ i : Fin 22, c22OrbitParity i = 1 ↔ ¬ i.val % 2 = 0 := by decide
  unfold majority c22OrbitWidth
  refine congrArg₂ max (congrArg Finset.card ?_) (congrArg Finset.card ?_)
  · apply Finset.ext
    intro i
    rw [Finset.mem_filter,Finset.mem_filter,h₀]
  · apply Finset.ext
    intro i
    rw [Finset.mem_filter,Finset.mem_filter,h₁]

theorem minority_move (g : C22OrbitMotion) (p : ZMod 2) (U : Shore) :
    bandMinority (c22OrbitMove g p U) = bandMinority U := by
  rw [bandMinority,bandMinority,c22OrbitMove_card,width_read,width_read,
    c22OrbitWidth_move,c22OrbitWidth_move]
  have ht : ∀ k : ZMod 2, k = 0 ∨ k = 1 := by decide
  rcases ht p with rfl | rfl
  · rw [sub_zero,sub_zero]
  · rw [sub_self,show (0 : ZMod 2) - 1 = 1 by decide,max_comm]

private theorem residue_count (U : Shore) :
    (U.image c22OrbitResidue).card = (U.image residue).card := by
  have he : ZMod.val ∘ c22OrbitResidue = residue := by
    funext i
    exact (show ∀ k : Fin 22, (c22OrbitResidue k).val = residue k by decide) i
  rw [← Finset.card_image_of_injective (U.image c22OrbitResidue) (ZMod.val_injective 11),
    Finset.image_image,he]

theorem doubles_move (g : C22OrbitMotion) (p : ZMod 2) (U : Shore) :
    doubles (c22OrbitMove g p U) = doubles U := by
  let H (x : ZMod 11) := (g.1 : ZMod 11) * x + g.2
  have hinj : Function.Injective H := by
    intro x y h
    change (g.1 : ZMod 11) * x + g.2 = (g.1 : ZMod 11) * y + g.2 at h
    have hm := congrArg (fun t : ZMod 11 => (↑(g.1⁻¹) : ZMod 11) * t) (add_right_cancel h)
    simpa only [Units.inv_mul_cancel_left] using hm
  have he : c22OrbitResidue ∘ c22OrbitEmbed g p = H ∘ c22OrbitResidue :=
    funext (c22OrbitMoveSite_residue g p)
  rw [doubles,doubles,c22OrbitMove_card,← residue_count,← residue_count,
    c22OrbitMove,Finset.map_eq_image,Finset.image_image,he,← Finset.image_image,
    Finset.card_image_of_injective _ hinj]

/-- Use the strict directed orientation with the actual row and column
masks. In particular a parity tie across shores is not doubled. -/
abbrev BandVisit (p : Masks) : Prop :=
  doubles p.2 < bandMinority p.1 ∧ bandMinority p.1 < bandMinority p.2

/-- Loss at visited band pairs and zero elsewhere. -/
@[expose] def bandLoss (q : C22ProjectiveRoot) (p : Masks) : ℤ :=
  if BandVisit p then loss q (sites p) else 0

theorem band_loss_move (q : C22ProjectiveRoot) (g h : C22OrbitMotion)
    (a b : ZMod 2) (U V : Shore) :
    bandLoss q (c22OrbitMove g a U,c22OrbitMove h b V) = bandLoss q (U,V) := by
  simp only [bandLoss,BandVisit,doubles_move,minority_move,loss_sites,
    c22OrbitMove_card,c22OrderedFourierMinor_rank_move]

theorem band_loss_cell (q : C22ProjectiveRoot) {T p : Masks} (hp : p ∈ bandBlock T) :
    bandLoss q p = bandLoss q T := by
  obtain ⟨U,V⟩ := T
  obtain ⟨X,Y⟩ := p
  change (X,Y) ∈ fullCell U ×ˢ fullCell V at hp
  obtain ⟨hX,hY⟩ := Finset.mem_product.mp hp
  obtain ⟨g,a,rfl⟩ := full_move hX
  obtain ⟨h,b,rfl⟩ := full_move hY
  exact band_loss_move q g h a b U V

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
