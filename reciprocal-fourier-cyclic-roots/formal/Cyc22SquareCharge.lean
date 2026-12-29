module

public import Cyc22SquareEdge
public import Cyc22LiteralResidualTransposeRank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Span.Defs

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

/-- The excess that is forced before computing any signed moments. -/
@[expose] def charge (p : Masks) : ℕ :=
  max (majority p.1 + doubles p.2 - p.2.card) (doubles p.1 + majority p.2 - p.2.card)

theorem charge_eq_zero {p : Masks} : charge p = 0 ↔ Fits p := by
  unfold charge Fits
  omega

/-- Restrict to one input parity. Two selected columns with the
same key are equal up to a scalar depending on their parity. -/
theorem pure_rank_le (q : C22ProjectiveRoot) (U V : Shore) (s : Fin 2) :
    (c22OrderedFourierMinor q (side U s) V).rank ≤ (V.image c22ActualSiteResidue).card := by
  let D := V.image c22ActualSiteResidue
  let M := c22OrderedFourierMinor q (side U s) V
  let G : ↥D → (↥(side U s) → ℂ) := fun r i =>
    c22ActualCRTPrimeRoot q ^ ((c22ActualSiteResidue i.val).val * r.val.val)
  have hle : Submodule.span ℂ (Set.range M.col) ≤ Submodule.span ℂ (Set.range G) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    let t : ↥D := ⟨c22ActualSiteResidue a.val,Finset.mem_image_of_mem _ a.property⟩
    let z : ℂ := (-1 : ℂ) ^ (s.val * (c22ActualSiteParity a.val).val)
    have he : M.col a = z • G t := by
      funext i
      change c22OrderedFourierMinor q (side U s) V i a = z * G t i
      have hi : c22ActualSiteParity i.val = s := (Finset.mem_filter.mp i.property).2
      rw [c22OrderedFourierMinor_entry,c22ActualPositiveEntry_crt,hi]
    rw [he]
    exact Submodule.smul_mem _ z (Submodule.subset_span (Set.mem_range_self t))
  have hc := finrank_range_le_card (R := ℂ) G
  rw [Fintype.card_coe] at hc
  rw [← Matrix.finrank_span_range_col]
  exact (Submodule.finrank_mono hle).trans hc

theorem row_pressure (q : C22ProjectiveRoot) (U V : Shore) :
    (majority U : ℤ) + doubles V ≤ (V.card : ℤ) + loss q (sites (U,V)) := by
  have h (s : Fin 2) :
      ((keys U s).card : ℤ) + doubles V ≤ (V.card : ℤ) + loss q (sites (U,V)) := by
    have hsub : Below (side U s,V) (U,V) :=
      ⟨Finset.filter_subset _ _,Finset.Subset.refl _⟩
    have hmono := loss_mono q (sites_subset.mpr hsub)
    rw [loss_sites q (side U s,V)] at hmono
    dsimp only at hmono
    have hr := pure_rank_le q U V s
    rw [distinct_residues] at hr
    have hv : (V.image residue).card ≤ V.card := Finset.card_image_le
    rw [key_count]
    unfold doubles
    omega
  have h₀ := h 0
  have h₁ := h 1
  rw [← key_majority]
  omega

/-- Both one-parity obstructions, with the correct additive
offset between the residual nullities before and after transposing. -/
theorem charge_le_loss (q : C22ProjectiveRoot) (p : Masks) :
    (charge p : ℤ) ≤ loss q (sites p) := by
  obtain ⟨U,V⟩ := p
  have ha := row_pressure q U V
  have hb := row_pressure q V U
  have hc := loss_nonneg q (sites (U,V))
  rw [loss_sites q (V,U), c22OrderedFourierMinor_rank_swap q U V] at hb
  rw [loss_sites q (U,V)] at ha hc ⊢
  unfold charge
  dsimp only at ha hb hc ⊢
  omega

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
