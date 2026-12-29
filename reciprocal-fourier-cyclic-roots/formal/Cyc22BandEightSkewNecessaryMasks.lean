module

import Cyc22RestLabels
public import Cyc22ZeroRepeatSkewScalarCertificates
public import Cyc22TwelvePairIndex

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Seed
  (affine_inj)

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows

open scoped BigOperators Classical
open AdjFold.Twelve (opp opp_ne)
open AdjFold.Twelve.DoubleIndex (material slices fork)
open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact

/-- Nonzero field scale in a skew chart. -/
abbrev SkewScale := {m : K // m ≠ 0}
/-- Skew column chart, parity, origin and scale. -/
abbrev SkewColumnTag := Fin 3 × Fin 2 × K × SkewScale
/-- Skew row parity, origin and scale index. -/
abbrev SkewRowTag := Fin 2 × K × Fin 5

/-- One representative from every nonzero undirected row scale in F11. -/
@[expose] def canonicalSkewStep (i : Fin 5) : K := (i.val+1 : ℕ)

theorem canonicalSkewStep_nonzero (i : Fin 5) : canonicalSkewStep i ≠ 0 := by
  revert i
  decide

theorem canonicalSkewStep_sign_unique (i j : Fin 5)
    (e : canonicalSkewStep i = canonicalSkewStep j ∨
      canonicalSkewStep i = -canonicalSkewStep j) : i = j := by
  revert i j
  decide

theorem canonicalSkewStep_sign_complete (r : K) (hr : r ≠ 0) :
    ∃ i : Fin 5, r = canonicalSkewStep i ∨ r = -canonicalSkewStep i := by
  revert r
  decide

private theorem chart_sizes (t : Fin 3) :
    (skewCChart t).card = 5 ∧ (skewNChart t).card = 3 ∧
      (∑ k ∈ skewCChart t,k) = 0 ∧ skewHalfGap t ≠ 0 := by
  revert t
  decide

/-- Only 3×3×10 relative nonzero multipliers. Distinct types do not
coincide and each exact original centered C has trivial stabilizer. -/
theorem skewCChart_scale_faithful (t t' : Fin 3) (m : K) (hm : m ≠ 0)
    (e : (skewCChart t).image (fun x => m*x) = skewCChart t') : t = t' ∧ m = 1 := by
  revert t t' m
  decide

/-- Affine image of the major skew column chart. -/
@[expose] def skewColumnMajor (t : Fin 3) (o m : K) : Finset K :=
  (skewCChart t).image (fun x => o+m*x)

/-- Affine image of the minor skew column chart. -/
@[expose] def skewColumnMinor (t : Fin 3) (o m : K) : Finset K :=
  (skewNChart t).image (fun x => o+m*x)

/-- Affine image of the five standard row omissions. -/
@[expose] def skewRowOmit (o r : K) : Finset K :=
  standardSkewRow.image (fun x => o+r*x)

/-- Two row residues separated symmetrically about the origin. -/
@[expose] def skewRowY (t : Fin 3) (o r : K) : Finset K :=
  {o+r*skewHalfGap t,o-r*skewHalfGap t}

/-- The original site map, keeping both original parity labels. -/
@[expose] def skewColumnShore (p : SkewColumnTag) : Shore :=
  material fun e => if e=p.2.1 then skewColumnMajor p.1 p.2.2.1 p.2.2.2.val
    else skewColumnMinor p.1 p.2.2.1 p.2.2.2.val

/-- Skew row sites assembled from omissions and the symmetric pair. -/
@[expose] def skewRowShore (t : Fin 3) (p : SkewRowTag) : Shore :=
  material fun e => if e=p.1 then (skewRowOmit p.2.1 (canonicalSkewStep p.2.2))ᶜ
    else skewRowY t p.2.1 (canonicalSkewStep p.2.2)

theorem skewColumn_major_read (t : Fin 3) (e : Fin 2) (o : K) (m : SkewScale) :
    keys (skewColumnShore (t,e,o,m)) e = skewColumnMajor t o m.val := by
  simp [skewColumnShore,slices]

theorem skewColumn_minor_read (t : Fin 3) (e e' : Fin 2) (o : K) (m : SkewScale)
    (hne : e' ≠ e) : keys (skewColumnShore (t,e,o,m)) e' = skewColumnMinor t o m.val := by
  simp [skewColumnShore,slices,hne]

theorem skewRow_major_read (t : Fin 3) (e : Fin 2) (o : K) (j : Fin 5) :
    keys (skewRowShore t (e,o,j)) e = (skewRowOmit o (canonicalSkewStep j))ᶜ := by
  simp [skewRowShore,slices]

theorem skewRow_minor_read (t : Fin 3) (e e' : Fin 2) (o : K) (j : Fin 5) (hne : e' ≠ e) :
    keys (skewRowShore t (e,o,j)) e' = skewRowY t o (canonicalSkewStep j) := by
  simp [skewRowShore,slices,hne]

theorem skewColumn_card_major (t : Fin 3) (o : K) (m : SkewScale) :
    (skewColumnMajor t o m.val).card = 5 := by
  rw [skewColumnMajor,Finset.card_image_of_injective _ (affine_inj o m.property)]
  exact (chart_sizes t).1

theorem skewColumn_card_minor (t : Fin 3) (o : K) (m : SkewScale) :
    (skewColumnMinor t o m.val).card = 3 := by
  rw [skewColumnMinor,Finset.card_image_of_injective _ (affine_inj o m.property)]
  exact (chart_sizes t).2.1

private theorem skewColumn_sum (t : Fin 3) (o : K) (m : SkewScale) :
    (∑ x ∈ skewColumnMajor t o m.val,x) = 5*o := by
  rw [skewColumnMajor,Finset.sum_image (affine_inj o m.property).injOn,
    Finset.sum_add_distrib,Finset.sum_const,(chart_sizes t).1,nsmul_eq_mul,
    ← Finset.mul_sum,(chart_sizes t).2.2.1,mul_zero,add_zero]; rfl

theorem skewColumnShore_injective : Function.Injective skewColumnShore := by
  rintro ⟨t,e,o,m⟩ ⟨t',e',o',m'⟩ eq
  have ee : e' = e := by
    by_contra ne
    have h := congrArg (fun U : Shore => (keys U e').card) eq
    rw [skewColumn_minor_read t e e' o m ne,skewColumn_major_read,
      skewColumn_card_minor,skewColumn_card_major] at h
    exact (by decide : (3 : ℕ) ≠ 5) h
  subst e'
  have major := congrArg (fun U : Shore => keys U e) eq
  rw [skewColumn_major_read,skewColumn_major_read] at major
  have oo : o=o' := by
    apply mul_left_cancel₀ (by decide : (5 : K) ≠ 0)
    have h := congrArg (fun C : Finset K => ∑ x ∈ C,x) major
    simpa only [skewColumn_sum] using h
  subst o'
  have normalized := congrArg (fun C : Finset K => C.image (fun x => (x-o)/m'.val)) major
  rw [skewColumnMajor,skewColumnMajor,Finset.image_image,Finset.image_image] at normalized
  have fL : (fun x : K => (o+m.val*x-o)/m'.val) = fun x => (m.val/m'.val)*x := by
    funext x
    rw [show o+m.val*x-o=m.val*x by ring,div_eq_mul_inv,div_eq_mul_inv]
    ring
  have fR : (fun x : K => (o+m'.val*x-o)/m'.val) = id := by
    funext x
    rw [show o+m'.val*x-o=m'.val*x by ring]
    change (m'.val*x)/m'.val = x
    field_simp [m'.property]
  change (skewCChart t).image (fun x : K => (o+m.val*x-o)/m'.val) =
    (skewCChart t').image (fun x : K => (o+m'.val*x-o)/m'.val) at normalized
  rw [fL,fR,Finset.image_id] at normalized
  obtain ⟨tt,ratio⟩ := skewCChart_scale_faithful t t' (m.val/m'.val)
    (div_ne_zero m.property m'.property) normalized
  have mm : m=m' := Subtype.ext (((div_eq_iff m'.property).mp ratio).trans (one_mul _))
  subst t'
  subst m'
  rfl

theorem skewRow_card_major (o : K) (j : Fin 5) :
    ((skewRowOmit o (canonicalSkewStep j))ᶜ).card = 6 := by
  rw [Finset.card_compl,skewRowOmit,Finset.card_image_of_injective _
      (affine_inj o (canonicalSkewStep_nonzero j)),ZMod.card,
      show standardSkewRow.card = 5 by decide]

private theorem skew_gap_ne (t : Fin 3) (j : Fin 5) :
    canonicalSkewStep j*skewHalfGap t ≠ 0 :=
  mul_ne_zero (canonicalSkewStep_nonzero j) (chart_sizes t).2.2.2

private theorem skewRow_endpoints_ne (t : Fin 3) (o : K) (j : Fin 5) :
    o+canonicalSkewStep j*skewHalfGap t ≠ o-canonicalSkewStep j*skewHalfGap t := by
  intro eq
  have z : (2 : K)*(canonicalSkewStep j*skewHalfGap t)=0 := by
    rw [← sub_eq_zero] at eq
    calc
      _ = (o+canonicalSkewStep j*skewHalfGap t)-(o-canonicalSkewStep j*skewHalfGap t) := by ring
      _ = _ := eq
  exact skew_gap_ne t j ((mul_eq_zero.mp z).resolve_left (by decide))

theorem skewRow_card_minor (t : Fin 3) (o : K) (j : Fin 5) :
    (skewRowY t o (canonicalSkewStep j)).card = 2 := by
  rw [skewRowY,Finset.card_insert_of_notMem
    (by simpa using skewRow_endpoints_ne t o j),Finset.card_singleton]

private theorem skewRow_sum_minor (t : Fin 3) (o : K) (j : Fin 5) :
    (∑ x ∈ skewRowY t o (canonicalSkewStep j),x) = 2*o := by
  rw [skewRowY,Finset.sum_insert (by simpa using skewRow_endpoints_ne t o j),Finset.sum_singleton]
  ring

theorem skewRowShore_injective (t : Fin 3) : Function.Injective (skewRowShore t) := by
  rintro ⟨e,o,j⟩ ⟨e',o',j'⟩ eq
  have ee : e'=e := by
    by_contra ne
    have h := congrArg (fun U : Shore => (keys U e').card) eq
    rw [skewRow_minor_read t e e' o j ne,skewRow_major_read,
      skewRow_card_minor,skewRow_card_major] at h
    exact (by decide : (2 : ℕ) ≠ 6) h
  subst e'
  have minor := congrArg (fun U : Shore => keys U (opp e)) eq
  rw [skewRow_minor_read t e _ o j (opp_ne e),skewRow_minor_read t e _ o' j' (opp_ne e)] at minor
  have oo : o=o' := by
    apply mul_left_cancel₀ (by decide : (2 : K) ≠ 0)
    have h := congrArg (fun Y : Finset K => ∑ x ∈ Y,x) minor
    simpa only [skewRow_sum_minor] using h
  subst o'
  have hit : o+canonicalSkewStep j*skewHalfGap t ∈ skewRowY t o (canonicalSkewStep j') := by
    rw [← minor,skewRowY]
    exact Finset.mem_insert_self _ _
  simp only [skewRowY,Finset.mem_insert,Finset.mem_singleton] at hit
  have slots : j=j' := by
    apply canonicalSkewStep_sign_unique
    rcases hit with h | h
    · exact Or.inl (mul_right_cancel₀ (chart_sizes t).2.2.2 (add_left_cancel h))
    · apply Or.inr
      apply mul_right_cancel₀ (chart_sizes t).2.2.2
      rw [neg_mul]
      exact add_left_cancel (by simpa only [sub_eq_add_neg] using h)
  subst j'
  rfl

/-- Joint column and row parameters for skew masks. -/
abbrev SkewMaskParam := SkewColumnTag × SkewRowTag

/-- Candidate mask pair for the prescribed skew charts. -/
@[expose] def skewNecessaryMaskOf (p : SkewMaskParam) : Masks :=
  (skewRowShore p.1.1 p.2,skewColumnShore p.1)

theorem skewNecessaryMaskOf_injective : Function.Injective skewNecessaryMaskOf := by
  rintro ⟨c,r⟩ ⟨c',r'⟩ eq
  have cc : c = c' := skewColumnShore_injective (congrArg Prod.snd eq)
  subst c'
  have rr : r = r' := skewRowShore_injective c.1 (congrArg Prod.fst eq)
  subst r'
  rfl

/-- This is the necessary G/H/J chart family; no positivity is built in. -/
@[expose] noncomputable def skewNecessaryMasks : Finset Masks :=
  Finset.univ.image skewNecessaryMaskOf

theorem skewNecessaryMasks_card : skewNecessaryMasks.card = 72600 := by
  rw [skewNecessaryMasks,Finset.card_image_of_injective _ skewNecessaryMaskOf_injective,
    Finset.card_univ]
  have units : Fintype.card SkewScale = 10 := by decide
  change Fintype.card ((Fin 3 × Fin 2 × K × SkewScale) × (Fin 2 × K × Fin 5)) = _
  norm_num [Fintype.card_prod,Fintype.card_fin,ZMod.card,units]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
