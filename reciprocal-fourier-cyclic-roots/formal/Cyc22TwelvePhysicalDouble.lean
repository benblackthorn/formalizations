module

public import Cyc22TwelveDot
public import Cyc22TwelveDouble
public import Cyc22TwelvePartition
import Mathlib.Data.Finset.Card

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

theorem RowFrame.read_majority {U : Shore} (r : RowFrame U) : majority U = 7 := by
  have h := r.major
  have hh := key_total U
  have hs := r.size
  have hm := key_majority U
  have e : r.e = 0 ∨ r.e = 1 := by omega
  rcases e with e | e <;> rw [e] at h <;> omega

theorem ColumnFrame.read_double {V : Shore} (c : ColumnFrame V) : doubles V = 1 := by
  rw [← key_inter, c.doubled, Finset.card_singleton]

theorem ColumnFrame.read_total {V : Shore} (c : ColumnFrame V) : V.card = 10 := by
  have h := Finset.card_union_add_card_inter (keys V 0) (keys V 1)
  rw [key_total, key_inter, c.read_double] at h
  have hh := congrArg Finset.card c.missing
  have hpair : ({c.a,c.b} : Finset K).card = 2 :=
    Finset.card_eq_two.mpr ⟨c.a,c.b,c.apart,rfl⟩
  rw [Finset.card_compl, hpair] at hh
  have ht : Fintype.card K = 11 := by simp [K,ZMod.card]
  change Fintype.card K - _ = 2 at hh
  omega

theorem physical_slots (q : C22ProjectiveRoot) {U V : Shore}
    (r : RowFrame U) (c : ColumnFrame V) :
    (c22OrderedFourierMinor q U V).rank < U.card ↔
    doubled q r.omissions (c.left r.w) (c.right r.w) (c.bias r.w) := by
  rw [r.original_rank c q, r.row_equations c q]
  unfold doubled
  simp_rw [c.both_signs r.unit q]

/-- Two-wave relation on the omitted row residues. -/
@[expose] def fourRows (q : C22ProjectiveRoot) {U V : Shore}
    (r : RowFrame U) (c : ColumnFrame V) : Prop :=
  ∃ d e : ℂ, ∀ x ∈ r.omissions,
    dual q (c.bias r.w) x - dual q (c.bias r.w) (x-1) =
      d * phase q (-(x*c.left r.w)) + e * phase q (-(x*c.right r.w))

theorem original_four_iff (q : C22ProjectiveRoot) {U V : Shore}
    (r : RowFrame U) (c : ColumnFrame V) :
    (c22OrderedFourierMinor q U V).rank < U.card ↔ fourRows q r c := by
  obtain ⟨hl,hr,he⟩ := c.separated r.unit
  exact (physical_slots q r c).trans
    (double_four_point q (C := r.omissions) (by rw [r.omitted_size]; decide)
      hl hr he (c.bias r.w))

/-- No free frame or presumed census: both charts are reconstructed from the actual pair. -/
theorem physical_double_iff (q : C22ProjectiveRoot) (p : Masks) :
    p ∈ branch q 7 1 ↔ Fits p ∧
      ∃ (r : RowFrame p.1) (c : ColumnFrame p.2), fourRows q r c := by
  rw [mem_branch, mem_active]
  constructor
  · rintro ⟨⟨hu,hv,hf,hr,_⟩,hm,hd⟩
    obtain ⟨r⟩ := row_frame hu hm
    obtain ⟨c⟩ := column_frame hv hd
    exact ⟨hf,r,c,(original_four_iff q r c).mp hr⟩
  · rintro ⟨hf,r,c,hw⟩
    exact ⟨⟨r.size,c.read_total,hf,(original_four_iff q r c).mpr hw,
      by rw [r.read_majority]; decide⟩,r.read_majority,c.read_double⟩

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
