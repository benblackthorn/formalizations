module

public import Cyc22TwelveSingleSevenDot

/-! Exactly four missing majority coordinates exclude a dependence using only that shore. -/

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
namespace SingleSeven

open Legendre.Kary.Signed.Laurent.FourierNewton

variable {U V : Shore}

theorem from_rows (q : C22ProjectiveRoot) (r : RowFrame U) (c : Hole V)
    (h : dropRows (reduced q r c)) :
    Interpolates q r.omissions (stamp r c) := by
  obtain ⟨d,⟨i,hi⟩,hd⟩ := h
  let f : K → ℂ := fun x => if hx : x ∈ r.majorSites then d (.inl ⟨x,hx⟩) else 0
  have hf : ∀ x ∈ r.omissions, f x = 0 := by
    intro x hx
    exact dite_eq_right (Finset.mem_compl.mp (show x ∈ r.majorSitesᶜ from hx))
  have hm : ∀ k : ↥r.majorSites, d (.inl k) = f k.val := by
    intro k
    simp only [f, dite_eq_left k.property]
  have hfit := (all_entries q r c d f hf hm).mp hd
  refine ⟨f, -d (.inr false), -d (.inr true), ?_, hf, hfit⟩
  by_contra hnone
  have hzero : d (.inr false) = 0 ∧ d (.inr true) = 0 := by
    exact ⟨Classical.byContradiction fun hn => hnone (.inl (neg_ne_zero.mpr hn)),
      Classical.byContradiction fun hn => hnone (.inr (neg_ne_zero.mpr hn))⟩
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < r.omissions.card by rw [r.omitted_size]; decide)
  have hz : f = 0 := by
    refine no_major_only q f (hf x hx) ?_
    intro v hv
    rw [hfit v hv]
    simp [hzero.1, hzero.2]
  apply hi
  cases i with
  | inl k => simpa only [hz, Pi.zero_apply] using hm k
  | inr b =>
    cases b
    · simpa using hzero.1
    · simpa using hzero.2

theorem to_rows (q : C22ProjectiveRoot) (r : RowFrame U) (c : Hole V)
    (h : Interpolates q r.omissions (stamp r c)) : dropRows (reduced q r c) := by
  obtain ⟨f,a,b,hab,hf,hfit⟩ := h
  let d : r.Index → ℂ :=
    Sum.elim (fun i => f i.val) (fun t => if t then -b else -a)
  refine ⟨d, ?_, (all_entries q r c d f hf (fun _ => rfl)).mpr ?_⟩
  · rcases hab with ha | hb
    · exact ⟨.inr false, neg_ne_zero.mpr ha⟩
    · exact ⟨.inr true, neg_ne_zero.mpr hb⟩
  · intro v hv
    rw [hfit v hv]
    change _ = stamp r c v * (- -a + - -b * phase q v)
    rw [neg_neg, neg_neg]

theorem original_four (q : C22ProjectiveRoot) (r : RowFrame U) (c : Hole V) :
    (c22OrderedFourierMinor q U V).rank < U.card ↔
      Four q r.omissions (stamp r c) := by
  rw [rank_iff_reduced q r c, ← interpolate_iff]
  exact ⟨from_rows q r c, to_rows q r c⟩

end SingleSeven
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
end
