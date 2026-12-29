module

public import Cyc22SquareEdgeTrims

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

/-- All inequalities are on the same ordered mask. The last two
would not follow in this form for zero loss. -/
theorem positive_bounds {q : C22ProjectiveRoot} {U V : Shore}
    (hm : U.card ≤ V.card) (hf : Fits (U,V)) (hl : 0 < loss q (sites (U,V))) :
    min (majority U) (majority V) + min (bandMinority U) (bandMinority V) ≤
      (c22OrderedFourierMinor q U V).rank ∧
    majority U + doubles V ≤ (c22OrderedFourierMinor q U V).rank ∧
    doubles U + majority V ≤ (c22OrderedFourierMinor q U V).rank := by
  have ht : Interior (U,V) := by
    by_contra hn
    rw [loss_sites,rank_of_edge q hf hn] at hl
    omega
  exact ⟨sorted_rank q U V,rank_edge_pair q hm hf ht⟩

private theorem arithmetic_bound {a b d e j r m n k : ℕ}
    (ha : a+b=m) (hb : b ≤ a) (hd : d+e=n) (he : e ≤ d)
    (hm : m ≤ n) (hk : k < m)
    (hs : min a d + min b e ≤ k) (h₁ : a+r ≤ k) (h₂ : j+d ≤ k) :
    n + 4 * (m-k) ≤ 2*m := by
  by_cases h : a ≤ d
  · have h' : e < b := by omega
    have h₃ : 3*m ≥ 2*n + 2*j + 4*(m-k) := by omega
    omega
  · have h' : b ≤ e := by omega
    have h₃ : m ≥ d + 2*(m-k) + r := by omega
    omega

/-- A positive fitting loss costs four units of 2m−n per dimension. -/
theorem loss_budget {q : C22ProjectiveRoot} {U V : Shore}
    (hm : U.card ≤ V.card) (hf : Fits (U,V)) (hl : 0 < loss q (sites (U,V))) :
    (V.card : ℤ) + 4 * loss q (sites (U,V)) ≤ 2 * U.card := by
  obtain ⟨ha,hb,_⟩ := split_numbers U
  obtain ⟨hd,he,_⟩ := split_numbers V
  obtain ⟨hs,h₁,h₂⟩ := positive_bounds hm hf hl
  rw [loss_sites] at hl ⊢
  dsimp only at hl ⊢
  have h := arithmetic_bound (k := (c22OrderedFourierMinor q U V).rank)
    ha hb hd he hm (by omega) hs h₁ h₂
  omega

/-- The only possible parameters of a failure of the cap on
a low simple shape. This is not a list of representative masks. -/
theorem cap_exception {q : C22ProjectiveRoot} {U V : Shore}
    (hs : SimpleShape U.card V.card) (hf : Fits (U,V))
    (hl : 1 < loss q (sites (U,V))) :
    U.card = 9 ∧ V.card = 10 ∧ majority U = 7 ∧ bandMinority U = 2 ∧
    majority V = 5 ∧ bandMinority V = 5 ∧ doubles V = 0 ∧ doubles U ≤ 2 := by
  have hp : 0 < loss q (sites (U,V)) := by omega
  have h := loss_budget hs.1 hf hp
  obtain ⟨h₀,h₁,h₂⟩ := positive_bounds hs.1 hf hp
  obtain ⟨ha,hb,hj⟩ := split_numbers U
  obtain ⟨hd,he,_⟩ := split_numbers V
  obtain ⟨hm,hn,h'⟩ := hs
  have hw : U.card = 9 ∧ V.card = 10 := by omega
  rw [loss_sites] at hl
  dsimp only at hl
  have hk : (c22OrderedFourierMinor q U V).rank ≤ 7 := by omega
  have hv : majority V = 5 := by omega
  omega

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
