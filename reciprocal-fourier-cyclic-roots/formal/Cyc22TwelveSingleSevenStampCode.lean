module

public import Cyc22TwelveSingleSevenWords
public import Cyc22TwelveAgree
public import Cyc22TwelveOrdinaryCount

/-! Disjoint code: ordinary signs have the four omitted labels as a parameter; moved signs have
  only their two bits and centre. -/

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
namespace SingleSeven

open Legendre.Kary.Signed.Laurent.FourierNewton

/-- Code distinguishing ordinary signed words from translated words. -/
abbrev StampCode := (Fin 2 × ↥ordinary) ⊕ Moved

/-- Omitted row keys specified by a word code. -/
@[expose] noncomputable def omittedKeys : StampCode → Finset K
  | .inl a => a.2.val
  | .inr _ => agree

/-- Sign word decoded from the ordinary or translated case. -/
@[expose] noncomputable def word : StampCode → K → ℂ
  | .inl a => plainWord a.1
  | .inr m => movedWord m

theorem omitted_size_of_code (t : StampCode) : (omittedKeys t).card = 4 := by
  cases t with
  | inl a => exact (ordinary_mem.mp a.2.property).1
  | inr _ => exact agree_size

theorem word_polar (t : StampCode) : Polar (word t) := by
  cases t with
  | inl a => exact plain_polar a.1
  | inr m => exact moved_polar m

theorem word_good (t : StampCode) : ∃ (k : K) (a : ℂ), GoodSign (word t) k a := by
  cases t with
  | inl a => exact ⟨0,bit a.1,plain_good a.1⟩
  | inr m => exact ⟨m.1.val,bit m.2.1,moved_good m⟩

theorem word_unique {t u : StampCode} (hc : omittedKeys t = omittedKeys u)
    (he : ∀ v : K, v ≠ 0 → word t v = word u v) : t = u := by
  cases t with
  | inl a =>
    cases u with
    | inl b =>
      have hb := (distinct_centre (plain_good a.1) (plain_good b.1) he).2
      exact congrArg Sum.inl (Prod.ext (DoubleIndex.bit_unique hb) (Subtype.ext hc))
    | inr n => exact False.elim (different_words a.1 n he)
  | inr m =>
    cases u with
    | inl b => exact False.elim (different_words b.1 m (fun v hv => (he v hv).symm))
    | inr n => exact congrArg Sum.inr (moved_unique (m := m) (n := n) he)

end SingleSeven
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
end
