module

public import Order25FifthCensusStatement
public import Order25UnionDomains
import Order25FifthCensusImages

/-! Count classes by comparing representatives across the union of eligible cells. -/

public section

namespace LegendrePairs.Order25.FifthCensus.Solution

open scoped Classical

open Order25.RowIncidence.Physical (Counted UnionDeck)

/-- The auxiliary code is used only for equality. Its size does not
    enter this test. Both cells are evaluated on *all* eligible squares. -/
theorem same_on_union {R : Square → Square → Prop} {n : ℕ}
    (whole : Counted R (fun H : UnionDeck => H.val) n)
    (H K : Square) (h : eligible H) (k : eligible K) :
    (fun L => eligible L ∧ R H L) = (fun L => eligible L ∧ R K L) ↔ R H K := by
  obtain ⟨C,f,_,key,_⟩ := whole
  let a : UnionDeck := ⟨H,h⟩
  let b : UnionDeck := ⟨K,k⟩
  constructor
  · intro e
    have own : eligible K ∧ R K K := ⟨k,(key b b).mp rfl⟩
    have cross : eligible K ∧ R H K := Eq.mpr (congrFun e K) own
    exact cross.2
  · intro e
    have eq := (key a b).mpr e
    funext L
    apply propext
    constructor
    · rintro ⟨l,r⟩
      let d : UnionDeck := ⟨L,l⟩
      exact ⟨l,(key b d).mp (eq.symm.trans ((key a d).mpr r))⟩
    · rintro ⟨l,r⟩
      let d : UnionDeck := ⟨L,l⟩
      exact ⟨l,(key a d).mp (eq.trans ((key b d).mpr r))⟩

theorem by_count {R : Square → Square → Prop} {X : Type} {m n : ℕ}
    (P : Square → Prop) (read : X → Square)
    (whole : Counted R (fun H : UnionDeck => H.val) m)
    (part : Counted R read n)
    (live : ∀ x, eligible (read x)) (inside : ∀ x, P (read x))
    (cover : ∀ H, P H → ∃ x, read x=H) :
    Nat.card (Catalogue P (fun H K => eligible K ∧ R H K)) = n := by
  obtain ⟨C,f,onto,key,hc⟩ := part
  let cell : Square → Square → Prop := fun H K => eligible K ∧ R H K
  have same (x y : X) : cell (read x) = cell (read y) ↔ f x = f y :=
    (same_on_union whole _ _ (live x) (live y)).trans (key x y).symm
  obtain ⟨e,_⟩ := compare_images P cell read inside cover f onto same
  exact (Nat.card_congr e).trans hc

end LegendrePairs.Order25.FifthCensus.Solution
