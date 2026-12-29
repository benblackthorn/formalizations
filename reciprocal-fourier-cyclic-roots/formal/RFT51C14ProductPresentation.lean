module

public import RFT41LogDirectReverse
public import Mathlib.Data.ZMod.Basic

public section

/- The fourteen polynomial generators in their displayed order.
   The zero slot is product-one, never a sum of empty words. -/
noncomputable section
namespace CyclicLocalizationFragment.LogChart.ProductFourteen
open scoped BigOperators

/-- One product row and thirteen cyclic sum rows. -/
abbrev Row := Option (Fin 13)

/-- Index zero for the product row and the length for each cyclic sum. -/
def slot : Row → ZMod 14
  | none => 0
  | some h => ((h.val+1 : ℕ) : ZMod 14)

theorem number (h : Fin 13) : (slot (some h)).val=h.val+1 := by
  change (((h.val+1 : ℕ) : ZMod 14)).val=h.val+1
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (Nat.succ_lt_succ h.isLt)]

theorem nonzero (h : Fin 13) : slot (some h)≠0 := by
  intro n
  have p := number h
  rw [n,ZMod.val_zero] at p
  exact (Nat.succ_ne_zero h.val) p.symm

theorem indexing : Function.Bijective slot := by
  constructor
  · intro i j p
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some k => exact (nonzero k p.symm).elim
    | some h =>
      cases j with
      | none => exact (nonzero h p).elim
      | some k =>
        have w := congrArg (fun i : ZMod 14 => i.val) p
        change (slot (some h)).val=(slot (some k)).val at w
        rw [number,number] at w
        have e : h=k := Fin.ext (Nat.succ.inj w)
        rw [e]
  · intro k
    by_cases n : k=0
    · exact ⟨none,n.symm⟩
    have l := ZMod.val_lt k
    have p : k.val≠0 := by
      intro t
      apply n
      apply ZMod.val_injective 14
      simpa only [ZMod.val_zero] using t
    cases hv : k.val with
    | zero => exact (p hv).elim
    | succ j =>
      have hj : j < 13 := by omega
      let a : Fin 13 := ⟨j, hj⟩
      refine ⟨some a, ZMod.val_injective 14 ?_⟩
      exact (number a).trans hv.symm

variable {A : Type*} [CommRing A]

/-- Product minus one or a cyclic sum of consecutive products at length fourteen. -/
@[expose] def relation (u : ZMod 14 → A) : Row → A
  | none => (∏ i : ZMod 14, u i)-1
  | some h => ∑ i : ZMod 14, ∏ a ∈ Finset.range (h.val+1), u (i+(a : ZMod 14))

theorem read (u : ZMod 14 → A) (j : Row) :
    relation u j=words u (slot j) := by
  cases j with
  | none => rw [relation,slot,words,ite_eq_left rfl]
  | some h => rw [relation,words,ite_eq_right (nonzero h),number]; rfl

theorem relation_ideal (u : ZMod 14 → A) :
    Ideal.span (Set.range (relation u))=equations (words u) := by
  have r : Set.range (relation u)=Set.range (words u) := by
    ext p
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨slot j,(read u j).symm⟩
    · rintro ⟨k,rfl⟩
      obtain ⟨j,rfl⟩ := indexing.2 k
      exact ⟨j,read u j⟩
  rw [r]; rfl

/-- Ideal of the displayed length-fourteen product and sum equations. -/
@[expose] def displayed : Ideal (PolyRaw 14) :=
  Ideal.span (Set.range (relation (fun i : ZMod 14 => (MvPolynomial.X i : PolyRaw 14))))

theorem displayed_eq : displayed=equations (words (letters 14)) :=
  relation_ideal (letters 14)

end CyclicLocalizationFragment.LogChart.ProductFourteen
