module

public import Cyc22EraseFourPairCorners
public import Cyc22EraseFourPositionBound
public import Cyc22EraseWallEqual
public import Cyc22EraseSplitCounts
public import Cyc22EraseWallGateLabels
public import Cyc22EraseFlagsKernel
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Data.Finset.Card

public section

open Cyc22.Shared93 renaming cyclic → period

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Paley
open scoped BigOperators Classical
open Cyc22Tiny11 Cyc22Tiny11.Orbit.PairGate
open Split.Tiny

variable {q : ℂ} {A V : Finset G}

theorem paired_keys (two : (Split.paired V).card = 2) :
    ∃ s t : Cyc22Tiny11.F, s ≠ t ∧ ∀ i, twins (marked V) i ↔ i = s ∨ i = t := by
  obtain ⟨a,b,ab,e⟩ := Finset.card_eq_two.mp two
  refine ⟨Picks.residue a, Picks.residue b, ?_, ?_⟩
  · intro h
    have g := congrArg Picks.key h
    rw [Picks.key_residue,Picks.key_residue] at g
    exact ab g
  · intro i
    have l (j : Split.Key) : Picks.key i = j ↔ i = Picks.residue j := by
      constructor
      · intro h
        rw [← h,Picks.residue_key]
      · intro h
        rw [h,Picks.key_residue]
    rw [two_bits,e,Finset.mem_insert,Finset.mem_singleton,l,l]

theorem actual_marks (cv : V.card = 11) (two : doubled V = 2) :
    ∃ s t l m, Marks (marked V) s t l m := by
  obtain ⟨s,t,st,rep⟩ := paired_keys (V:=V) two
  have holes : (Split.paired Vᶜ).card = 2 := (size_eleven cv).2.1.trans two
  obtain ⟨l,m,lm,hole⟩ := paired_keys holes
  have h (i : Cyc22Tiny11.F) (hi : i = l ∨ i = m) :
      ¬ marked V false i ∧ ¬ marked V true i := by
    simpa only [twins,marked,Finset.mem_compl] using (hole i).mpr hi
  exact ⟨s,t,l,m,st,lm,rep,h l (Or.inl rfl),h m (Or.inr rfl)⟩

theorem annihilator (cv : V.card = 11) (ten : (subFourier q A V).rank = 10) :
    ∃ x : G → ℂ, x ≠ 0 ∧ x ∈ K q A V := by
  by_contra no
  have d : dim q A V = 0 :=
    (finrank_zero_iff_forall_zero (K := ℂ) (V := ↥(K q A V))).mpr (by
      intro x
      by_contra h
      exact no ⟨x.val,fun e => h (Subtype.ext e),x.property⟩)
  have h := read_rank q A V
  rw [ten,d,cv] at h
  exact (by decide : (10 : ℕ) + 0 ≠ 11) h

/-- Algebraic closure of the binary field for the Paley calculation. -/
abbrev Binary := AlgebraicClosure (ZMod 2)

/-- The same q supplies the entire signed packet via q^12. Place selection
is made once, before taking the two-hole determinant. -/
theorem actual_product (hq : IsPrimitiveRoot q 22) (ca : A.card = 11)
    (cv : V.card = 11) (empty : doubled A = 0) (two : doubled V = 2)
    (wide : 2 ≤ minoritySize A) (ten : (subFourier q A V).rank = 10) :
    ∃ (p : Cyc22Tiny11.F → Bool) (P : Place Binary) (s t l m : Cyc22Tiny11.F),
      TwoHits.SplitMask p ∧ (∀ i, marked A (p i) i) ∧ Marks (marked V) s t l m ∧
      TwoHits.value P.z p (s-l) * TwoHits.value P.z p (t-m) =
        TwoHits.value P.z p (t-l) * TwoHits.value P.z p (s-m) := by
  obtain ⟨p,split,selected⟩ := actual_gate (A:=A) ca empty wide
  obtain ⟨s,t,l,m,mark⟩ := actual_marks cv two
  obtain ⟨x,hx,f⟩ := annihilator cv ten
  obtain ⟨off,rows⟩ := kernel_rows hq f
  have inj : Function.Injective (Int.castRingHom ℂ) := by
    intro i j e
    exact Int.cast_injective (show (i : ℂ) = j from e)
  obtain ⟨Q⟩ := binary_place
  obtain ⟨Y,data⟩ := Orbit.packet (Int.castRingHom ℂ) inj (Int.castRingHom Binary)
    Q.two (q^12) (period hq) (nontrivial_key hq) (marked V) (marked A)
    (vector x) (vector_ne hx) off rows
  obtain ⟨P,eq⟩ := Cyc22Tiny11.Orbit.PairGate.descend Q data selected mark
  exact ⟨p,P,s,t,l,m,split,selected,mark,eq⟩

theorem actual_order (hq : IsPrimitiveRoot q 22) (ca : A.card = 11)
    (cv : V.card = 11) (empty : doubled A = 0) (two : doubled V = 2)
    (wide : 2 ≤ minoritySize A) (ten : (subFourier q A V).rank = 10) :
    ∃ (p : Cyc22Tiny11.F → Bool) (P : Place Binary),
      (∀ i, marked A (p i) i) ∧ (TwoHits.value P.z p 1)^33 = 1 := by
  obtain ⟨p,P,s,t,l,m,split,selected,mark,eq⟩ := actual_product hq ca cv empty two wide ten
  exact ⟨p,P,selected,determinant_order P split mark eq⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Paley
end
