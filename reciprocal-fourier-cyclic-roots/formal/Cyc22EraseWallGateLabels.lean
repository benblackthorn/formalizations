module

public import Cyc22EraseWallEqual
public import Cyc22EraseWallPacket

public section

/- Recover every gate from the two actual bit masks. No list of
   marked rows, orientation witness, or test vector is supplied. -/
open Cyc22.Shared93 renaming cyclic → period

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Tiny
open scoped Classical
open Cyc22Tiny11

variable {A V : Finset G} {q : ℂ}

private def readKey : Cyc22Tiny11.F ≃ Key where
  toFun := Picks.key
  invFun i := (i.val : Cyc22Tiny11.F)
  left_inv := by
    exact (by decide : ∀ a : Cyc22Tiny11.F, ((Picks.key a).val : Cyc22Tiny11.F) = a)
  right_inv := by
    exact (by decide : ∀ i : Key, Picks.key (i.val : Cyc22Tiny11.F) = i)

private theorem on_key (V : Finset G) (b : Bool) (t : Cyc22Tiny11.F) :
    marked V b t ↔ readKey t ∈ layer V b := (in_layer V b (Picks.key t)).symm

private theorem away_from_origin (A : Finset G) (b : Bool)
    (lo : 2 ≤ (layer A b).card) :
    ∃ t : Cyc22Tiny11.F, t ≠ 0 ∧ marked A b t := by
  by_contra no
  have sub : layer A b ⊆ {readKey 0} := by
    intro i hi
    obtain ⟨t,rfl⟩ := readKey.surjective i
    rw [Finset.mem_singleton]
    by_contra ne
    exact no ⟨t,fun e => ne (congrArg readKey e),(on_key A b t).mpr hi⟩
  have cap := Finset.card_le_card sub
  rw [Finset.card_singleton] at cap
  exact (by decide : ¬ (2:ℕ) ≤ 1) (lo.trans cap)

theorem actual_gate (ca : A.card = 11) (empty : (paired A).card = 0)
    (wide : 2 ≤ Receipt.minoritySize A) :
    ∃ p : Cyc22Tiny11.F → Bool, TwoHits.SplitMask p ∧ ∀ a, marked A (p a) a := by
  have no := (Receipt.size_eleven ca).2.1.trans empty
  unfold Receipt.minoritySize at wide
  let p : Cyc22Tiny11.F → Bool := fun a => decide (marked A true a)
  obtain ⟨i,ni,hi⟩ := away_from_origin A true (wide.trans (min_le_right _ _))
  obtain ⟨j,nj,hj⟩ := away_from_origin A false (wide.trans (min_le_left _ _))
  have denied : ¬marked A true j := by
    intro both
    have mem : readKey j ∈ paired A :=
      Finset.mem_inter.mpr ⟨(on_key A false j).mp hj,(on_key A true j).mp both⟩
    have pos : 0 < (paired A).card := Finset.card_pos.mpr ⟨_,mem⟩
    exact (ne_of_gt pos) empty
  refine ⟨p,⟨i,j,ni,nj,by simp [p,hi,denied]⟩,?_⟩
  intro a
  by_cases hit : marked A true a
  · simp [p,hit]
  · have miss : marked Aᶜ true a := Finset.mem_compl.mpr hit
    have found : marked A false a :=
      Split.Disjoint.other_zero no true (readKey a) ((on_key Aᶜ true a).mp miss)
    simpa [p,hit] using found

theorem actual_pair (one : (paired V).card = 1) :
    ∃ s : Cyc22Tiny11.F, ∀ t, marked V false t ∧ marked V true t ↔ t = s := by
  obtain ⟨i,mem⟩ := Finset.card_pos.mp (show 0 < (paired V).card by rw [one]; decide)
  have singleton : paired V = {i} := by
    have k := Finset.card_erase_add_one mem
    rw [one] at k
    have er : (paired V).erase i = ∅ := Finset.card_eq_zero.mp (Nat.succ.inj k)
    exact (Finset.insert_erase mem).symm.trans (by rw [er]; rfl)
  obtain ⟨s,rfl⟩ := readKey.surjective i
  refine ⟨s,?_⟩
  intro t
  rw [on_key,on_key,← Finset.mem_inter]
  change readKey t ∈ paired V ↔ t = s
  rw [singleton,Finset.mem_singleton]
  exact ⟨fun e => readKey.injective e,fun e => congrArg readKey e⟩

theorem actual_hole (cv : V.card = 11) (one : (paired V).card = 1) :
    ∃ l : Cyc22Tiny11.F, ¬marked V false l ∧ ¬marked V true l := by
  obtain ⟨l,r⟩ := actual_pair (V := Vᶜ) ((Receipt.size_eleven cv).2.1.trans one)
  obtain ⟨a,b⟩ := (r l).mpr rfl
  exact ⟨l,Finset.mem_compl.mp a,Finset.mem_compl.mp b⟩

theorem single_kill {κ : Type} [Field κ] (P : Place κ) (hq : IsPrimitiveRoot q 22)
    (ca : A.card = 11) (cv : V.card = 11) (wide : 2 ≤ Receipt.minoritySize A)
    (empty : (paired A).card = 0) (one : (paired V).card = 1) : K q A V = ⊥ := by
  obtain ⟨p,split,selected⟩ := actual_gate ca empty wide
  obtain ⟨s,rep⟩ := actual_pair one
  obtain ⟨l,hole⟩ := actual_hole cv one
  have inj : Function.Injective (Int.castRingHom ℂ) := by
    intro a b h
    change (a : ℂ) = (b : ℂ) at h
    exact Int.cast_injective h
  refine le_antisymm ?_ bot_le
  intro x hx
  change x = 0
  by_contra nx
  obtain ⟨off,rows⟩ := kernel_rows hq hx
  exact vector_ne nx (Cyc22Tiny11.Orbit.single_injective P
    (Int.castRingHom ℂ) inj (Int.castRingHom κ) (q^12) (period hq) (nontrivial_key hq)
    split selected rep hole (vector x) off rows)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Tiny
end
