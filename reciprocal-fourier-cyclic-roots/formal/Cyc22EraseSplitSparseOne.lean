module

public import Cyc22EraseSplitEliminate

public section

/- The original one-shared output case k=10, b=3, d=5.
   All four actual long holes are short holes by the counted
   overlap u=3, not by a convention on the chart. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic
open scoped BigOperators Classical
open Dyad
open Trace

variable {q : ℂ} {A V : Finset G} {x : G → ℂ}

theorem nested (V : Finset G) (b : Bool) (size : (layer V b).card = 3)
    (u : (paired V).card = 3) : layer V b ⊆ layer V (!b) := by
  intro i hi
  by_contra out
  have sub : paired V ⊆ (layer V b).erase i := by
    intro j hj
    have asBit (d : Bool) : j ∈ layer V d := by
      cases d
      · exact (Finset.mem_inter.mp hj).1
      · exact (Finset.mem_inter.mp hj).2
    refine Finset.mem_erase.mpr ⟨?_,asBit b⟩
    intro e
    apply out
    rw [← e]
    exact asBit (!b)
  have low := Finset.card_le_card sub
  have high := Finset.card_erase_add_one hi
  linarith only [low,high,size,u]

theorem output_gap (d : Bool) (j : F) (hj : j ∈ vacant A) : j ∉ layer Aᶜ d := by
  have inside : j ∈ layer A d := by
    cases d
    · exact (Finset.mem_inter.mp hj).1
    · exact (Finset.mem_inter.mp hj).2
  exact fun bad => Finset.mem_compl.mp ((in_layer _ _ _).mp bad) ((in_layer _ _ _).mp inside)

theorem one_shared (hq : IsPrimitiveRoot q 22) (cv : V.card = 10) (cw : (Aᶜ).card = 10)
    (one : ExactSupport x V) (two : ExactSupport (wave q x) Aᶜ)
    (b d : Bool) (short : (layer V b).card = 3) (freq : (layer Aᶜ d).card = 5)
    (u : (paired V).card = 3) (v : (paired Aᶜ).card = 1) : False := by
  change (shared A).card = 1 at v
  have hx := present (A := A) one two
  have part := partition A
  obtain ⟨m,n,mn,slots⟩ := Finset.card_eq_two.mp
    (show (vacant A).card=2 by linarith only [part,cw,v])
  obtain ⟨h,hmem⟩ := Finset.card_pos.mp (show 0 < (shared A).card by rw [v]; decide)
  have hh : shared A = {h} := by
    have e := Finset.card_erase_add_one hmem
    have erase : (shared A).erase h = ∅ := Finset.card_eq_zero.mp (by linarith only [e,v])
    exact (Finset.insert_erase hmem).symm.trans (by rw [erase]; rfl)
  obtain ⟨r⟩ := triple short
  let p : Frame := ⟨r.a,r.b,r.c,m,n,r.ab,r.ac,r.bc,mn⟩
  have sites : layer V b = {p.a,p.b,p.c} := three_set short r.ha r.hb r.hc r.ab r.ac r.bc
  have third : component x b p.c ≠ 0 := (one _).mpr ((in_layer V b r.c).mp r.hc)
  have vm : p.m ∈ vacant A := by change m ∈ vacant A; rw [slots]; simp
  have vn : p.n ∈ vacant A := by change n ∈ vacant A; rw [slots]; simp
  have outm := output_gap d p.m vm
  have outn := output_gap d p.n vn
  have hit : h ∈ layer Aᶜ d := same_bit d h hmem
  have hm : (h:F) ≠ p.m := by intro e; apply outm; rw [← e]; exact hit
  have hn : (h:F) ≠ p.n := by intro e; apply outn; rw [← e]; exact hit
  let P := (layer Aᶜ d).erase h
  have card : P.card = 4 := by
    have e := Finset.card_erase_add_one hit
    unfold P
    linarith only [e,freq]
  have away (j : F) (hj : j ∈ P) : j ≠ h ∧ j ≠ p.m ∧ j ≠ p.n := by
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
    refine ⟨ne,?_,?_⟩
    · intro e; apply outm; rw [← e]; exact mem
    · intro e; apply outn; rw [← e]; exact mem
  have pair := other_bit V b
  have holes : ((layer V (!b))ᶜ).card = 4 := by
    rw [Finset.card_compl,Fintype.card_fin]
    have seven : (layer V (!b)).card = 7 := by linarith only [pair,cv,short]
    rw [seven]
  have formula (y : F) (hy : y ∈ (layer V (!b))ᶜ) :
      minor q p * stripe q x b d h + (2*component x b p.c) * test q p P h y = 0 := by
    have yl := Finset.mem_compl.mp hy
    exact measured hq hx b d p sites vm vn h hh y yl (fun e => yl (nested V b short u e))
  refine no_flat hq p h holes card hm hn away ?_
  intro y hy z hz
  apply mul_left_cancel₀ (mul_ne_zero (show (2:ℂ) ≠ 0 by norm_num) third)
  exact add_left_cancel ((formula y hy).trans (formula z hz).symm)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic
end
