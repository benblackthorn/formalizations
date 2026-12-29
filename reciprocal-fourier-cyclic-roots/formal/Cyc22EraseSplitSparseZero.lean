module

public import Cyc22EraseSplitShiftRows

public section

/- The original k=10 nested (7,3) against disjoint (5,5)
   support test. The two bit choices are explicit. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quintic
open scoped BigOperators Classical
open Dyad
open Trace
open Quartic

variable {q : ℂ} {A V : Finset G} {x : G → ℂ}

theorem no_shared (hq : IsPrimitiveRoot q 22) (cv : V.card = 10) (cw : (Aᶜ).card = 10)
    (one : ExactSupport x V) (two : ExactSupport (wave q x) Aᶜ)
    (b d : Bool) (short : (layer V b).card = 3) (freq : (layer Aᶜ d).card = 5)
    (u : (paired V).card = 3) (v : (paired Aᶜ).card = 0) : False := by
  have hx := present (A := A) one two
  have part := partition A
  have zero : (shared A).card = 0 := v
  obtain ⟨k,miss⟩ := Finset.card_pos.mp (show 0 < (vacant A).card by linarith only [part,cw,zero])
  let h : F := k
  have pair := moved_halves (A := A) cw d freq v h miss
  obtain ⟨r⟩ := triple short
  have sites : layer V b = {r.a,r.b,r.c} := three_set short r.ha r.hb r.hc r.ab r.ac r.bc
  have keep (s : F) (hit : s ∈ layer V b) : entry q x b h s ≠ 0 :=
    mul_ne_zero (chi_ne hq _) ((one _).mpr ((in_layer V b s).mp hit))
  have sum : entry q x b h r.a + entry q x b h r.b + entry q x b h r.c = 0 :=
    (three_read hq hx b r.a r.b r.c r.ab r.ac r.bc sites h).symm.trans
      (empty_key hq hx b h miss)
  have bits := other_bit V b
  have holes : ((layer V (!b))ᶜ).card = 4 := by
    rw [Finset.card_compl,Fintype.card_fin]
    have seven : (layer V (!b)).card = 7 := by linarith only [bits,short,cv]
    rw [seven]
  have inside := nested V b short u
  have away (y : F) (hy : y ∈ (layer V (!b))ᶜ) :
      r.a ≠ y ∧ r.b ≠ y ∧ r.c ≠ y := by
    have out : y ∉ layer V b := fun hit => Finset.mem_compl.mp hy (inside hit)
    exact ⟨fun e => out (e ▸ r.ha),fun e => out (e ▸ r.hb),fun e => out (e ▸ r.hc)⟩
  refine no_rows hq pair holes r.ab r.ac r.bc away _ _ _
    (keep r.a r.ha) (keep r.b r.hb) (keep r.c r.hc) sum ?_
  intro y hy
  have m := Finset.mem_compl.mp hy
  exact shifted_row hq hx v b d r.a r.b r.c h r.ab r.ac r.bc sites y m
    (fun hit => m (inside hit))

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quintic
end
