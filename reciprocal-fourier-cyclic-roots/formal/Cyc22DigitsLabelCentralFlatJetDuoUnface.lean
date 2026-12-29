module

public import Cyc22DigitsLabelCentralFlatJetDuoPlate

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace DuoPlate

variable {X Z : DuoPlate} {u v h k : F} {N : Keys} {y t : Labels}
  {q : C22ProjectiveRoot} {b c i j : Bool}

theorem Same.trans {W : DuoPlate} (a : Same X Z) (d : Same Z W) : Same X W := by
  obtain ⟨a₁,a₂,a₃,a₄,a₅⟩ := a
  obtain ⟨d₁,d₂,d₃,d₄,d₅⟩ := d
  exact ⟨a₁.trans d₁,a₂.trans d₂,a₃.trans d₃,a₄.trans d₄,a₅.trans d₅⟩

theorem Same.symm (a : Same X Z) : Same Z X := by
  obtain ⟨a₁,a₂,a₃,a₄,a₅⟩ := a
  exact ⟨a₁.symm,a₂.symm,a₃.symm,a₄.symm,a₅.symm⟩

theorem Same.mirror (a : Same X Z) : Same X.mirror Z.mirror := by
  obtain ⟨a₁,a₂,a₃,a₄,a₅⟩ := a
  exact ⟨a₂,a₁,a₄,a₃,a₅⟩

theorem restore_parts (X : DuoPlate) (b c : Bool) :
    X.face b c = (pairedRow b (Sites X.t) (Sites X.y),
      place c (X.gaps ∪ X.N)ᶜ (X.marks ∪ X.N)) := by
  simp [face,duoColumn,highSide,lowSide,gaps,marks]

theorem Same.place (a : Same X Z) (b c : Bool) : X.face b c = Z.face b c := by
  obtain ⟨a₁,a₂,a₃,a₄,a₅⟩ := a
  rw [restore_parts,restore_parts,a₁,a₂,a₃,a₄,a₅]

theorem Same.silent (a : Same X Z) (q : C22ProjectiveRoot)
    (hx : X.Cleanly) (hz : Z.Cleanly) : X.Silent ↔ Z.Silent := by
  rw [← rank _ q true true hx,← rank _ q true true hz,a.place]

theorem unink (m : Duo u v h k N) : lowSide u v N \ highSide h k N = N := by
  ext x
  rw [Finset.mem_sdiff,low_mem]
  constructor
  · rintro ⟨ha,hb⟩
    rcases ha with rfl|rfl|hn
    · exact False.elim (hb m.hi)
    · exact False.elim (hb m.rev.hi)
    exact hn
  exact fun hn => ⟨.inr (.inr hn),fun he => (high_mem.mp he).2.2 hn⟩

private theorem left_lt (hs : X.Cleanly) : (Sites X.y).card < ((Sites X.t)ᶜ).card := by
  rw [Finset.card_compl,ZMod.card,three_keys hs.1,three_keys hs.2.1]; decide

private theorem right_lt (hs : X.Cleanly) :
    (lowSide X.u X.v X.N).card < (highSide X.h X.k X.N).card := by
  have hh := hs.2.2.high
  rw [hs.2.2.sizes.1,hs.2.2.sizes.2]
  omega

/-- Equality of the two actual masks recovers both parity
choices, both triples, both marked pairs, and the sign set. -/
theorem unface (hx : X.Cleanly) (hz : Z.Cleanly) (he : X.face b c = Z.face i j) :
    b = i ∧ c = j ∧ Same X Z := by
  obtain ⟨hb,ht,hy⟩ := place_unique (d := b) (e := i) (left_lt hx) (left_lt hz)
    (congrArg Prod.fst he)
  obtain ⟨hc,ha,hd⟩ := place_unique (d := c) (e := j) (right_lt hx) (right_lt hz)
    (congrArg Prod.snd he)
  refine ⟨hb,hc,hy,?_,?_,?_,?_⟩
  · simpa only [compl_compl] using congrArg (fun s : Keys => sᶜ) ht
  · rw [marks,marks,← hx.2.2.doubles,← hz.2.2.doubles,ha,hd]
  · rw [gaps,gaps,← hx.2.2.holes,← hz.2.2.holes,ha,hd]
  exact (unink hx.2.2).symm.trans (by rw [ha,hd,unink hz.2.2])

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
