module

public import Cyc22L198CutCharge

public section

namespace RF.CyclicRootRoles.At22.Literal
open scoped BigOperators Classical
open Cyc22.LengthInterface (Lines roster freqZeros Transversality)
open Cyc22.LengthInterface.Erasure.Moving (u0 radialData)
open Cyc22.LengthInterface.Erasure.Moving.Patch (Choice)
open RF.CyclicRootRoles.At22.FixChart (speed)
noncomputable section
attribute [local irreducible] roster labels
variable {H : Weight} {k : ↥(roster zeta)} {h w a : Vec} {r : Mask}
open Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer.Residue
  (originalPair rightPair literal_mark literal_frequency)

/- All charts whose actual two pivots are admissible. The witness for
   the inner statement is the point of the full special fibre. -/
theorem chart_exists (tr : Transversality zeta) (good : charged H)
    (r : Mask) (hr : r ∈ labels) (i : G) (hi : i ∉ r.1) (m : Mark) (hm : selected r m) :
    ∃ z : Pair, atBoundary H i m z ∧ reads z r ∧ localUnitLength H i m z := by
  obtain ⟨k,e⟩ : ∃ k : ↥(roster zeta), address k.val = r :=
    ⟨⟨address r,(labels_iff r).mp hr⟩, reverse_address r⟩
  subst r
  obtain ⟨h,w,a,data⟩ := data_at tr k
  rcases m with l | j
  · let c := pinChoice (k := k) H good.1 data.1 i hi l hm
    have rate : speed c = H := same_speed (k := k) H good.1 data.1 i hi l hm
    obtain ⟨atZ,readZ,_,_,one⟩ := literal_mark c data (regular_charge c good rate)
    rw [rate] at atZ one
    exact ⟨originalPair c, atZ, readZ, one⟩
  have first : k.val.1.card = 11 := ((live_address _).mp k.property).1
  obtain ⟨l,hl⟩ := Finset.card_pos.mp (show 0 < k.val.1.card by rw [first]; decide)
  let c := pinChoice (k := k) H good.1 data.1 i hi l hl
  have rate : speed c = H := same_speed (k := k) H good.1 data.1 i hi l hl
  have nj := available (k := k) data.1 (j := j) hm
  obtain ⟨atZ,readZ,_,_,one⟩ := literal_frequency c j data (regular_charge c good rate) nj
  rw [rate] at atZ one
  exact ⟨rightPair c j, atZ, readZ, one⟩

theorem all_charts (tr : Transversality zeta) (good : charged H)
    (r : Mask) (hr : r ∈ labels) (i : G) (hi : i ∉ r.1) (m : Mark) (hm : selected r m) :
    ∃! z : Pair, atBoundary H i m z ∧ reads z r := by
  obtain ⟨z,atZ,readZ,_⟩ := chart_exists tr good r hr i hi m hm
  exact fixed_gauge hr atZ readZ

theorem length_of_label (tr : Transversality zeta) (good : charged H)
    {i : G} {m : Mark} {z : Pair} (point : atBoundary H i m z)
    (hr : r ∈ labels) (readZ : reads z r) : localUnitLength H i m z := by
  have hi : i ∉ r.1 := by
    intro mem
    have eq : z.1 i = 0 := (time_form i z.1).symm.trans ((readZ.1 (.inl i)).mpr mem)
    exact one_ne_zero (point.1.symm.trans eq)
  have hm : selected r m :=
    (readZ.2 m).mp (fun e => one_ne_zero (point.2.1.symm.trans e))
  obtain ⟨y,atY,readY,one⟩ := chart_exists tr good r hr i hi m hm
  simp only [labels, Finset.mem_filter] at hr
  have eq := same_pair hr.2 point atY readZ readY
  rwa [eq]

theorem remaining_iff (tr : Transversality zeta) (good : charged H) :
    labelledSpecial H ↔
    ∀ (i : G) (m : Mark) (z : Pair), atBoundary H i m z → ∃ r ∈ labels, reads z r := by
  constructor
  · intro ok i m z point
    exact (ok.2 i m z point).1.exists
  intro all_read
  refine ⟨all_charts tr good, ?_⟩
  intro i m z point
  obtain ⟨r,hr,rd⟩ := all_read i m z point
  exact ⟨fixed_label hr rd,length_of_label tr good point hr rd⟩

end
end RF.CyclicRootRoles.At22.Literal
