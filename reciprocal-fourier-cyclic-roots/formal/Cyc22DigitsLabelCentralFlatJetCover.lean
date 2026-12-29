module

public import Cyc22DigitsLabelCentralFlatJetFibres
public import Cyc22DigitsLabelCentralFlatJetLines
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases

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

/-- The 013 key 3 is not asserted to be constant. We can
discard it together with the one constant key 4, as no omitted
three-set fits in that pair. No extra direction is tested. -/
@[expose] def bypass : Bool → Keys
  | true => {5,8}
  | false => {3,4}

theorem bypass_two (e : Bool) : (bypass e).card = 2 := by cases e <;> decide

theorem anchor_lookup (e : Bool) (x : F) :
    x ∉ bypass e →
      ¬flat3 (zNormal (sketch e) x) ∧ ∃ i : Fin (nC e), x ∈ (cData e i).keys := by
  have hl := ZMod.val_lt x
  rw [← ZMod.natCast_zmod_val x]
  generalize x.val = n at hl ⊢
  cases e <;> interval_cases n <;> decide

/-- Column keys from an indexed entry under an affine map. -/
abbrev cBlock (e : Bool) (p : F × F) (i : Fin (nC e)) :=
  changeKeys p.1 p.2 (cData e i).keys

/-- Row keys from an indexed entry under an affine map. -/
abbrev rBlock (e : Bool) (p : F × F) (i : Fin (nR e)) :=
  changeKeys p.1 p.2 (rData e i).keys

/-- Union of triples contained in the transformed column blocks. -/
abbrev cSheet (e : Bool) (p : F × F) : Finset Keys :=
  Finset.univ.biUnion (fun i => triplesIn (cBlock e p i))

/-- Union of triples contained in the transformed row blocks. -/
abbrev rSheet (e : Bool) (p : F × F) : Finset Keys :=
  Finset.univ.biUnion (fun i => triplesIn (rBlock e p i))

variable {e : Bool} {p : F × F} {T : Keys}

theorem route_clean (hp : p ∈ routings e) : Clean (routed e p) :=
  move_clean p.1 (tilt_ne (routing hp)) (frame_clean e)

theorem c_move (hp : p ∈ routings e) (i : Fin (nC e)) :
    CProof (routed e p) (cBlock e p i) (cData e i).loss :=
  CProof.shift p.1 (tilt_ne (routing hp)) (c_geometry e i)

theorem r_move (hp : p ∈ routings e) (i : Fin (nR e)) :
    RProof (routed e p) (rBlock e p i) (rData e i).loss (rData e i).onC :=
  RProof.shift p.1 (tilt_ne (routing hp)) (r_geometry e i)

theorem c_exact (hp : p ∈ routings e) :
    T ∈ cSheet e p ↔ T ∈ trays ∧ Coupled (routed e p) T := by
  rw [cSheet,Finset.mem_biUnion]
  constructor
  · rintro ⟨i,_,hi⟩
    obtain ⟨hA,ht⟩ := Finset.mem_powersetCard.mp hi
    exact ⟨trays_mem.mpr ht,(c_move hp i).group hA⟩
  rintro ⟨ht,hC⟩
  have ha := tilt_ne (routing hp)
  have hh : (changeKeys p.1 p.2 (bypass e)).card < T.card := by
    rw [changeKeys,Finset.card_image_of_injective _ (change_inj p.1 ha),bypass_two,
      trays_mem.mp ht]; decide
  obtain ⟨w,hw,ho⟩ := Finset.exists_mem_notMem_of_card_lt_card hh
  obtain ⟨x,rfl⟩ : ∃ x, changeKey p.1 p.2 x = w := (changeEquiv p.1 ha).surjective w
  obtain ⟨hn,i,hi⟩ := anchor_lookup e x (mt (change_mem p.1 ha).mpr ho)
  have hz : normal (frame e) x ≠ 0 := by
    rw [← (sketch_honest e).direction x]
    exact mt (embed_flat _).mp hn
  have hm := ((move_normal p.1 p.2 (frame e) x).ne (C22Digits.Center.sign_ne ha)).mpr hz
  have hk : changeKey p.1 p.2 x ∈ cBlock e p i := (change_mem p.1 ha).mpr hi
  obtain ⟨r,hr,he,_⟩ := c_move hp i
  refine ⟨i,Finset.mem_univ _,Finset.mem_powersetCard.mpr ⟨?_,trays_mem.mp ht⟩⟩
  rw [← he] at hk ⊢
  rw [normal_focus hr hm hk]
  intro z hz'
  rw [normal_mem,normal_read]
  exact hC _ hw _ hz'

/-- One-way here; completeness uses the independent swapped count. -/
theorem r_sound (hp : p ∈ routings e) (h : T ∈ rSheet e p) :
    T ∈ trays ∧ RowLine (routed e p) T := by
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
  obtain ⟨hA,ht⟩ := Finset.mem_powersetCard.mp hi
  exact ⟨trays_mem.mpr ht,((r_move hp i).group (route_clean hp) ht hA).1⟩

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
