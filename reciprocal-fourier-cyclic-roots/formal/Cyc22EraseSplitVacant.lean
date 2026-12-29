module

public import Cyc22EraseSplitPrime

public section

/- Both vacant and repeated output keys are computed from A,
   the mask of forbidden output rows. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split
open scoped BigOperators Classical

variable {q : ℂ} {A V : Finset G} {x : G → ℂ}

/-- Keys lying in both of the two layers of A. -/
@[expose] def vacant (A : Finset G) := layer A false ∩ layer A true
/-- Keys lying in both parity layers of the complement of A. -/
@[expose] def shared (A : Finset G) := layer Aᶜ false ∩ layer Aᶜ true

theorem partition (A : Finset G) :
    (vacant A).card + (Aᶜ).card = 11 + (shared A).card := by
  have eqn : vacant A = (layer Aᶜ false ∪ layer Aᶜ true)ᶜ := by
    ext j
    simp [vacant,in_layer]
  have count := Finset.card_union_add_card_inter (layer Aᶜ false) (layer Aᶜ true)
  have bounded := Finset.card_le_univ (layer Aᶜ false ∪ layer Aᶜ true)
  have gc : Fintype.card Key = 11 := Fintype.card_fin _
  rw [gc] at bounded
  rw [eqn,Finset.card_compl,gc,split_card Aᶜ,shared]
  linarith only [Nat.sub_add_cancel bounded,count]

theorem empty_key (hq : IsPrimitiveRoot q 22) (hx : x ∈ K q A V)
    (b : Bool) (j : Key) (hj : j ∈ vacant A) :
    shortWave q (component x b) j = 0 := by
  obtain ⟨r,s⟩ := Finset.mem_inter.mp hj
  let l := shortWave q (component x false) j
  let d := shortWave q (component x true) j
  have plus : l+d=0 := by
    have h := hx.2 _ ((in_layer A false j).mp r)
    rw [physical_split hq] at h
    simpa [l,d] using h
  have neg : l+ -d=0 := by
    have h := hx.2 _ ((in_layer A true j).mp s)
    rw [physical_split hq] at h
    simpa [l,d] using h
  have dd : d=0 := by
    have e : 2*d=0 := by
      calc
        _ = (l+d)-(l+ -d) := by ring
        _ = 0 := by rw [plus,neg,sub_zero]
    exact (mul_eq_zero.mp e).resolve_left (by norm_num)
  have ll : l=0 := by rw [dd,add_zero] at plus; exact plus
  cases b
  · exact ll
  · exact dd

theorem vacancies_lt (hq : IsPrimitiveRoot q 22)
    (one : ExactSupport x V) (two : ExactSupport (wave q x) Aᶜ)
    (b : Bool) (pos : 0 < (layer V b).card) :
    (vacant A).card < (layer V b).card := by
  have hx := present (A := A) one two
  obtain ⟨i,hi⟩ := Finset.card_pos.mp pos
  by_contra small
  have van := key_zero hq (layer V b) (vacant A) (component x b)
    (on_bit hx b) (empty_key hq hx b) (Nat.le_of_not_gt small)
  exact ((one _).mpr ((in_layer V b i).mp hi)) (congrFun van i)

theorem other_bit (V : Finset G) (b : Bool) :
    V.card = (layer V b).card + (layer V (!b)).card := by
  cases b
  · exact split_card V
  · exact (split_card V).trans (Nat.add_comm _ _)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split
end
