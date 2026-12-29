module

public import Cyc22SquareTideReducedGuards
public import Cyc22TideFastRows

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Fast

open Shared93 Shared93.Orbit Shared93.Dual Recovery Keel.Pair
open Cyc22.Eleven

/-- Odd physical residues come from the short layer. Even residues come
from the complement of the recorded vacancies in the long layer. -/
@[expose] def useSlot (y z i : ℕ) : Bool :=
  if Nat.beq (Nat.mod i 2) 1 then Nat.beq (Nat.mod (Nat.div y (Nat.pow 2 (Nat.mod i 11))) 2) 1
  else !(Nat.beq (Nat.mod (Nat.div z (Nat.pow 2 (Nat.mod i 11))) 2) 1)

/-- The positions selected by the two masks, in increasing order from zero to 21. -/
@[expose] def slots (y z : ℕ) : List ℕ :=
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21].filter (useSlot y z)

/-- Necessary test only. A different width passes without a calculation. -/
@[expose] def possible (y z n d : ℕ) : Bool :=
  let is := slots y z
  let js := slots n d
  !(Nat.beq is.length 10) || !(Nat.beq js.length 10) || maybeZero 10 (is.map (row js))

private theorem useSlot_iff (y z : ℕ) (s : Site) :
    useSlot y z s.val = true ↔ s ∈ bare (decode y, decode z) := by
  obtain ⟨b,x,rfl⟩ := address_cases s
  have bp : ∀ a t, Nat.mod (label a t).val 2 = digit a := by decide
  have ix : ∀ a t, Nat.mod (label a t).val 11 = t.val := by decide
  have hr := bed_read false (decode z)ᶜ (decode y)
  cases b
  · refine Iff.trans ?_ (hr.zero x).symm
    rw [useSlot, bp, ix]
    change (!(z / 2 ^ x.val % 2 == 1) = true) ↔ _
    simp [decode]
  · refine Iff.trans ?_ (hr.one x).symm
    rw [useSlot, bp, ix]
    change (y / 2 ^ x.val % 2 == 1) = true ↔ _
    simp [decode]

private theorem slots_queue (y z : ℕ) :
    slots y z = (queue (bare (decode y, decode z))).map (fun s => s.val) := by
  change List.filter (useSlot y z) (street.map (fun s => s.val)) = _
  rw [List.filter_map, queue]
  apply congrArg (List.map (fun s : Site => s.val))
  apply List.filter_congr
  intro s _
  exact Bool.eq_iff_iff.mpr ((useSlot_iff y z s).trans decide_eq_true_iff.symm)

private theorem slots_at {y z : ℕ} (h : (slots y z).length = 10) (i : Fin 10) :
    (slots y z)[i.val]'(h.symm ▸ i.isLt) = (pointAt (bare (decode y, decode z)) i).val := by
  have hu : (bare (decode y, decode z)).card = 10 := by
    rw [slots_queue, List.length_map, queue_size] at h
    exact h
  rw [pointAt, dite_eq_left (Recovery.inside hu i), List.get_eq_getElem]
  simp only [slots_queue, List.getElem_map]

private theorem ticket_mod (a : ℕ) : ticket a = ticket (a%22) := by
  have e : (-1 : ℤˣ)^a = (-1 : ℤˣ)^(a%22) := by
    calc
      _ = (-1 : ℤˣ) ^ (a%22 + 22 * (a/22)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add, pow_mul, show (-1 : ℤˣ)^22 = 1 by decide, one_pow, mul_one]
  simp only [ticket, e, Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 22)]

private theorem fieldValue_read (a : ℕ) :
    (fieldValue a : ZMod 90971) =
      (((ticket a).sign : ℤ) : ZMod 90971) * leftPlaces 0 ^ (ticket a).power.val := by
  have h : ∀ i : Fin 22, (fieldValue i.val : ZMod 90971) =
      (((ticket i.val).sign : ℤ) : ZMod 90971) * leftPlaces 0 ^ (ticket i.val).power.val := by
    decide +kernel
  have r : fieldValue (a % 22) = fieldValue a := by
    change Nat.mod (Nat.pow 52790 (a % 22 % 22)) 90971 = _
    rw [Nat.mod_mod]
    rfl
  rw [ticket_mod a, ← r]
  exact h ⟨_,Nat.mod_lt _ (by decide)⟩

private theorem readRow {y z n d : ℕ}
    (hr : (slots y z).length = 10) (hc : (slots n d).length = 10) (i j : Fin 10) :
    (entry (row (slots n d) ((slots y z)[i.val]'(hr.symm ▸ i.isLt))) j.val : ZMod 90971) =
      sample (ticketMatrix (bare (decode y, decode z)) (bare (decode n, decode d)))
        (leftPlaces 0) i j := by
  rw [row_entry _ (show j.val < (slots n d).length by rw [hc]; exact j.isLt),
    slots_at hr, slots_at hc, fieldValue_read]
  rfl

theorem of_initial {y z n d : ℕ}
    (h : initial ((decode y, decode z), (decode n, decode d)) = true) :
    possible y z n d = true := by
  let : Fact (Nat.Prime 90971) := ⟨Cyc22.Eleven.Fixture.prime90971⟩
  unfold possible
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_true']
  by_cases hr : (slots y z).length = 10
  · by_cases hc : (slots n d).length = 10
    · right
      have b : blank 10
          (sample (ticketMatrix (bare (decode y, decode z)) (bare (decode n, decode d)))
            (leftPlaces 0)) = true := h
      obtain ⟨w,hw,hu⟩ := (blank_dead _ _).mp b
      apply maybe_of_null hw
      intro x hx
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem ha
      constructor
      · intro j hj
        rw [row_entry _ (show j < (slots n d).length by omega)]
        exact fieldValue_lt _
      · let t : Fin 10 := ⟨i,by omega⟩
        have eq := congrFun hu t
        change (∑ j : Fin 10, sample (ticketMatrix (bare (decode y, decode z))
          (bare (decode n, decode d))) (leftPlaces 0) t j * w j) = 0 at eq
        refine Eq.trans (Finset.sum_congr rfl (fun j _ => ?_)) eq
        exact congrArg (fun u => u * w j) (readRow hr hc t j)
    · exact Or.inl (Or.inr (Bool.eq_false_iff.mpr (by rwa [Ne, Nat.beq_eq])))
  · exact Or.inl (Or.inl (Bool.eq_false_iff.mpr (by rwa [Ne, Nat.beq_eq])))

theorem of_catchTen {y z n d : ℕ}
    (h : catchTen ((decode y, decode z), (decode n, decode d)) = true) :
    possible y z n d = true := of_initial (Bool.and_eq_true_iff.mp h).1

end Cyc22.Rect.Grading.Regular.Tide.Coast.Fast
