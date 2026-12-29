module

public import BHP12ClockLifts
public import BHP12ClockImage

public section

/- Faithfulness of the two simultaneous clock copies. The test inputs
   are original labels (exception at 1), not a reindexed word chosen
   separately for each residue. No group size is assumed here. -/
namespace Butson.DirectionLaw.Exceptional.Words.Sync
open Butson.DirectionLaw.Exceptional.Clock

private theorem drift_nil : (record []).travel = 0 := by
  rw [record_nil]; rfl

private theorem drift_cons (w : Letter) (xs : List Letter) :
    (record (w :: xs)).travel = (record xs).travel + w.val := by
  rw [record_cons]; rfl

/- The rightmost letter acts first. A single trace of the slope
   therefore uses the accumulated shift of the suffix at each step. -/
/-- Track the slope through a word, accounting for the accumulated displacement of its suffix. -/
private def traceSlope : List Letter → F → F → F → F
  | [], _, _, d => d
  | w :: xs, a, j, d =>
    face a w.val (j-(record xs).travel) (traceSlope xs a j d)

private theorem follow (xs : List Letter) (a j h d : F) (hh : h ≠ 0) :
    run xs (place a j h d) =
      place a (j-(record xs).travel) h (traceSlope xs a j d) := by
  induction xs with
  | nil =>
    have sub : ∀ b : F, b-0 = b := by decide
    rw [drift_nil,sub]; rfl
  | cons w xs ih =>
    have shift : ∀ i v u : F, i-v-u = i-(v+u) := by decide
    simp only [run,ih,single _ _ _ _ _ w.property hh,shift,drift_cons]; rfl

private theorem trace_zero (xs : List Letter) (a j : F) : traceSlope xs a j 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons w xs ih =>
    rw [traceSlope,ih]
    simp only [face,(zero_fixed a w.val).1,(zero_fixed a w.val).2,ite_self]

private theorem unit_index : ∀ l h : F, h ≠ 0 → ∃ j : F, j*h = l := by decide

private theorem still_slot (a j h : F) : place a j h 0 = (a,j*h,h,0) := by
  have z : ∀ u v : F, u+v*0 = u := by decide
  have c : ∀ u : F, C u 1 0 = 0 := by decide
  simp only [place,z,c,ite_self]

theorem zero_slope (xs : List Letter) (t l h : F) (hh : h ≠ 0) :
    run xs (t,l,h,0) = (t,l-(record xs).travel*h,h,0) := by
  obtain ⟨j,hj⟩ := unit_index l h hh
  have sub : ∀ i v u : F, (i-v)*u = i*u-v*u := by decide
  have e := follow xs t j h 0 hh
  rw [trace_zero,still_slot,still_slot,sub,hj] at e
  exact e

private theorem flat_letter (w : Letter) (t l d : F) :
    act pi0 w.val (t,l,0,d) = (pi0 l (pi0 l t - w.val*d),l,0,d) := by
  have stay : ∀ b c : F, b-c*0 = b := by decide
  have undo : ∀ b c : F, b-(b-c) = c := by decide
  simp only [act,stay,pi0_invol,undo,(scales w.val w.property d).1]

theorem zero_height (xs : List Letter) (t l d : F) :
    run xs (t,l,0,d) = (pi0 l (pi0 l t - (record xs).travel*d),l,0,d) := by
  induction xs with
  | nil =>
    have stay : ∀ b c : F, b-0*c = b := by decide
    rw [drift_nil,stay,pi0_invol]; rfl
  | cons w xs ih =>
    have sub : ∀ b x y : F, b-x-y = b-(x+y) := by decide
    have add : ∀ x y d : F, (x+y)*d = x*d+y*d := by decide
    simp only [run,ih,flat_letter,pi0_invol,sub,drift_cons,add]

/- The same conjugator must work for every letter and for both arrival
   and departure. -/
private theorem intertwine (a b : F) (ρ : F → F)
    (he : ∀ w d : F, ρ (E a w d) = E b w (ρ d) ∧
                     ρ (depart a w d) = depart b w (ρ d))
    (xs : List Letter) (j d : F) :
    ρ (traceSlope xs a j d) = traceSlope xs b j (ρ d) := by
  induction xs with
  | nil => rfl
  | cons w xs ih =>
    have moveFace (i e : F) : ρ (face a w.val i e) = face b w.val i (ρ e) := by
      by_cases z : i = 0
      · simp only [face,ite_eq_left z,(he w.val e).2]
      by_cases m : i = w.val
      · simp only [face,ite_eq_right z,ite_eq_left m,(he w.val e).1]
      · simp only [face,ite_eq_right z,ite_eq_right m]
    change ρ (face a w.val (j-(record xs).travel) (traceSlope xs a j d)) =
      face b w.val (j-(record xs).travel) (traceSlope xs b j (ρ d))
    rw [moveFace,ih]

/-- Two words induce the same slope map at every site on the indicated branch. -/
private def AgreeAt (xs ys : List Letter) (a : F) : Prop :=
  ∀ j d : F, traceSlope xs a j d = traceSlope ys a j d

private theorem pull {xs ys : List Letter} (a b : F) (ρ : F → F)
    (inj : ∀ x y : F, ρ x = ρ y → x = y)
    (he : ∀ w d : F, ρ (E a w d) = E b w (ρ d) ∧
                     ρ (depart a w d) = depart b w (ρ d))
    (hb : AgreeAt xs ys b) : AgreeAt xs ys a := by
  intro j d
  apply inj
  rw [intertwine a b ρ he xs,intertwine a b ρ he ys,hb j (ρ d)]

private theorem all_copies {xs ys : List Letter} (h₂ : AgreeAt xs ys 2)
    (h₃ : AgreeAt xs ys 3) (a : F) : AgreeAt xs ys a := by
  have dbl : ∀ x y : F, 2*x = 2*y → x = y := by decide
  have minus : ∀ x y : F, Clock.neg x = Clock.neg y → x = y := by decide
  have h₀ := pull 0 2 (fun d => 2*d) dbl copy_zero h₂
  have h₁ := pull 1 0 Clock.neg minus copy_one h₀
  have h₄ := pull 4 2 Clock.neg minus copy_four h₂
  have five : ∀ i : F, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide
  rcases five a with rfl | rfl | rfl | rfl | rfl
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄

private theorem cover (t l h d : F) (hh : h ≠ 0) :
    ∃ a j u : F, place a j h u = (t,l,h,d) := by
  obtain ⟨j,hj⟩ := unit_index l h hh
  by_cases z : j = 0
  · have add : ∀ b c : F, b+0*c = b := by decide
    refine ⟨t,j,Ci t 1 d,?_⟩
    unfold place
    rw [hj,ite_eq_left z,(slopes t 1 d (by decide)).1,z,add]
  · have add : ∀ b c : F, b-c+c = b := by decide
    refine ⟨t-j*d,j,d,?_⟩
    unfold place
    rw [hj,ite_eq_right z,add]

private theorem recover_at (a j u v : F) (e : place a j 1 u = place a j 1 v) :
    u = v := by
  have k : (if j = 0 then C a 1 u else u) =
      (if j = 0 then C a 1 v else v) := congrArg (fun z : Slot => z.2.2.2) e
  by_cases z : j = 0
  · rw [ite_eq_left z,ite_eq_left z] at k
    have c := congrArg (Ci a 1) k
    rw [(slopes a 1 u (by decide)).2,(slopes a 1 v (by decide)).2] at c
    exact c
  · simpa only [ite_eq_right z] using k

private theorem decode_at {xs ys : List Letter} (a j d : F)
    (e : run xs (place a j 1 d) = run ys (place a j 1 d)) :
    (record xs).travel = (record ys).travel ∧ traceSlope xs a j d = traceSlope ys a j d := by
  rw [follow xs a j 1 d (by decide),follow ys a j 1 d (by decide)] at e
  have readShift : ∀ i b c : F, (i-b)*1 = (i-c)*1 → b = c := by decide
  have shift := readShift j (record xs).travel (record ys).travel
    (congrArg (fun z : Slot => z.2.1) e)
  rw [shift] at e
  exact ⟨shift,recover_at _ _ _ _ e⟩

/- Only forty test inputs: the same two copies, h = 1, all five
   starting clocks, and the four nonzero slopes. -/
/-- Compare two actions on forty modes with first frequency one and nonzero last frequency. -/
def probes (f g : Slot → Slot) : Prop :=
  ∀ j d : F, d ≠ 0 →
    f (place 2 j 1 d) = g (place 2 j 1 d) ∧ f (place 3 j 1 d) = g (place 3 j 1 d)

theorem of_probes {xs ys : List Letter} (test : probes (run xs) (run ys)) :
    run xs = run ys := by
  have shift := (decode_at (xs := xs) (ys := ys) 2 0 1 (test 0 1 (by decide)).1).1
  have read (a : F) (e : ∀ j d : F, d ≠ 0 →
      run xs (place a j 1 d) = run ys (place a j 1 d)) : AgreeAt xs ys a := by
    intro j d
    by_cases z : d = 0
    · subst d
      rw [trace_zero,trace_zero]
    · exact (decode_at (xs := xs) (ys := ys) a j d (e j d z)).2
  have h₂ := read 2 (fun j d hd => (test j d hd).1)
  have h₃ := read 3 (fun j d hd => (test j d hd).2)
  funext z
  obtain ⟨t,l,h,d⟩ := z
  by_cases hh : h = 0
  · subst h
    rw [zero_height,zero_height,shift]
  by_cases hd : d = 0
  · subst d
    rw [zero_slope xs t l h hh,zero_slope ys t l h hh,shift]
  obtain ⟨a,j,u,e⟩ := cover t l h d hh
  rw [← e,follow xs a j h u hh,follow ys a j h u hh,shift,all_copies h₂ h₃ a j u]

private theorem old_slot_eq (xs ys : List Letter) (z : Slot) :
    oldRun xs (oldSlot z) = oldRun ys (oldSlot z) ↔ run xs z = run ys z := by
  rw [to_original,to_original]
  constructor
  · intro h
    have k := congrArg newSlot h
    rw [(shifts (run xs z)).2,(shifts (run ys z)).2] at k
    exact k
  · exact fun h => congrArg oldSlot h

theorem faithful_original (xs ys : List Letter) :
    oldRun xs = oldRun ys ↔ probes (oldRun xs ∘ oldSlot) (oldRun ys ∘ oldSlot) := by
  constructor
  · intro e j d _
    exact ⟨congrFun e (oldSlot (place 2 j 1 d)),congrFun e (oldSlot (place 3 j 1 d))⟩
  · intro h
    have r : run xs = run ys := of_probes (xs := xs) (ys := ys) (fun j d hd =>
      ⟨(old_slot_eq xs ys _).mp (h j d hd).1,(old_slot_eq xs ys _).mp (h j d hd).2⟩)
    funext z
    have a := (old_slot_eq xs ys (newSlot z)).mpr (congrFun r _)
    rw [(shifts z).1] at a
    exact a

theorem record_iff (xs ys : List Letter) :
    oldRun xs = oldRun ys ↔ record xs = record ys := by
  constructor
  · intro h
    apply of_run_eq
    funext z
    exact (old_slot_eq xs ys z).mp (congrFun h _)
  · intro e
    apply (faithful_original xs ys).mpr
    intro j d _
    have a := observed xs j 1 d (by decide)
    have b := observed ys j 1 d (by decide)
    rw [e] at a
    exact ⟨(old_slot_eq xs ys _).mpr (a.1.trans b.1.symm),
      (old_slot_eq xs ys _).mpr (a.2.trans b.2.symm)⟩

end Butson.DirectionLaw.Exceptional.Words.Sync
