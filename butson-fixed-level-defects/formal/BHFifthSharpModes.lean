module

public import BHFifthSharpStatement

import BHFifthTrace
import BHFifthOrbit
import BHP12ClockFaithful
import BHP12ModelOptimizer

/-! Both retained branches are invariant. The recovery theorem for the
original coordinates identifies a word action from its values there. -/

public section

namespace Butson.Fifth

open DirectionLaw.Exceptional DirectionLaw.Exceptional.Clock DirectionLaw.Exceptional.Words
open DirectionLaw.Exceptional.Words.Sync DirectionLaw.Optimizer

private theorem distinct : Function.Injective testAddress := by
  rintro ⟨a,i,d⟩ ⟨b,j,e⟩ h
  have q := congrArg newSlot h
  simp only [testAddress, (shifts _).2] at q
  have ij := congrArg (fun x : Slot => x.2.1) q
  change i * 1 = j * 1 at ij
  have u : ∀ x : F, x * 1 = x := by decide
  rw [u,u] at ij
  subst j
  have separate : ∀ a b : Bool, ∀ i : F, ∀ d e : Letter,
      place (if a then 2 else 3) i 1 d.val = place (if b then 2 else 3) i 1 e.val →
      a = b ∧ d = e := by decide
  obtain ⟨rfl,rfl⟩ := separate a b i d e q
  rfl

private theorem invariant (xs : List Letter) (x : TestMode) :
    ∃ y, oldRun xs (testAddress x) = testAddress y := by
  induction xs with
  | nil => exact ⟨x,rfl⟩
  | cons w xs ih =>
    obtain ⟨⟨b,j,d⟩,e⟩ := ih
    let a : F := if b then 2 else 3
    have nz : face a w.val j d.val ≠ 0 := by
      unfold face
      obtain ⟨l,r⟩ := four_slopes a w.val d.val w.property d.property
      split
      · exact r
      · split
        · exact l
        · exact d.property
    refine ⟨(b,j-w.val,⟨face a w.val j d.val,nz⟩),?_⟩
    change Clock.act colour w.val (oldRun xs (testAddress x)) = _
    rw [e]
    change Clock.act colour w.val (oldSlot (place a j 1 d.val)) =
      oldSlot (place a (j-w.val) 1 (face a w.val j d.val))
    rw [Clock.move, single a _ _ _ _ w.property (by decide)]

private theorem restricted (g : Address → Address) (hg : g ∈ image Quintic.J) :
    ∃ σ : Equiv.Perm TestMode, ∀ x, g (testAddress x) = testAddress (σ x) := by
  have inj := ((Fintype.bijective_iff_surjective_and_card g).2
    ⟨(Orbit.all _).onto hg,rfl⟩).1
  have maps (x : TestMode) : ∃ y, g (testAddress x) = testAddress y := by
    obtain ⟨xs,rfl⟩ := hg
    rw [literal, exceptional_word]
    exact invariant xs x
  let f (x : TestMode) := Classical.choose (maps x)
  have eq (x) : g (testAddress x) = testAddress (f x) := Classical.choose_spec (maps x)
  have live : Function.Injective f := by
    intro x y e
    apply distinct
    apply inj
    rw [eq,eq,e]
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨live,rfl⟩),eq⟩

private theorem detected (xs ys : List Letter)
    (e : ∀ x, oldRun xs (testAddress x) = oldRun ys (testAddress x)) :
    oldRun xs = oldRun ys := by
  have read (j : F) (d : Letter) (a : F) (ha : a = 2 ∨ a = 3) :
      run xs (place a j 1 d.val) = run ys (place a j 1 d.val) := by
    have test : oldRun xs (oldSlot (place a j 1 d.val)) =
        oldRun ys (oldSlot (place a j 1 d.val)) := by
      rcases ha with rfl | rfl
      · exact e (true,j,d)
      · exact e (false,j,d)
    rw [to_original, to_original] at test
    have h := congrArg newSlot test
    rwa [(shifts _).2, (shifts _).2] at h
  have clock := read 0 ⟨1,by decide⟩ 2 (Or.inl rfl)
  rw [(observed xs 0 1 1 (by decide)).1,(observed ys 0 1 1 (by decide)).1] at clock
  have travel : (record xs).travel = (record ys).travel := by
    have test : ∀ b c : F, (0-b)*1 = (0-c)*1 → b = c := by decide
    exact test _ _ (congrArg (fun x : Slot => x.2.1) clock)
  have readAll (j d a : F) (ha : a = 2 ∨ a = 3) :
      run xs (place a j 1 d) = run ys (place a j 1 d) := by
    by_cases hd : d = 0
    · subst d
      have zero : ∀ a j : F, place a j 1 0 = (a,j,1,0) := by decide
      rw [zero,zero_slope xs _ _ _ (by decide),zero_slope ys _ _ _ (by decide),travel]
    exact read j ⟨d,hd⟩ a ha
  apply (record_iff xs ys).2
  apply same travel
  apply box_ext
  intro j d
  have first := readAll j d 2 (Or.inl rfl)
  have last := readAll j d 3 (Or.inr rfl)
  obtain ⟨a,b⟩ := observed xs j 1 d (by decide)
  obtain ⟨c,f⟩ := observed ys j 1 d (by decide)
  rw [a,c,travel] at first
  rw [b,f,travel] at last
  have test : ∀ a i u v : F, place a i 1 u = place a i 1 v → u = v := by decide
  exact ⟨test _ _ _ _ first, test _ _ _ _ last⟩

/-- The cardinality and faithfulness refer to the same action on the 625 modes. -/
theorem forty_modes : FortyModes := by
  refine ⟨?_, distinct, restricted, ?_, ?_, by decide⟩
  · rw [Nat.card_eq_fintype_card]
    decide
  · rintro _ ⟨xs,rfl⟩ _ ⟨ys,rfl⟩ e
    rw [literal, exceptional_word] at e ⊢
    exact detected xs ys e
  · rw [literal,exceptional_orders.2]
    decide

end Butson.Fifth
