module

public import BHP12ClockLifts
public import Mathlib.Logic.Equiv.Defs

public section

/- Zero shift and zero tag on the same synchronized two-copy word.
   Tagged alone would admit the constant-zero first map, so the
   physical preservation argument is essential. -/
namespace Butson.DirectionLaw.Exceptional.Words
open Butson.DirectionLaw.Exceptional.Isolation

private theorem moving (xs : List Letter) (i : F) :
    ∃ j d : F, d ≠ 0 ∧ run xs (Clock.place 2 i 1 1) = Clock.place 2 j 1 d := by
  induction xs with
  | nil => exact ⟨i,1,(by decide),rfl⟩
  | cons w xs ih =>
    obtain ⟨j,d,hd,e⟩ := ih
    refine ⟨j-w.val,face 2 w.val j d,?_,?_⟩
    · have h := Clock.four_slopes 2 w.val d w.property hd
      unfold face
      split
      · exact h.2
      split
      · exact h.1
      · exact hd
    · simp only [run,e]
      exact single 2 w.val j 1 d w.property (by decide)

theorem live_image {s : F} {x : Box} (hw : Word s x) (i : F) :
    (x i).1 1 ≠ 0 := by
  obtain ⟨xs,draw⟩ := hw
  obtain ⟨j,d,hd,e⟩ := moving xs i
  have nz : ∀ b u : F, u ≠ 0 → (Clock.place 2 b 1 u).2.2.2 ≠ 0 := by decide
  have z : ∀ b : F, (Clock.place 2 b 1 0).2.2.2 = 0 := by decide
  intro bad
  have step := (draw i 1 1 (by decide)).1
  rw [bad] at step
  exact nz j d hd ((congrArg (fun a : Slot => a.2.2.2) (e.symm.trans step)).trans (z _))

/-- Index a nonzero slope by its position in the list of four rays. -/
private def indexOfRay (d : F) : Fin 4 :=
  if d = 1 then 0 else if d = 2 then 1 else if d = 3 then 2 else 3

/-- Read the first local permutation at one to recover its Klein label at each site. -/
def kernelRead (x : Box) : F → Fin 4 := fun i => indexOfRay ((x i).1 1)

theorem kernel_read (v : F → Fin 4) : kernelRead (load v) = v := by
  have readback : ∀ u : Fin 4, indexOfRay (ray u 1) = u := by decide
  exact funext fun i => readback (v i)

private theorem central {f : F → F} (hf : f 1 ≠ 0)
    (h : ∀ u : Fin 4, ∀ d : F, f (ray u d) = ray u (f d)) (d : F) :
    f d = ray (indexOfRay (f 1)) d := by
  by_cases e : d = 0
  · subst d
    have fixed : ∀ b : F, ray 1 b = b → b = 0 := by decide
    have origin : ∀ u : Fin 4, ray u 0 = 0 := by decide
    exact (fixed (f 0) (h 1 0).symm).trans (origin _).symm
  have atOne : ∀ a : F, a ≠ 0 → ray (indexOfRay a) 1 = a := by decide
  have symmetry : ∀ a b : F, a ≠ 0 → b ≠ 0 →
      ray (indexOfRay a) b = ray (indexOfRay b) a := by decide
  calc
    f d = f (ray (indexOfRay d) 1) := congrArg f (atOne d e).symm
    _ = ray (indexOfRay d) (f 1) := h _ _
    _ = ray (indexOfRay (f 1)) d := symmetry d (f 1) e hf

theorem kernel_decode {x : Box} (hx : K x) (ht : Tagged x (fun _ => zeroQ)) :
    x = load (kernelRead x) := by
  apply box_ext
  intro i d
  have live := live_image (s := 0) (x := x) hx i
  exact ⟨central (f := (x i).1) live (ht.1 i) d, ht.2 i d⟩

theorem load_tag (v : F → Fin 4) : Tagged (load v) (fun _ => zeroQ) := by
  constructor
  · have commute : ∀ u w : Fin 4, ∀ d : F, ray u (ray w d) = ray w (ray u d) := by decide
    intro i u d
    exact commute (v i) u d
  · intro i d
    rfl

private theorem combine {v w : F → Fin 4} (hv : K (load v)) (hw : K (load w)) :
    K (load (fun i => mix (v i) (w i))) := by
  rw [← compose]
  exact closed hv hw

/-- Compose the five independently supported Klein actions at the given clock site. -/
private def packed (v : F → Fin 4) (i : F) : Fin 4 :=
  mix (atSlot 0 (v 0) i) (mix (atSlot 1 (v 1) i)
    (mix (atSlot 2 (v 2) i) (mix (atSlot 3 (v 3) i) (atSlot 4 (v 4) i))))

private theorem unpacked (v : F → Fin 4) : packed v = v := by
  have five : ∀ i : F, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide
  have zl : ∀ u : Fin 4, mix 0 u = u := by decide
  have zr : ∀ u : Fin 4, mix u 0 = u := by decide
  funext i
  rcases five i with rfl | rfl | rfl | rfl | rfl
  · exact zr (v 0)
  · change mix 0 (mix (v 1) 0) = v 1
    simp only [zl, zr]
  · change mix 0 (mix 0 (mix (v 2) 0)) = v 2
    simp only [zl, zr]
  · change mix 0 (mix 0 (mix 0 (mix (v 3) 0))) = v 3
    simp only [zl, zr]
  · change mix 0 (mix 0 (mix 0 (mix 0 (v 4)))) = v 4
    simp only [zl]

theorem load_word (v : F → Fin 4) : K (load v) := by
  have h : K (load (packed v)) :=
    combine (actual_isolation 0 (v 0)) (combine (actual_isolation 1 (v 1))
      (combine (actual_isolation 2 (v 2))
        (combine (actual_isolation 3 (v 3)) (actual_isolation 4 (v 4)))))
  rw [unpacked] at h
  exact h

/-- Identify zero-displacement records carrying trivial tags with five independent Klein labels. -/
def kernelEquiv : {x : Box // K x ∧ Tagged x (fun _ => zeroQ)} ≃ (F → Fin 4) where
  toFun x := kernelRead x.val
  invFun v := ⟨load v,load_word v,load_tag v⟩
  left_inv x := Subtype.ext (kernel_decode x.property.1 x.property.2).symm
  right_inv v := kernel_read v

end Butson.DirectionLaw.Exceptional.Words
