module


public section

/- Positive coupled-mode letter with u = w = 1, in the original coordinates.
   Fin 5 arithmetic is modulo five. The exceptional fibre is 1, not 0. -/
namespace Butson.DirectionLaw.Exceptional

/-- Five digits with arithmetic modulo five. -/
abbrev F := Fin 5
/-- Row site, block label and two frequency digits indexing one of 625 modes. -/
abbrev Slot := F × F × F × F

/-- Swap zero and one in block one and leave every other block unchanged. -/
@[expose] def colour (l t : F) : F :=
  if l = 1 then (if t = 0 then 1 else if t = 1 then 0 else t) else t

theorem invol : ∀ l t : F, colour l (colour l t) = t := by decide

/-- Undo a frequency displacement in the coordinates of the current block. -/
@[expose] def seek (l t d : F) : F := colour l (colour l t - d)

/-- Identity-twist action on the four digits of a coupled Fourier mode. -/
@[expose] def T : Slot → Slot
  | (t,l,h,d) =>
    let s := seek l t d
    let k := l - h
    (s,k,h,colour k t - colour k s)

theorem step (t l h d : F) :
    T (t,l,h,d) = (seek l t d,l-h,h,colour (l-h) t - colour (l-h) (seek l t d)) :=
  rfl

/-- Five successive steps of the identity twist return the block coordinate to its start. -/
@[expose] def lap (x : Slot) : Slot := T (T (T (T (T x))))

private theorem unsubtract : ∀ x y : F, x - (x - y) = y := by decide
private theorem cancel : ∀ x y : F, x + y - y = x := by decide
private theorem back : ∀ x y : F, x - y - y - y - y - y = x := by decide
private theorem nextBack : ∀ x y : F, x - y - y - y - y = x + y := by decide
private theorem zeroSub : ∀ x : F, x - 0 = x := by decide

private theorem stay (l x d : F) :
    T (colour l x,l,0,d) = (colour l (x-d),l,0,d) := by
  simp only [step, seek, zeroSub, invol, unsubtract]

theorem flat (t l d : F) : lap (t,l,0,d) = (t,l,0,d) := by
  have loop (x : F) : lap (colour l x,l,0,d) = (colour l x,l,0,d) := by
    simp only [lap, stay, back]
  simpa only [invol] using loop (colour l t)

private theorem plain {l : F} (hl : l ≠ 1) (t : F) : colour l t = t := by
  simp only [colour, ite_eq_right hl]

/-- Outgoing slope when a step leaves the exceptional block at one. -/
private def slope (t d : F) : F := t - seek 1 t d

private theorem leave (t h d : F) (hout : 1-h ≠ 1) :
    T (t,1,h,d) = (t - slope t d,1-h,h,slope t d) := by
  simp only [step, plain hout, slope, unsubtract]

private theorem regular (t l h d : F) (a : l ≠ 1) (b : l-h ≠ 1) :
    T (t,l,h,d) = (t-d,l-h,h,d) := by
  simp only [step, seek, plain a, plain b, unsubtract]

private theorem arrive (t l h d : F) (a : l ≠ 1) (b : l-h = 1) :
    T (t,l,h,d) = (t-d,1,h,colour 1 t - colour 1 (t-d)) := by
  simp only [step, seek, b, plain a]

/-- Difference of the exceptional permutation across the displacement from the recovered site. -/
def bend (t d : F) : F :=
  colour 1 (t + slope t d) - colour 1 t

theorem bend_twice : ∀ t d : F, bend t (bend t d) = d := by decide

private theorem clockVisits : ∀ h : F, h ≠ 0 →
    1-h ≠ 1 ∧ 1-h-h ≠ 1 ∧ 1-h-h-h ≠ 1 ∧ 1-h-h-h-h ≠ 1 ∧ 1-h-h-h-h-h = 1 :=
  by decide

theorem firstLap (t h d : F) (hh : h ≠ 0) :
    lap (t,1,h,d) = (t,1,h,bend t d) := by
  obtain ⟨a,b,c,e,f⟩ := clockVisits h hh
  unfold lap
  rw [leave t h d a, regular _ _ _ _ a b, regular _ _ _ _ b c,
    regular _ _ _ _ c e, arrive _ _ _ _ e f, back, nextBack]; rfl

/-- Two complete laps return every starting position and slope at the given labels. -/
private def Closes (l h : F) : Prop := ∀ t d : F, lap (lap (t,l,h,d)) = (t,l,h,d)

private theorem advance {l h : F} (p : Closes l h) : Closes (l-h) h := by
  intro y d
  let x := colour (l-h) (d + colour (l-h) y)
  let e := colour l x - colour l y
  have hs : seek l x e = y := by simp only [seek, e, unsubtract, invol]
  have hd : colour (l-h) x - colour (l-h) y = d := by simp only [x, invol, cancel]
  have lift : T (x,l,h,e) = (y,l-h,h,d) := by rw [step, hs, hd]
  rw [← lift]
  exact congrArg T (p x e)

private theorem cover : ∀ l h : F, h ≠ 0 →
    l = 1 ∨ l = 1-h ∨ l = 1-h-h ∨ l = 1-h-h-h ∨ l = 1-h-h-h-h := by decide

theorem ten (x : Slot) : lap (lap x) = x := by
  obtain ⟨t,l,h,d⟩ := x
  by_cases hh : h = 0
  · subst h
    simp only [flat]
  have base : Closes 1 h := by
    intro a b
    rw [firstLap _ _ _ hh, firstLap _ _ _ hh, bend_twice]
  have atL : Closes l h := by
    rcases cover l h hh with rfl | rfl | rfl | rfl | rfl
    · exact base
    · exact advance base
    · exact advance (advance base)
    · exact advance (advance (advance base))
    · exact advance (advance (advance (advance base)))
  exact atL t d

end Butson.DirectionLaw.Exceptional
