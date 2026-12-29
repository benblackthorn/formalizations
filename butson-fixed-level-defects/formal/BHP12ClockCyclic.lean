module

public import BHP12ExceptionalLetter
public import Mathlib.SetTheory.Cardinal.Finite

public section

/- Positive unit one on the original slots. Recover the residue of the
   iterate from one fixed input; no permutation-group order assumed. -/
namespace Butson.DirectionLaw.Exceptional.Cyclic

/-- Mode whose orbit distinguishes all ten powers of the cyclic generator. -/
@[expose] def start : Slot := (2,1,1,1)

/-- Successive mode on the ten-cycle through the chosen initial mode. -/
def point (i : Fin 10) : Slot :=
  if i = 0 then (2,1,1,1) else if i = 1 then (0,0,1,2)
  else if i = 2 then (3,4,1,2) else if i = 3 then (1,3,1,2)
  else if i = 4 then (4,2,1,2) else if i = 5 then (2,1,1,2)
  else if i = 6 then (1,0,1,1) else if i = 7 then (0,4,1,1)
  else if i = 8 then (4,3,1,1) else (3,2,1,1)

/-- Recover the position on the ten-cycle from its fibre and last frequency. -/
def readPoint (z : Slot) : Fin 10 :=
  let l := z.2.1
  let d := z.2.2.2
  if l = 1 then (if d = 1 then 0 else 5)
  else if l = 0 then (if d = 2 then 1 else 6)
  else if l = 4 then (if d = 2 then 2 else 7)
  else if l = 3 then (if d = 2 then 3 else 8)
  else if d = 2 then 4 else 9

theorem edge : ∀ i : Fin 10, T (point i) = point (i+1) := by decide
theorem read_point : ∀ i : Fin 10, readPoint (point i) = i := by decide

private theorem cases10 : ∀ i : Fin 10, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨
    i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by decide

private theorem tick (i : Fin 10) (x : Slot) :
    T^[i.val] (T x) = T^[(i+1).val] x := by
  rcases cases10 i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact ten x

private theorem commute (n : ℕ) (x : Slot) : T^[n] (T x) = T (T^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (T x)

theorem read_orbit (i : Fin 10) : T^[i.val] start = point i := by
  have nextMark (j : Fin 10) (h : T^[j.val] start = point j) :
      T^[(j+1).val] start = point (j+1) := by
    rw [← tick j start,commute,h,edge]
  have a : T^[(0 : Fin 10).val] start = point 0 := rfl
  have b := nextMark 0 a
  have c := nextMark 1 b
  have d := nextMark 2 c
  have e := nextMark 3 d
  have f := nextMark 4 e
  have g := nextMark 5 f
  have h := nextMark 6 g
  have j := nextMark 7 h
  have k := nextMark 8 j
  rcases cases10 i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  · exact f
  · exact g
  · exact h
  · exact j
  · exact k

theorem covers (n : ℕ) : ∃ i : Fin 10, T^[n] = T^[i.val] := by
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨i,e⟩ := ih
    refine ⟨i+1,?_⟩
    funext x
    exact (congrFun e (T x)).trans (tick i x)

/-- Index the cyclic action by the ten possible images of the initial mode. -/
def cyclicEquiv : ↥(Set.range (fun n : ℕ => T^[n])) ≃ Fin 10 where
  toFun f := readPoint (f.val start)
  invFun i := ⟨T^[i.val],i.val,rfl⟩
  left_inv f := by
    obtain ⟨f,n,e⟩ := f
    obtain ⟨i,h⟩ := covers n
    apply Subtype.ext
    change T^[(readPoint (f start)).val] = f
    have eq : f = T^[i.val] := e.symm.trans h
    rw [eq,read_orbit,read_point]
  right_inv i := by
    change readPoint (T^[i.val] start) = i
    rw [read_orbit,read_point]

theorem cyclic_size : Nat.card ↥(Set.range (fun n : ℕ => T^[n])) = 10 :=
  (Nat.card_congr cyclicEquiv).trans (Nat.card_fin 10)

end Butson.DirectionLaw.Exceptional.Cyclic
