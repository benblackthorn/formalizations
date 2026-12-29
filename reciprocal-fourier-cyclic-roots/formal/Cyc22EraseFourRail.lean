module

public import Cyc22EraseFourTransform

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Chi

/-- Point mass at a prescribed layer position. -/
@[expose] def atom (a : Frame.K) (i : F) : ℂ := if fld a = i then 1 else 0

/-- Signed combination of four masses for the character test. -/
@[expose] def vector (c : Frame.K) (s : Pick) : Line := fun i =>
  atom s.a i - atom s.b i + 2 * (atom c i - atom s.d i)

theorem atom_eval (a : Frame.K) (f : Line) : (∑ i : F, atom a i * f i) = f (fld a) := by
  simp [atom, ite_mul]

theorem vector_eval (c : Frame.K) (s : Pick) (f : Line) :
    (∑ i : F, vector c s i * f i) =
      f (fld s.a) - f (fld s.b) + 2 * (f (fld c) - f (fld s.d)) := by
  simp only [vector, add_mul, sub_mul, mul_assoc, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, atom_eval]

theorem zero_at_origin (q : ℂ) (w : MapKey) (c : Frame.K) (s : Pick) :
    ft q w (vector c s) 0 = 0 := by
  unfold ft
  rw [vector_eval]
  simp [wave_zero]

theorem vector_mark {p : LayerPair} {c : Frame.K} {s : Pick} (h : Supported p c s) :
    vector c s (fld s.a) = 1 := by
  obtain ⟨_, _, _, _, _, _, _, ab, ac, ad⟩ := h
  have hb : fld s.b ≠ fld s.a := Ne.symm ab
  have hc : fld c ≠ fld s.a := Ne.symm ac
  have hd : fld s.d ≠ fld s.a := Ne.symm ad
  simp [vector, atom, hb, hc, hd]

theorem vector_off {p : LayerPair} {c : Frame.K} {s : Pick} (h : Supported p c s)
    (i : Frame.K) (e : i ∉ p.2) : vector c s (fld i) = 0 := by
  obtain ⟨_, _, hc, ha, hb, hd, _⟩ := h
  have ne {a : Frame.K} (m : a ∈ p.2) : fld a ≠ fld i := by
    intro x
    have eq : a = i := x
    exact e (eq ▸ m)
  simp [vector, atom, ne ha, ne hb, ne hc, ne hd]

/-- Deliberately use the forward normalized matrix before undoing H,I exchange.
For the minus mask this is the negative transpose, hence gives the same zeros. -/
theorem vector_response (g : MapKey) (j : Fin 14) (h : Frame.K)
    (hh : h ∈ (move g (template j)).1) :
    (∑ i : F, vector g.1 (shift g (pick j)) i * X (i - fld h)) = 0 := by
  have e := (transmitted true g j).response h hh
  rw [vector_eval]
  simpa [rail, entry, side, X] using congrArg (fun n : ℤ => (n : ℂ)) e

/-- One vector, with its support and the complementary inverse zeros, on the
same labelled template. No determinant, nonzero Gauss sum or rank is assumed. -/
structure PairData (q : ℂ) (w : MapKey) (p : LayerPair) (z : Line) : Prop where
  active : ∃ a : Frame.K, a ∈ p.2 ∧ z (fld a) = 1
  off : ∀ i : Frame.K, i ∉ p.2 → z (fld i) = 0
  origin : ft q w z 0 = 0
  missing : ∀ i : Frame.K, i ∈ p.1 → backX q w z (fld i) = 0

theorem paired {q : ℂ} (hq : IsPrimitiveRoot q 22) (w g : MapKey) (j : Fin 14) :
    PairData q w (move g (template j)) (vector g.1 (shift g (pick j))) := by
  have s : Supported (move g (template j)) g.1 (shift g (pick j)) :=
    (transmitted true g j).support
  refine ⟨⟨_, s.2.2.2.1, vector_mark s⟩, vector_off s, zero_at_origin _ _ _ _, ?_⟩
  intro i hi
  rw [backX_formula hq, vector_response g j i hi, zero_mul]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
end
