module

import ConductorDescent.Basic.BitColumns
public import ConductorDescent.Applications.SharedGrid
public import ConductorDescent.Applications.FoldedLayout
public import ConductorDescent.Applications.SparseWindow

/-!
# Applying several equations at one system

Each equation has its own thirty weights. The mask of shared
positions is repeated unchanged. A solution therefore survives at
one common assignment in all copies.
-/

public section

namespace ConductorDescent.SharedSigns

open DigitCheck

open SparseRows (row scan signs values vanishes)
open Folded (repeatBlock read_repeat)
open Triples (read)
open Progression (Coeffs)
open Unequal (Test)

/-- Admissible assignments after the private signs have been eliminated. -/
@[expose]
def passing (w d : ℕ) (f : ℕ → ℕ) (s : ℕ → Lanes) :=
  permits w d (scan w (privatePart w d f s) 58)
    (grid w (s 58) (coefficients w f s) d)

/-- Repeat the same masks in each of the R linear combinations. -/
@[expose]
def decisions (q R d : ℕ) (A X Z f : ℕ → ℕ) (L : ℕ → Lanes) :=
  let t := repeatBlock q R
  passing (q * R) d (t f) (row (q * R) (t A) (t X) (t Z) L)

variable {p q n : ℕ} {A X Z : ℕ → ℕ} {u v : Coeffs}

theorem survives (hp : p < q) (h : Test (read A p) (read X p) (read Z p) u v n)
    (R d : ℕ) (f : ℕ → ℕ) (L : ℕ → Lanes) :
    ∃ j < 2 ^ d, ∀ i < R, (decisions q R d A X Z f L).testBit
      (j * (q * R) + (i * q + p)) = true := by
  let x := values (read A p) (read X p) (read Z p) u v
  have hs : ∀ i, x i = 1 ∨ x i = -1 := signs h
  have hx : x 58 = 1 := by simp [x, values]
  have hg : ∀ i, selected (maskColumn f p) x i = 1 ∨ selected (maskColumn f p) x i = -1 :=
    fun _ => hs _
  obtain ⟨j, hj, he⟩ := grid_position d hg
  refine ⟨j, hj, fun i hi => ?_⟩
  have hb := field_bound hp hi
  let t := repeatBlock q R
  have hu : Test (read (t A) (i * q + p)) (read (t X) (i * q + p))
      (read (t Z) (i * q + p)) u v n := by
    simpa only [t, read_repeat hp hi] using h
  have hv := vanishes hb hu L
  rw [show values (read (t A) (i * q + p)) (read (t X) (i * q + p))
      (read (t Z) (i * q + p)) u v = x by simp only [x, t, read_repeat hp hi]] at hv
  have hf : maskColumn (t f) (i * q + p) = maskColumn f p := by
    funext k
    rw [maskColumn, maskColumn]
    simp only [t, repeatBlock, OddCatalog.small_eq, repeat_bit hp hi]
  have hm := permitted hb hx hs hv (t f) d
  rw [hf] at hm
  rw [decisions, passing]
  apply permits_bit hb hj
  rw [he _ _ _ _ hb]
  exact hm

end ConductorDescent.SharedSigns
