module

public import BHP6DitaEdges

public section

noncomputable section

namespace BHP6.Dita
open Complex Site
open Skew (Edge)
open BHT11Prime.MarkCut
open BHMain.Exceptional
open scoped BigOperators ComplexConjugate

/-- Real phase tangent to the Diţă matrix with the origin row and column fixed. -/
abbrev Tangent (c : ℂ) := marked (space ofRealHom (board c)) o o

/-- Subtract the origin row and column speeds from an array with zero corner. -/
@[expose] def pin (X : Vel) : Vel := Matrix.of fun i j => X i j - X i o - X o j

/-- Symmetrize and subtract the diagonal contributions to obtain zero diagonal. -/
@[expose] def evenPart (Y : Vel) : Vel :=
  Matrix.of fun i j => (Y i j + Y j i - Y i i - Y j j)/2

/-- Skew component obtained by taking half the difference with the transpose. -/
@[expose] def oddPart (Y : Vel) : Vel := Matrix.of fun i j => (Y i j - Y j i)/2

theorem polarize (Y : Vel) (hr : ∀ j, Y o j = 0) (hc : ∀ i, Y i o = 0) :
    Polar (evenPart Y) (oddPart Y) := by
  constructor
  · intro i; simp only [evenPart, Matrix.of_apply]; ring
  · intro i j; simp only [evenPart, Matrix.of_apply]; ring
  · intro i j; simp only [oddPart, Matrix.of_apply]; ring
  · intro i; simp [oddPart, hr, hc]

theorem unpin (Y : Vel) (hr : ∀ j, Y o j = 0) (hc : ∀ i, Y i o = 0) :
    pin (evenPart Y + oddPart Y) = Y := by
  apply Matrix.ext
  intro i j
  simp only [pin, evenPart, oddPart, Matrix.add_apply, Matrix.of_apply, hr, hc]
  ring

theorem odd_pin {p x : Vel} (h : Polar p x) : oddPart (pin (p+x)) = x := by
  apply Matrix.ext
  intro i j
  have oo (k : Site) : x o k = 0 := by rw [h.skew k o, h.base, neg_zero]
  simp only [oddPart, pin, Matrix.of_apply, Matrix.add_apply, h.sym i j,
    h.sym i o, h.sym j o, h.skew i j, h.base, oo]
  ring

variable {c : ℂ}

theorem pin_order (hc : c * conj c = 1) (X : Vel) :
    Ordered ofRealHom (W c) (pin X) ↔ Ordered ofRealHom (W c) X := by
  have same (i j : Site) (ne : i ≠ j) :
      (∑ k, W c i k * conj (W c j k) *
        (ofRealHom (pin X i k) - ofRealHom (pin X j k))) =
      ∑ k, W c i k * conj (W c j k) * (ofRealHom (X i k) - ofRealHom (X j k)) := by
    calc
      _ = (∑ k, W c i k * conj (W c j k) * (ofRealHom (X i k) - ofRealHom (X j k))) -
          (∑ k, W c i k * conj (W c j k)) * (ofRealHom (X i o) - ofRealHom (X j o)) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro k _
            simp only [pin, Matrix.of_apply, map_sub]
            ring
      _ = _ := by rw [off_gram hc i j ne, zero_mul, sub_zero]
  exact ⟨fun h i j ne => (same i j ne).symm.trans (h i j ne),
    fun h i j ne => (same i j ne).trans (h i j ne)⟩

theorem physical (hc : c * conj c = 1) {p x : Vel} (h : Polar p x) :
    pin (p+x) ∈ Tangent c ↔ ∀ e : Edge, tests c p x (ends e).1 (ends e).2 := by
  have origin : (p+x) o o = 0 := by rw [Matrix.add_apply, h.diag, h.base, add_zero]
  have hr (j : Site) : pin (p+x) o j = 0 := by
    change (p+x) o j - (p+x) o o - (p+x) o j = 0
    rw [origin, sub_zero, sub_self]
  have hv (i : Site) : pin (p+x) i o = 0 := by
    change (p+x) i o - (p+x) i o - (p+x) o o = 0
    rw [origin, sub_self, sub_zero]
  unfold Tangent
  rw [same_space ofRealHom c, mem_marked]
  change (Ordered ofRealHom (W c) (pin (p+x)) ∧ _ ∧ _) ↔ _
  rw [pin_order hc, reduced hc h, all_edges hc h]
  exact ⟨And.left, fun e => ⟨e, hr, hv⟩⟩

end BHP6.Dita
