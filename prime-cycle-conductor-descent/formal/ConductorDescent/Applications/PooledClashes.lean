module

public import ConductorDescent.Applications.PooledReading
public import ConductorDescent.Applications.RowDilation
import ConductorDescent.Applications.PooledIndices
import ConductorDescent.Applications.PlaneClashes

/-!
# Opposite orders witness every failure to lift

Centering a multiple of a residue puts it between minus twelve
and twelve. If two differences coincide modulo twenty-five
but disagree as integers, exactly one of them is negative.
-/

public section

namespace ConductorDescent.Pooled

open Packed renaming Triple → Edge

/-- The first twelve directed bins. -/
@[expose]
def bins (x : List ℕ) : List (List Edge) :=
  (List.range 12).map fun i => edges x (i + 1)

variable {u v : Word} {x : List ℕ} {t d i j k l : ℕ}

private theorem opposite (r s : ℕ)
    (hc : (25 : ℤ) ∣ ((i : ℤ) - j) - ((k : ℤ) - l))
    (hn : Dilation.center 25 (i * d) - Dilation.center 25 (j * d) ≠
      Dilation.center 25 (k * d) - Dilation.center 25 (l * d)) :
    rising d (r, i, j) ≠ rising d (s, k, l) :=
  Plane.different_order (x := id) (d := d) (i := i) (j := j) (k := k) (l := l) hc hn

private theorem mark_clash {L : List Edge} {e f : Edge}
    (he : e ∈ L) (hf : f ∈ L) (hu : (active x e).testBit t = true)
    (hv : (active x f).testBit t = true) (ho : rising d e ≠ rising d f) :
    (clash x d L).testBit t = true := by
  rw [clash, Nat.testBit_and, Bool.and_eq_true, Plane.union_iff, Plane.union_iff]
  by_cases h : rising d e = true
  · have h' : ¬ rising d f = true := fun h' => ho (h.trans h'.symm)
    exact ⟨⟨e, he, by rw [ite_eq_left h, hu]⟩, ⟨f, hf, by rw [ite_eq_right h', hv]⟩⟩
  have h' : rising d f = true := by cases h₁ : rising d f <;> simp_all
  exact ⟨⟨f, hf, by rw [ite_eq_left h', hv]⟩, ⟨e, he, by rw [ite_eq_right h, hu]⟩⟩

private theorem choose_row (hw : Within (digits u) (digits v) i j) :
    ∃ r < 2, i ∈ digits (row u v r) ∧ j ∈ digits (row u v r) := by
  rcases hw with h | h
  · exact ⟨0, by decide, h⟩
  exact ⟨1, by decide, h⟩

private theorem flag (h : Reading u v x t) (ha : Within (digits u) (digits v) i j)
    (hb : Within (digits u) (digits v) k l)
    (hc : (25 : ℤ) ∣ ((i : ℤ) - j) - ((k : ℤ) - l))
    (hn : Dilation.center 25 (i * d) - Dilation.center 25 (j * d) ≠
      Dilation.center 25 (k * d) - Dilation.center 25 (l * d))
    (hp : (i + 25 - j) % 25 ≤ 12) :
    (Plane.unionList (clash x d) (bins x)).testBit t = true := by
  obtain ⟨r, hr, hi, hj⟩ := choose_row ha
  obtain ⟨s, hs, hk, hl⟩ := choose_row hb
  have h₁ := digits_lt hi
  have h₂ := digits_lt hj
  have h₃ := digits_lt hk
  have h₄ := digits_lt hl
  let b := (i + 25 - j) % 25
  have hb' : 0 < b := by
    by_contra hg
    unfold b at hg
    exact hn (by rw [show i = j by omega, show k = l by omega, sub_self, sub_self])
  have hm : edges x b ∈ bins x := List.mem_map.mpr
    ⟨b - 1, List.mem_range.mpr (by unfold b; omega), by rw [Nat.sub_add_cancel hb']⟩
  refine Plane.union_iff.mpr ⟨_, hm, mark_clash ?_ ?_ (h.active hr hi hj)
    (h.active hs hk hl) (opposite r s hc hn)⟩
  · exact mem_edges.mpr ⟨hr, h.covers hi, h.covers hj, by unfold b; omega⟩
  exact mem_edges.mpr ⟨hs, h.covers hk, h.covers hl, by unfold b; omega⟩

theorem Reading.unflagged (h : Reading u v x t)
    (hg : (Plane.unionList (clash x d) (bins x)).testBit t ≠ true) :
    ∀ i j k l, Within (digits u) (digits v) i j → Within (digits u) (digits v) k l →
      (25 : ℤ) ∣ ((i : ℤ) - j) - ((k : ℤ) - l) →
      Dilation.center 25 (i * d) - Dilation.center 25 (j * d) =
        Dilation.center 25 (k * d) - Dilation.center 25 (l * d) := by
  intro i j k l ha hb hc
  by_contra he
  by_cases hp : (i + 25 - j) % 25 ≤ 12
  · exact hg (flag h ha hb hc he hp)
  have h₁ := union_lt ha.mem.1
  have h₂ := union_lt ha.mem.2
  have rev (a b : ℕ) (he : Within (digits u) (digits v) a b) :
      Within (digits u) (digits v) b a := he.imp And.symm And.symm
  exact hg (flag h (rev _ _ ha) (rev _ _ hb) (by omega) (by omega) (by omega))

theorem Reading.flagged (h : Reading u v x t)
    (hn : ¬ Dilation.RowLift 25 (digits u) (digits v))
    (hd : 0 < d) (hu : d < 25) :
    (Plane.unionList (clash x d) (bins x)).testBit t = true := by
  by_contra hg
  exact hn ⟨d, hd, hu, h.unflagged hg⟩

end ConductorDescent.Pooled
