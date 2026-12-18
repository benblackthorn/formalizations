module

public import ConductorDescent.Applications.LowSkew
public import ConductorDescent.Applications.NativeEdges

/-!
# Reading low transition counts modulo five

A five-state walk counts occurrences of a transition in one
direction. Reading the opposite bin as well yields its skew.
-/

public section

namespace ConductorDescent.Nineteen.Low.Check

open OddCatalog Nineteen.Columns SignedKeys

/-- Rows where the selected histogram entry is equal to s modulo five. -/
@[expose]
def hit (b : Bank) (d t s : ℕ) :=
  small (fun a => small (fun j => small (walk 5 (edges b a j) (fun _ => 1) 19) s) t) d

/-- Rows where the difference of two opposite entries is r modulo five. -/
@[expose]
def difference (b : Bank) (t d r : ℕ) :=
  Plane.anyBit (fun x => hit b d t ((x+r)%5) &&& hit b ((5-d)%5) t x) 5

variable {b : Bank} {i j d s : ℕ}

theorem hit_bit (h : Valid b i) (d t : ℕ) (hs : s < 5) :
    (hit b d t s).testBit i = true ↔ (hist (row b i) t d : ZMod 5) = ↑s := by
  rw [hit, small_eq, small_eq, small_eq, walk_bit h.1 (by simp) hs, sum_nineteen]
  have he (x : ZMod 19) := edge_bit h d t (ZMod.val_lt x)
  simp only [ZMod.natCast_zmod_val] at he
  simp only [he]
  have ht (a : ℕ) : a%5 = s ↔ (a : ZMod 5) = (s : ZMod 5) := by
    rw [← (ZMod.val_injective 5).eq_iff, ZMod.val_natCast, ZMod.val_natCast_of_lt hs]
  exact ht _

theorem negative (hd : d < 5) : (↑((5-d)%5) : ZMod 5) = -(d : ZMod 5) := by
  rw [ZMod.natCast_mod, Nat.cast_sub hd.le, ZMod.natCast_self, zero_sub]

theorem difference_bit (h : Valid b i) (hd : d < 5) (t r : ℕ) :
    (difference b t d r).testBit i = true ↔ skew (row b i) t d = ↑r := by
  rw [difference, Plane.anyBit_iff, skew, sub_eq_iff_eq_add']
  have he (x : ℕ) (hx : x < 5) :
      (hit b d t ((x+r)%5) &&& hit b ((5-d)%5) t x).testBit i = true ↔
        (hist (row b i) t d : ZMod 5) = ↑x+↑r ∧
          (hist (row b i) t (-(d : ZMod 5)) : ZMod 5) = ↑x := by
    rw [Nat.testBit_and, Bool.and_eq_true, hit_bit h _ _ (by omega), hit_bit h _ _ hx,
      negative hd, ZMod.natCast_mod, Nat.cast_add]
  constructor
  · rintro ⟨x, hx, hh⟩
    obtain ⟨hu, hv⟩ := (he x hx).mp hh
    rw [hu, hv]
  intro hh
  let z := (hist (row b i) t (-(d : ZMod 5)) : ZMod 5)
  refine ⟨z.val, z.val_lt, (he _ z.val_lt).mpr ?_⟩
  rw [ZMod.natCast_zmod_val]
  exact ⟨hh, rfl⟩

end ConductorDescent.Nineteen.Low.Check
