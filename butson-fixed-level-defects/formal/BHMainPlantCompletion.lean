module

public import BHMainPlantSwitch

import Mathlib.Tactic.Ring

public section

noncomputable section
namespace BHMain.Plant.Patch

variable {m L : ℕ} {u v : ZMod m}

/-- Unit vector in the distinguished coordinate of the construction. -/
def axis (m L : ℕ) : Vec m (Coord L) := point L 0 1
/-- Vector marking the auxiliary position numbered `n` off the distinguished axis. -/
def lane (m L n : ℕ) : Vec m (Coord L) := point L (n+1) 0

private theorem scale_axis (L : ℕ) (a : ZMod m) :
    scale a (axis m L) = point L 0 a := by
  funext i
  cases i <;> simp [scale, axis, point]

private theorem sub_axis (L n : ℕ) (a : ZMod m) :
    diff (point L n 0) (scale a (axis m L)) = point L n (-a) := by
  funext i
  cases i <;> simp [diff, scale, axis, point]

private theorem next_axis (m L n : ℕ) :
    plus (point L n 0) (axis m L) = point L n 1 := by
  funext i
  cases i <;> simp [plus, axis, point]

private theorem prev_axis (m L n : ℕ) :
    diff (point L n 0) (axis m L) = point L n (-1) := by
  funext i
  cases i <;> simp [diff, axis, point]

private theorem origin_eq (m L : ℕ) :
    (zeroV : Vec m (Coord L)) = point L 0 0 := by
  funext i
  cases i <;> simp [zeroV, point]

/-- Translate only the seed line, before switching outputs. -/
def drift (j : ZMod m) (x : Vec m (Coord L)) : Vec m (Coord L) := by
  classical
  exact fun d => match d with
    | none => if ∀ i, x (some i)=0 then x none - j else x none
    | some i => x (some i)

private theorem wind (j k : ZMod m) (jk : j+k=0) (x : Vec m (Coord L)) :
    drift k (drift j x) = x := by
  funext d
  cases d with
  | some i => rfl
  | none =>
    by_cases p : ∀ i, x (some i)=0
    · have back : x none - j - k = x none := by
        calc
          _ = x none - (j+k) := by ring
          _ = x none := by rw [jk, sub_zero]
      simpa only [drift, ite_eq_left p] using back
    · simp only [drift, ite_eq_right p]

/-- Subtract `j` along the distinguished line and leave all other points fixed. -/
def base (L : ℕ) (j : ZMod m) : Equiv.Perm (Vec m (Coord L)) where
  toFun := drift j
  invFun := drift (-j)
  left_inv := wind j (-j) (by ring)
  right_inv := wind (-j) j (by ring)

private theorem base_seed (L : ℕ) (j a : ZMod m) :
    base L j (point L 0 a) = point L 0 (a-j) := by
  change drift j (point L 0 a) = _
  funext i
  cases i <;> simp [drift, point]

private theorem base_lane (h : Safe v) (j : ZMod m) {n : ℕ} (b : n≤L) :
    base L j (lane m L n) = lane m L n := by
  have neg : ¬ ∀ i, lane m L n (some i)=0 := by
    intro p
    have test := p ⟨n,by omega⟩
    apply h.one
    simpa [lane, point] using test
  change drift j (lane m L n) = _
  funext d
  cases d with
  | some i => rfl
  | none => simp only [drift, ite_eq_right neg]

/-- Follow each translation by the prescribed disjoint interchanges. -/
def family (h : Safe v) (L : ℕ) : Family m (Coord L) :=
  fun j => (base L j).trans (patch h L j)

private theorem line (h : Safe v) (L : ℕ) (j a b : ZMod m) (shift : a-j=b)
    (hv : b≠v) (hn : b≠-v) :
    family h L j (scale a (axis m L)) = point L 0 b := by
  rw [scale_axis]
  change patch h L j (base L j (point L 0 a)) = _
  rw [base_seed, shift, seed_untouched h L j b hv hn]

private theorem on_lane (h : Safe v) (j : ZMod m) {n : ℕ} (hn : n≤L) :
    family h L j (lane m L n) = patch h L j (point L (n+1) 0) := by
  change patch h L j (base L j (lane m L n)) = _
  rw [base_lane h j hn]; rfl

private theorem avoid {b : ZMod m} (hb : v≠-b) : b≠-v := by
  intro e
  apply hb
  rw [e, neg_neg]

/-- Fully explicit finite supply, no arbitrary permutation extension premise. -/
theorem concrete (h : Safe v) (length : 0<L) :
    Plan (family h L) (axis m L) (lane m L) v L := by
  refine ⟨length, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j eq
    change point L (i.val+1) (0 : ZMod m) = point L (j.val+1) 0 at eq
    have t := read_tag h (by omega : i.val+1≤L+1) (by omega : j.val+1≤L+1) eq
    apply Fin.ext
    omega
  · intro n i eq
    rw [scale_axis] at eq
    change point L (n.val+1) 0 = point L 0 i at eq
    have t := read_tag h (by omega : n.val+1≤L+1) (by omega : 0≤L+1) eq
    omega
  · intro i
    rw [origin_eq]
    exact line h L i i 0 (by ring) (Ne.symm h.nonzero)
      (avoid (v:=v) (by simpa only [neg_zero] using h.nonzero))
  · intro i
    exact line h L i (i+1) 1 (by ring) (Ne.symm h.pos) (avoid (v:=v) h.neg)
  · intro i
    rw [origin_eq, prev_axis]
    exact line h L (i+1) i (-1) (by ring) (Ne.symm h.neg)
      (avoid (v:=v) (by simpa only [neg_neg] using h.pos))
  · rw [on_lane h 0 (Nat.zero_le L), scale_axis]
    exact east h (Nat.zero_le L)
  · unfold lane
    rw [sub_axis, scale_axis]
    change patch h L v (base L v (point L 0 0)) = _
    rw [base_seed, zero_sub]
    simpa [fibre, westValue] using west h (show 0+1≤L from length)
  · intro n hn
    rw [on_lane h _ (by omega : n≤L)]
    exact center_untouched h (Nat.zero_lt_succ n) (show n+1≤L from hn)
  · intro n hn
    rw [on_lane h _ (show n+1≤L from hn)]
    unfold lane
    rw [next_axis]
    simpa [eastValue, fibre] using east h (show n+1≤L from hn)
  · intro n hn
    rw [on_lane h _ (by omega : n≤L)]
    unfold lane
    rw [prev_axis]
    simpa [westValue, fibre] using west h (show n+1+1≤L from hn)

theorem supply [NeZero m] (uv : u*v=1) (hu : u≠1) (hn : u≠-1) (length : 0<L) :
    ∃ P : Family m (Coord L), Plan P (axis m L) (lane m L) v L :=
  ⟨family (safety uv hu hn) L, concrete (safety uv hu hn) length⟩

end BHMain.Plant.Patch
end
