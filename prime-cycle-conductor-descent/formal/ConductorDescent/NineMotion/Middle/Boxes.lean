module

public import ConductorDescent.NineMotion.Middle.Gap

/-!
# Covering a profile by an interval

Number each tuple of fourteen steps in base eight, starting
with lag one at the most significant digit. A tuple belonging
to an actual comparison must survive every interval that
contains it.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Panel

open Pentagon.Binary Search Finset

/-- An index for the symmetric part, given the skew key. -/
@[expose] def Represents (v : Weights) (t u : ℕ) : Prop :=
  ∀ i < 14, shifted v i = |slope t i| + 2*(digit u i : ℤ)

variable {z : Packet} {v : Weights} {m : ℤ} {t u a r : ℕ}

theorem representative (h : Conditions m v) (hn : Normal v) :
    ∃ u < limit, Represents v (key v) u := by
  have hh (i : ℕ) (hi : i < 14) := step h hi
  choose! f hf using hh
  let g := fun i => f (13-i)
  have hg : ∀ i < 14, g i < 2^3 := by
    intro i hi
    exact (hf (13-i) (by omega)).1.trans (by decide)
  refine ⟨pack 3 g 14,pack_lt (by decide) hg,?_⟩
  intro i hi
  rw [digit,shift,piece_pack (by decide) hg (by omega),read_key h hn hi]
  unfold g
  rw [show 13-(13-i) = i by omega]
  exact (hf i hi).2

theorem read_pair (h : Conditions m v) (hn : Normal v) (he : key v = t)
    (hu : Represents v t u) {i : ℕ} (hi : i < 14) :
    v (lag i) + 2 = digit u i + max (slope t i) 0 ∧
    v (-lag i) + 2 = digit u i + max (-slope t i) 0 := by
  subst t
  have hx := hu i hi
  rw [shifted,evenPart,read_key h hn hi,skewPart] at hx
  rw [read_key h hn hi,skewPart]
  rcases le_total (v (lag i) - v (-lag i)) 0 with hz|hz
  · rw [abs_of_nonpos hz] at hx
    omega
  rw [abs_of_nonneg hz] at hx
  omega

theorem must_remain (h : Conditions m v) (hn : Normal v) (ha : a < limit)
    (hr : r < rows z) (he : key v = keyAt z r) (hu : Represents v (keyAt z r) u)
    (hl : left z a r ≤ u) (hh : u ≤ right z r) :
    (pending z a).testBit (r*width) = true := by
  let x := fun i => |slope (keyAt z r) i|
  let lo := fun i => x i + 2*lowerDigit z a r i
  let hi := fun i => x i + 2*upperDigit z a r i
  have hd (i) (hi : i < 14) : lo i ≤ shifted v i ∧ shifted v i ≤
      x i + 2*upperDigit z a r i := by
    rw [hu i hi]
    have := digits hl hh i
    dsimp only [x,lo,lowerDigit,upperDigit]
    omega
  have hb := box h (a := lo) (b := hi) (f := force z r)
    (fun j _ => (force_bound z r j).1)
    (fun i hi => (hd i hi).1) (fun i hi => (hd i hi).2) (bias z r)
  have demand_eq : demand z r = ∑ j ∈ range 14, force z r j * (cost v j - 10120) := by
    refine sum_congr rfl fun j _ => ?_
    have hx : due (keyAt z r) j = cost v j := by
      rw [← he,due,cost,skewed]
      congr 1
      exact sum_congr rfl fun i hi => by rw [read_key h hn (mem_range.mp hi)]
    rw [hx]
  rw [pending_bit ha hr,demand_eq]
  refine hb.trans_eq ?_
  unfold capacity
  refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
  dsimp only [price,lo,hi,x,extremum,chosen]
  split <;> rfl

end ConductorDescent.NineMotion.Middle.Panel
