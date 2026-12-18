module

public import ConductorDescent.NineMotion.Middle.Slope
import ConductorDescent.Applications.TripleColumns

/-!
# The first table

A word here records only the skew coefficients. At each of the
fourteen coordinates the symmetric coefficient must have the
same parity and pass two linear inequalities. We can test these
necessary conditions independently before making any choices.
-/

public section

namespace ConductorDescent.NineMotion.Middle

open Finset OddCatalog

/-- The zero skew word in base four. -/
@[expose] def blank : ℕ := 89478485

/-- Words with leading field two or three and thirteen ternary fields. -/
@[expose] def initial (t : ℕ) : Prop :=
  t < 2^28 ∧ (slope t 0 = 1 ∨ slope t 0 = 2) ∧
    ∀ i, 0 < i → i < 14 → -1 ≤ slope t i ∧ slope t i ≤ 1

/-- Read the skew table at a lag from 1 through 28 by reflection. -/
@[expose] def directed (t i : ℕ) : ℤ :=
  if i ≤ 14 then slope t (i-1) else -slope t (28-i)

/-- The 28 zero and sign bits of the skew word after dilation by d. -/
@[expose] def code (t d : ℕ) : ℕ :=
  rank (fun j =>
    let k := directed t ((d * (14-j/2)) % 29)
    if j%2 = 0 then decide (k = 0) else decide (0 < k)) 28

/-- The cost of one word. -/
@[expose] def due (t j : ℕ) : ℤ :=
  |∑ i ∈ range 14, slope t i * alt (lag j) i|

/-- Total of the fourteen bounds for the skew word t. -/
@[expose] def sumDue (t : ℕ) := ∑ j ∈ range 14, due t j

/-- Sum of the bounds for t weighted by multiplier row i. -/
@[expose] def tagDue (t i : ℕ) : ℤ := ∑ j ∈ range 14, multiplier i j * due t j

/-- The two necessary estimates at the ith coordinate. -/
@[expose] def validAt (t i : ℕ) : Prop :=
  ∃ s : ℕ, s < 6 ∧
    let z := |slope t i| + 2*s
    tagDue t i ≤ 11860560 + 3725443*z ∧
    512 * sumDue t - tagDue t i ≤ 37626880 - 3730963*z

/-- Keep a maximum representative subject to the necessary tests. -/
@[expose] def live (t : ℕ) : Prop :=
  (slope t 0 = 1 → ∀ d, 0 < d → d < 29 → code t d ≤ code t 1) ∧ sumDue t ≤ 96140 ∧
    ∀ i < 14, validAt t i

variable {v : Weights} {m : ℤ}

theorem blank_word (h : Conditions m v) (hn : Normal v) (hz : skewPart v 0 = 0) :
    key v = blank := by
  refine key_inj (key_bound h hn) (by decide) ?_
  intro i hi
  have he : ∀ j : Fin 14, slope blank j = 0 := by decide +kernel
  rw [read_key h hn hi,he ⟨i,hi⟩,skewPart]
  have x := hn.greatest (lag i)
  have y := hn.greatest (-lag i)
  rw [neg_neg] at y
  omega

theorem starts (h : Conditions m v) (hn : Normal v) :
    key v = blank ∨ initial (key v) := by
  by_cases he : skewPart v 0 = 0
  · exact .inl (blank_word h hn he)
  have := extreme h hn
  refine .inr ⟨key_bound h hn,?_,fun i hi hj => ?_⟩
  · rw [read_key h hn (by decide)]
    omega
  rw [read_key h hn hj]
  exact small_slope h hn hi hj

private theorem directed_read (h : Conditions m v) (hn : Normal v) {i : ℕ}
    (hi : 0 < i) (hj : i < 29) :
    directed (key v) i = v i - v (-i) := by
  rw [directed]
  split
  · rw [read_key h hn (by omega), skewPart, lag, Nat.sub_add_cancel hi]
  have he : lag (28-i) = -(i : Site) := by
    apply eq_neg_iff_add_eq_zero.mpr
    rw [lag,← Nat.cast_add,show 28-i+1+i=29 by omega]
    decide
  rw [read_key h hn (by omega),skewPart,he,neg_neg,neg_sub]

private theorem code_read (h : Conditions m v) (hn : Normal v) {d : ℕ}
    (hd : 0 < d) (he : d < 29) :
    code (key v) d = order (rotate v d) := by
  refine Triples.rank_congr ?_
  intro j hj
  have ht : ∀ a b : Fin 29, 0 < a.val → 0 < b.val → 0 < a.val*b.val%29 := by decide +kernel
  have hp := ht ⟨d,he⟩ ⟨14-j/2,by omega⟩ hd (by change 0 < 14-j/2; omega)
  simp only [tag,skewPart,rotate,mul_neg,lag,
    directed_read h hn (show 0 < d * (14-j/2)%29 from hp) (by omega),
    ZMod.natCast_mod,Nat.cast_mul,show 13-j/2+1=14-j/2 by omega]

theorem code_maximal (h : Conditions m v) (hn : Normal v) (h0 : skewPart v 0 = 1) {d : ℕ}
    (hd : 0 < d) (he : d < 29) : code (key v) d ≤ code (key v) 1 := by
  rw [code_read h hn hd he,code_read h hn (by decide) (by decide),Nat.cast_one,
    show rotate v 1 = v from funext fun _ => by rw [rotate,one_mul]]
  have hx := hn.greatest d
  have hd' : (d : Site) ≠ 0 := by
    intro hz
    replace hz := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt he,ZMod.val_zero] at hz
    omega
  rcases hx.eq_or_lt with hx|hx
  · exact hn.largest _ hd' hx
  have h2 : ¬ 0 < v d - v (-d) := by omega
  have ha : tag (rotate v d) 27 = false := by
    simp only [tag,skewPart,rotate,show 13-27/2=0 by decide,
      lag,zero_add,Nat.cast_one,mul_one,mul_neg]
    simp
    omega
  have hb : tag v 27 = true := by
    have hu : 0 < skewPart v 0 := by omega
    simp [tag,hu]
  rw [order,order,rank]
  conv_rhs => rw [rank]
  rw [ha,hb]
  have := rank_bound (tag (rotate v d)) 27
  simp only [Bool.false_eq_true,ite_false,ite_true]
  omega

theorem active (h : Conditions m v) (hn : Normal v) : live (key v) := by
  have hd (j) : due (key v) j = cost v j := by
    have hh : ∀ i ∈ range 14, slope (key v) i * alt (lag j) i =
        skewPart v i * alt (lag j) i := fun _ hi => by rw [read_key h hn (mem_range.mp hi)]
    exact congrArg (fun x : ℤ => |x|) (sum_congr rfl hh)
  have hh : sumDue (key v) = charges v := by simp only [sumDue,charges,hd]
  refine ⟨fun hx d => code_maximal h hn
      ((read_key h hn (i := 0) (by decide)).symm.trans hx) (d := d),
    hh.symm ▸ bill h,fun i hi => ?_⟩
  obtain ⟨r,hr,he⟩ := step h hi
  refine ⟨r,hr,?_⟩
  have hx := intervals h hi
  rw [he] at hx
  simpa only [tagDue,hd,hh,read_key h hn hi,fee] using hx

end ConductorDescent.NineMotion.Middle
