module

public import RFT31P26LagCertificate
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import RFT31P17Scalars
import Mathlib.Tactic.IntervalCases

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P26Certificate

open scoped BigOperators

/-- Evaluation of a coefficient pair in the basis of one and the given root. -/
noncomputable abbrev evalVector (ξ : ℂ) (v : Coefficient) : ℂ :=
  (v.1 : ℂ) + (v.2 : ℂ) * ξ

/-- Evaluation of the three central Laurent coefficients. -/
noncomputable abbrev evalLag (ξ t : ℂ) (a : LagCoefficients) : ℂ :=
  evalVector ξ a.neg * t⁻¹ + evalVector ξ a.zero + evalVector ξ a.pos * t

/-- Letter with its cube-root colour and signed parameter exponent. -/
noncomputable abbrev letter (p : Fin 29) (b : Bool) (ξ t : ℂ) (j : Time) : ℂ :=
  ξ ^ color p b j * t ^ height p b j

private theorem eval_insert (ξ t : ℂ) (d : Int) (v : Coefficient)
    (a : LagCoefficients) (h : (insert d v a).outside = 0) :
    evalLag ξ t (insert d v a) = evalLag ξ t a + evalVector ξ v * t ^ d := by
  have hd : d = -1 ∨ d = 0 ∨ d = 1 := by
    by_cases hm : d = -1
    · exact Or.inl hm
    by_cases hz : d = 0
    · exact Or.inr (Or.inl hz)
    by_cases hp : d = 1
    · exact Or.inr (Or.inr hp)
    simp [insert, hm, hz, hp] at h
  rcases hd with rfl | rfl | rfl <;>
    norm_num [insert, evalLag, evalVector, addCoefficient, Int.cast_add] <;> ring

private theorem outside_le_insert (d : Int) (v : Coefficient) (a : LagCoefficients) :
    a.outside ≤ (insert d v a).outside := by
  by_cases hm : d = -1
  · simp [insert, hm]
  by_cases hz : d = 0
  · simp [insert, hz]
  by_cases hp : d = 1
  · simp [insert, hp]
  · simp [insert, hm, hz, hp]

private abbrev step (d : Nat → Int) (v : Nat → Coefficient)
    (a : LagCoefficients) (n : Nat) := insert (d n) (v n) a

private theorem outside_le_fold (d : Nat → Int) (v : Nat → Coefficient)
    (xs : List Nat) (a : LagCoefficients) :
    a.outside ≤ (xs.foldl (step d v) a).outside := by
  induction xs generalizing a with
  | nil => exact le_rfl
  | cons n xs ih =>
    exact (outside_le_insert (d n) (v n) a).trans (ih (step d v a n))

private theorem eval_fold (ξ t : ℂ) (d : Nat → Int) (v : Nat → Coefficient)
    (xs : List Nat) (a : LagCoefficients) (hz : (xs.foldl (step d v) a).outside = 0) :
    evalLag ξ t (xs.foldl (step d v) a) =
      evalLag ξ t a + (xs.map fun n => evalVector ξ (v n) * t ^ d n).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons n xs ih =>
    change (xs.foldl (step d v) (step d v a n)).outside = 0 at hz
    have hzero : (step d v a n).outside = 0 :=
      Nat.eq_zero_of_le_zero ((outside_le_fold d v xs (step d v a n)).trans_eq hz)
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (step d v a n) hz, eval_insert ξ t (d n) (v n) a hzero]
    exact add_assoc _ _ _

private theorem vector_eq_pow {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3) (c : Nat)
    (hc : c < 3) : evalVector ξ (colourVector c) = ξ ^ c := by
  interval_cases c <;> norm_num [evalVector, colourVector]
  calc
    _ = (ξ + ξ ^ 2) - ξ := by rw [P17.third_scalar hξ]; ring
    _ = ξ ^ 2 := by ring

theorem colour_ratio {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3) (i j : Nat) :
    ξ ^ i / ξ ^ j = evalVector ξ (colourVector ((i + 2 * j) % 3)) := by
  have hne : ξ ≠ 0 := by
    intro h0
    have hp := hξ.pow_eq_one
    rw [h0] at hp
    norm_num at hp
  rw [vector_eq_pow hξ _ (Nat.mod_lt _ (by decide))]
  apply (div_eq_iff (pow_ne_zero _ hne)).mpr
  have hp : ξ ^ (i + 2 * j) = ξ ^ ((i + 2 * j) % 3) := by
    calc
      _ = ξ ^ ((i + 2 * j) % 3 + 3 * ((i + 2 * j) / 3)) :=
        congrArg (fun k : Nat => ξ ^ k) (Nat.mod_add_div _ _).symm
      _ = _ := by rw [pow_add, pow_mul, hξ.pow_eq_one, one_pow, mul_one]
  rw [← hp, ← pow_add]
  have e : (i + 2 * j) + j = i + 3 * j := by ring
  rw [e, pow_add, pow_mul, hξ.pow_eq_one, one_pow, mul_one]

theorem range_sum (f : Time → ℂ) :
    ((List.range 26).map fun n : ℕ => f (n : Time)).sum = ∑ j, f j := by
  rw [← List.sum_toFinset _ List.nodup_range]
  have e : (List.range 26).toFinset = Finset.range 26 := by ext n; simp
  rw [e, ← Fin.sum_univ_eq_sum_range (fun n : Nat => f (n : Time))]
  rw [← Equiv.sum_comp (ZMod.finEquiv 26).toEquiv f]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg f (ZMod.natCast_zmod_val ((ZMod.finEquiv 26) j))

/-- The closed coefficient certificates discharge the sole arithmetic side
condition: no signed power was omitted by the three-slot fold. -/
theorem coefficientExpansion (p : Fin 29) (b : Bool) (h : Time)
    {ξ t : ℂ} (hξ : IsPrimitiveRoot ξ 3) (ht : t ≠ 0)
    (hz : (coefficients p b h).outside = 0) :
    (∑ j, letter p b ξ t (j + h) / letter p b ξ t j) =
      evalLag ξ t (coefficients p b h) := by
  let d (n : Nat) : Int := height p b ((n : Time) + h) - height p b (n : Time)
  let v (n : Nat) : Coefficient :=
    colourVector ((color p b ((n : Time) + h) + 2 * color p b (n : Time)) % 3)
  let a : LagCoefficients := ⟨(0, 0), (0, 0), (0, 0), 0⟩
  have he : coefficients p b h = (List.range 26).foldl (step d v) a := by
    unfold coefficients
    apply congrArg (fun next : LagCoefficients → Nat → LagCoefficients =>
      (List.range 26).foldl next a)
    rfl
  rw [he] at hz ⊢
  rw [eval_fold ξ t d v (List.range 26) a hz,
    show evalLag ξ t a = 0 by simp [a, evalLag, evalVector], zero_add]
  rw [← range_sum (fun j => letter p b ξ t (j + h) / letter p b ξ t j)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro n _
  dsimp [letter, d, v]
  rw [mul_div_mul_comm, colour_ratio hξ, ← zpow_sub₀ ht]

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P26Certificate
