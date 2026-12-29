module

public import Cyc22EraseLiveThreeDyad

public section

/- Necessary integral equation at the given ordered labels.
   The second summand retains all actual matched short/long-hole keys. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree
open scoped BigOperators Classical
open First (Packet value flat)

/-- Negation of both entries of a dyad. -/
@[expose] def reverse (r : Dyad) : Dyad := (-r.1,-r.2)

/-- Doubled wave convolution sum corrected by eleven times the common seed sum. -/
@[expose] def stroke (p r : Dyad) (t s : Triad) (M : Finset Axis) : Packet :=
  let a := gather M (fun x => times (Triple.keyWave p t x) (Triple.keyWave (reverse r) s (-x)))
  let b := gather (Triple.triple t ∩ Triple.triple s)
    (fun j => times (Triple.seed p t j) (Triple.seed (reverse r) s j))
  ((fun l => (2 : ℤ) * a l) : Packet) - ((fun l => (11 : ℤ) * b l) : Packet)

variable {q : ℂ}

theorem stroke_read (hq : IsPrimitiveRoot q 22)
    (p r : Dyad) (t s : Triad) (M : Finset Axis) :
    value q (stroke p r t s M) =
      2 * (∑ x ∈ M, value q (Triple.keyWave p t x) *
        value q (Triple.keyWave (reverse r) s (-x))) -
      11 * (∑ j ∈ Triple.triple t ∩ Triple.triple s,
        value q (Triple.seed p t j) * value q (Triple.seed (reverse r) s j)) := by
  simp [stroke,sub,scale,together,multiply hq]

theorem scale_sum (M : Finset Axis) (d e a b : ℂ)
    (X Y U T : Axis → ℂ) (sx : ∀ j, d * X j = a * U j)
    (sy : ∀ j, e * Y j = b * T j) :
    (d*e) * (∑ j ∈ M, X j * Y j) = (a*b) * ∑ j ∈ M, U j * T j := by
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = (d * X j) * (e * Y j) := by ring
    _ = _ := by rw [sx,sy]; ring

theorem flat_of_solve (hq : IsPrimitiveRoot q 22)
    (p r : Dyad) (t s : Triad) (M : Finset Axis) (f g : Axis → ℂ)
    (st : Separate t) (ss : Separate s)
    (ot : Off t f) (os : Off s g)
    (f₀ : f t.1 ≠ 0) (g₀ : g s.1 ≠ 0)
    (u : beam q f p.1 = 0) (v : beam q f p.2 = 0)
    (w : beam q g (-r.1) = 0) (z : beam q g (-r.2) = 0)
    (eq : 2 * (∑ x ∈ M, beam q f x * beam q g (-x)) =
      11 * ∑ j ∈ Triple.triple t ∩ Triple.triple s, f j * g j) :
    flat (stroke p r t s M) := by
  let d := minor q p t
  let e := minor q (reverse r) s
  have first := scale_sum M d e (f t.1) (g s.1) (beam q f) (fun x => beam q g (-x))
    (fun x => value q (Triple.keyWave p t x))
    (fun x => value q (Triple.keyWave (reverse r) s (-x)))
    (scale_beam (p := p) hq st ot u v)
    (fun x => scale_beam (p := reverse r) hq ss os w z (-x))
  have second := scale_sum (Triple.triple t ∩ Triple.triple s) d e (f t.1) (g s.1) f g
    (fun j => value q (Triple.seed p t j))
    (fun j => value q (Triple.seed (reverse r) s j))
    (scale_seed (p := p) hq st ot u v)
    (scale_seed (p := reverse r) hq ss os w z)
  apply (First.value_zero hq _).mp
  rw [stroke_read hq]
  apply mul_left_cancel₀ (mul_ne_zero f₀ g₀)
  rw [mul_zero,mul_sub,mul_left_comm (f t.1*g s.1) 2,
    mul_left_comm (f t.1*g s.1) 11,← first,← second,
    mul_left_comm (2 : ℂ) (d*e),mul_left_comm (11 : ℂ) (d*e),eq,sub_self]

theorem necessary (hq : IsPrimitiveRoot q 22) {A V : Finset G}
    (live : Live q A V) (p r : Dyad) (t s : Triad)
    (st : Separate t) (ss : Separate s)
    (pp : doubled A = Triple.pair p) (qq : missed A = Triple.pair r)
    (it : short V = Triple.triple t) (js : holes V = Triple.triple s) :
    flat (stroke p r t s (alone A)) := by
  obtain ⟨h,w,line⟩ := live.2.2.2
  have eq := pressure hq line
  rw [it,js] at eq
  apply flat_of_solve hq p r t s (alone A) (hi w) (lo (wave q h)) st ss
  · intro j hj
    rw [← it] at hj
    exact outside line.2.1 (fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  · intro j hj
    rw [← js] at hj
    exact omitted line hj
  · have a : t.1 ∈ short V := by rw [it]; simp [Triple.triple]
    exact (line.2.1 _).mpr (Finset.mem_filter.mp a).2
  · have a : s.1 ∈ holes V := by rw [js]; simp [Triple.triple]
    exact (line.2.2.1 _).mpr (Finset.mem_compl.mpr (Finset.mem_filter.mp a).2)
  · exact on_P hq line (by rw [pp]; simp [Triple.pair])
  · exact on_P hq line (by rw [pp]; simp [Triple.pair])
  · exact on_Q hq line (by rw [qq]; simp [Triple.pair])
  · exact on_Q hq line (by rw [qq]; simp [Triple.pair])
  · exact eq

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree
end
