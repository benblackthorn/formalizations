module

public import ConductorDescent.Interval.TriangleReading
public import ConductorDescent.Interval.TriangleInterior

/-!
# Removing rows with just two distinct phase classes

A row with three classes has one of the twelve layouts selected by
the internal test. A row with a repeated class is wholly ternary.
In the latter case the unused representatives may be any nonzero
numbers whose cubes are distinct from each other and from one.
-/

public section

namespace ConductorDescent.Interval.Triangles

open Boundary

/-- The possible symbolic shapes after testing the internal products. -/
@[expose]
def Eligible (k : ℕ) (W : Fin 8 → ℂ) : Prop :=
  IsRow 3 W ∨ ∃ i ∈ candidates, ∃ a ∈ roots k, ∃ b ∈ roots k,
    Palette ![1, a, b] ∧ W = value ![1, a, b] ∘ distinct i

private theorem palette {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (pa : a ^ 3 ≠ 1) (pb : b ^ 3 ≠ 1) (ne : a ^ 3 ≠ b ^ 3) : Palette ![1, a, b] := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i
    fin_cases i <;> first | exact one_ne_zero | exact ha | exact hb
  intro i j h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (pa (h.trans (one_pow _))).elim
    | exact (pb (h.trans (one_pow _))).elim
    | exact (pa (h.symm.trans (one_pow _))).elim
    | exact (pb (h.symm.trans (one_pow _))).elim
    | exact (ne h).elim
    | exact (ne h.symm).elim

private theorem one_other {k : ℕ} (hk : k ≠ 0) {a : ℂ}
    (ha : a ∈ roots k) (pa : a ^ 3 ≠ 1) : Palette ![1, a, 2] := by
  apply palette (letter_ne_zero hk ha) (by norm_num) pa (by norm_num)
  intro eq
  have abs := congrArg norm eq
  rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one ha hk] at abs
  norm_num at abs

private theorem inspect {k : ℕ} (hk : k ≠ 0) (i : Layout) {a b : ℂ}
    (ha : a ∈ roots k) (hb : b ∈ roots k) :
    ∃ W : Code, score true 1 (arrange i (array a b)) = internal W ∧
      admitted W ∧ (partner W → Eligible k (arrange i (array a b))) := by
  have eq {f : Fin 3 → ℂ} (p : Palette f) (s u : Symbol)
      (l : value f s = a) (r : value f u = b) :
      score true 1 (arrange i (array a b)) = internal (code i s u) := by
    rw [← internal_score p, evaluate_code p, l, r]
  by_cases pa : a ^ 3 = 1
  · obtain ⟨x, ex⟩ := same_cube one_ne_zero (pa.trans (one_pow 3).symm)
    by_cases pb : b ^ 3 = 1
    · obtain ⟨y, ey⟩ := same_cube one_ne_zero (pb.trans (one_pow 3).symm)
      have p : Palette ![1, 2, 3] := palette (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
      refine ⟨_, eq p (0, x) (0, y) ex.symm ey.symm, ternary_test x y i, fun _ => .inl ?_⟩
      have all : IsRow 3 (array a b) := by
        intro j
        have base (u : ℂ) (e : u ^ 3 = 1) (l : Fin 3) : u * root 3 ^ l.val ∈ roots 3 := by
          show (u * root 3 ^ l.val) ^ 3 = 1
          rw [mul_pow, e, cubic_pow, one_mul]
        have first (u : ℂ) (e : u ^ 3 = 1) : u * root 3 ∈ roots 3 :=
          by simpa using base u e 1
        fin_cases j <;> first
          | exact (root_primitive 3 (by decide)).pow_eq_one
          | exact cubic_pow 2
          | exact pa
          | exact pb
          | exact first a pa
          | exact first b pb
          | exact base a pa 2
          | exact base b pb 2
      exact fun _ => all _
    · have p := one_other hk hb pb
      exact ⟨_, eq p (0, x) (1, 0) ex.symm (by simp [value]), (marked_test x i).1,
        fun m => ((marked_test x i).2 m).elim⟩
  have p := one_other hk ha pa
  by_cases pb : b ^ 3 = 1
  · obtain ⟨y, ey⟩ := same_cube one_ne_zero (pb.trans (one_pow 3).symm)
    exact ⟨_, eq p (1, 0) (0, y) (by simp [value]) ey.symm, (other_marked_test y i).1,
      fun m => ((other_marked_test y i).2 m).elim⟩
  by_cases same : a ^ 3 = b ^ 3
  · obtain ⟨y, ey⟩ := same_cube (letter_ne_zero hk ha) same.symm
    exact ⟨_, eq p (1, 0) (1, y) (by simp [value]) ey.symm, (repeated_test y i).1,
      fun m => ((repeated_test y i).2 m).elim⟩
  have full := palette (letter_ne_zero hk ha) (letter_ne_zero hk hb) pa pb same
  refine ⟨_, eq full (1, 0) (2, 0) (by simp [value]) (by simp [value]), (distinct_test i).1,
    fun h => .inr ⟨i, (distinct_test i).2 h, a, ha, b, hb, full, ?_⟩⟩
  simp [distinct, evaluate_code full, value]

theorem eligible_pair {k : ℕ} (ko : Odd k) (dv : 3 ∣ k) {A B : CyclicTime 8 → ℂ}
    (ha : IsRow k A) (hb : IsRow k B) (sa : rowSum A = -1) (sb : rowSum B = -1)
    (h : ∀ t, t ≠ 1 → Balanced (rowBag (correctedList A B t))) :
    ∃ u v, Eligible k (atOrigin A u) ∧ Eligible k (atOrigin B v) := by
  obtain ⟨u, i, a, ha', b, hb', l⟩ := layout ko dv ha sa
  obtain ⟨v, j, c, hc, d, hd, r⟩ := layout ko dv hb sb
  obtain ⟨W, left, ac, lp⟩ := inspect ko.pos.ne' i ha' hb'
  obtain ⟨V, right, bc, rp⟩ := inspect ko.pos.ne' j hc hd
  have hit := pooled ko.pos.ne' ha hb h u v true 1
  change atOrigin A u = _ at l
  change atOrigin B v = _ at r
  rw [l, r, left, right] at hit
  change 6131 ∣ internal W + internal V at hit
  refine ⟨u, v, ?_⟩
  rw [l, r]
  constructor
  · apply lp
    rw [partner, show (6131 - internal W % 6131) % 6131 = internal V % 6131 by omega]
    exact bc
  · apply rp
    rw [partner, show (6131 - internal V % 6131) % 6131 = internal W % 6131 by omega]
    exact ac

end ConductorDescent.Interval.Triangles
