module

public import ConductorDescent.Interval.FortyNineAdjugate
public import ConductorDescent.Interval.BasisCompress

/-!
# Determinants of the compressed comparisons

An obstruction with a free row or only two representatives
would have determinant of absolute value at most ten.
The only nonunit possibility is seven, which the relaxed
system absorbs. Thus any remaining obstruction kills all
three representatives with a single larger prime.
-/

public section

namespace ConductorDescent.Interval.FortyNine

universe u v

open Boundary Finset Labels Motion ConductorDescent.Interval.Basis
open scoped Classical

open Matrix

variable {k : ℕ} {I : Type} [Fintype I] [DecidableEq I] {f : Place → Label k}
    {x : I → Label k} {a : Place → Row I} {M : Matrix I I ℤ} {F : Finset I}

private theorem unit_or_seven (lo : 7 ≤ k.minFac) {d : ℕ} (pos : 0 < d) (hi : d ≤ 10) :
    d.Coprime k ∨ d = 7 := by
  by_cases good : d.Coprime k
  · exact .inl good
  obtain ⟨q, qp, dv, dk⟩ := Nat.Prime.not_coprime_iff_dvd.mp good
  have := Nat.minFac_le_of_dvd qp.two_le dk
  have := Nat.le_of_dvd pos dv
  have check : ∀ j : Fin 11, j.val.Prime → 7 ≤ j.val → j.val = 7 := by decide
  have eq := check ⟨q, by omega⟩ qp (by change 7 ≤ q; omega)
  change q = 7 at eq
  subst q
  exact .inr (by omega)

private theorem small (lo : 7 ≤ k.minFac) (g : Final (Comparison a x) M F)
    (eq : ∀ i, eval (a i) x = f i) (lift : ∀ i, ∃ y, (7 : ℕ) • y = x i)
    (hi : M.det.natAbs ≤ 10) : Loose f := by
  rcases unit_or_seven lo (Int.natAbs_pos.mpr g.nz) hi with cop | seven
  · exact relaxed (span eq (g.generate (fun _ h => h.2) lift cop))
  exact restore eq (adjugate g (fun _ h => h.2) lift seven)

theorem two {x : Fin 2 → Label k} (h : Cover x f) (lo : 7 ≤ k.minFac)
    (nz : ∀ i, x i ≠ 0) (lift : ∀ i, ∃ y, (7 : ℕ) • y = x i) : Loose f := by
  obtain ⟨a, low, eq⟩ := h.forms
  obtain ⟨M, F, g, _⟩ := (Frame.start (Comparison a x)).finish
  exact small lo g eq lift (square (g.bounded low lo nz))

theorem three {x : Fin 3 → Label k} (h : Cover x f) (lo : 7 ≤ k.minFac)
    (nz : ∀ i, x i ≠ 0) (lift : ∀ i, ∃ y, (7 : ℕ) • y = x i) (bad : ¬ Loose f) :
    ∃ q, Nat.Prime q ∧ 11 ≤ q ∧ q ≤ 31 ∧ ∀ i, q • f i = 0 := by
  obtain ⟨a, low, eq⟩ := h.forms
  obtain ⟨M, F, g, _⟩ := (Frame.start (Comparison a x)).finish
  have bound := g.bounded low lo nz
  have empty : F = ∅ := by
    by_contra ne
    obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.mp ne
    exact bad (small lo g eq lift (flat bound (i := i) (by rw [g.free _ hi, unit_size])))
  subst F
  have pos := Int.natAbs_pos.mpr g.nz
  have top := cube bound
  have nc : ¬ M.det.natAbs.Coprime k := fun cop =>
    bad (relaxed (span eq (g.generate (fun _ r => r.2) lift cop)))
  obtain ⟨q, qp, dv, dk⟩ := Nat.Prime.not_coprime_iff_dvd.mp nc
  have least := Nat.minFac_le_of_dvd qp.two_le dk
  have killed (i) : q • f i = 0 := by
    rw [← eq]
    unfold eval
    rw [smul_sum]
    refine sum_eq_zero fun j _ => ?_
    rw [smul_comm]
    have hit := int_hit (g.killed (x := x) (fun _ r => r.2) j)
    obtain ⟨m, me⟩ := dv
    have ne : m ≠ 0 := fun e => pos.ne' (by rw [me, e, mul_zero])
    have lt : m < k.minFac := by
      by_contra! high
      have := Nat.mul_le_mul (lo.trans least) (lo.trans high)
      omega
    have p : q • x j = 0 := small_multiple ne lt (by rw [← mul_smul, mul_comm, ← me]; exact hit)
    rw [p, smul_zero]
  have check : ∀ j : Fin 11, j.val.Prime → 7 ≤ j.val → j.val = 7 := by decide
  refine ⟨q, qp, ?_, (Nat.le_of_dvd pos dv).trans top, killed⟩
  by_contra! low
  have eq := check ⟨q, low⟩ qp (lo.trans least)
  change q = 7 at eq
  subst q
  exact bad (zero killed)

end ConductorDescent.Interval.FortyNine
