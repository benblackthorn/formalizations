module

public import ConductorDescent.Interval.TrianglePentagons
public import ConductorDescent.Interval.TriangleMeasure
import ConductorDescent.Boundary.Splitting
import ConductorDescent.Interval.ShortLengths

/-!
# The possible corrected lists on eighteen occurrences

When the available cycles have lengths three or five, only six
triangles or one triangle and three pentagons are possible. Neither
a seventeen-cycle nor a thirteen-cycle can be used with the two
corrections and the support bound.
-/

public section

namespace ConductorDescent.Interval.Triangles

open Boundary

variable {k p : ℕ} {X Y : Multiset ℂ} {a : ℂ}

/-- The multiplicity of a letter on one prime cycle. -/
theorem cycle_multiplicity (pp : p.Prime) (nz : a ≠ 0) (z : ℂ) :
    (cycleBag p a).count z = if z ^ p = a ^ p then 1 else 0 := by
  split
  next eq =>
    have nd : (cycleBag p a).Nodup :=
      Multiset.Nodup.map (cycle_entry_injective pp nz) Finset.univ.nodup
    exact Multiset.nodup_iff_count_eq_one.mp nd _ (cycle_mem pp nz eq)
  next ne =>
    exact Multiset.count_eq_zero.mpr (fun h => ne (cycle_power pp h))

theorem Balanced.add (hx : Balanced X) (hy : Balanced Y) : Balanced (X + Y) := by
  intro u v eq
  rw [Multiset.count_add, Multiset.count_add, hx _ _ eq, hy _ _ eq]

theorem balanced_triangle (nz : a ≠ 0) : Balanced (cycleBag 3 a) := by
  intro u v eq
  rw [cycle_multiplicity (by decide) nz, cycle_multiplicity (by decide) nz, eq]

private theorem short_lengths (ko : Odd k) (least : 3 = k.minFac)
    (none7 : ∀ u ∈ roots k, ∀ Z, Cycles k Z → X = cycleBag 7 u + Z → False)
    (supp : Support X) (size : X.card = 18)
    (twice : 2 ≤ X.count 1) (pp : p.Prime) (dv : p ∣ k) (ha : a ∈ roots k)
    (cyc : Cycles k Y) (eq : X = cycleBag p a + Y) : p = 3 ∨ p = 5 := by
  have len : p + Y.card = 18 := by simpa only [eq, Multiset.card_add, card_cycleBag] using size
  have candidates : p = 3 ∨ p = 5 ∨ p = 11 ∨ p = 13 ∨ p = 17 := by
    have lo := odd_ge_three pp (ko.of_dvd_nat dv)
    have ne : p ≠ 7 := by
      intro e
      subst p
      exact none7 a ha _ cyc eq
    have check : ∀ x : Fin 19, x.val.Prime → x.val = 2 ∨ x.val = 3 ∨ x.val = 5 ∨
        x.val = 7 ∨ x.val = 11 ∨ x.val = 13 ∨ x.val = 17 := by decide
    specialize check ⟨p, by omega⟩ pp
    simp only at check
    omega
  rcases candidates with c | c | rfl | rfl | rfl
  · exact .inl c
  · exact .inr c
  · have seven : Y.card = 7 := by omega
    have odd : Odd Y.card := by rw [seven]; decide
    obtain ⟨_, _, u, hu, h⟩ := one_of_odd ko least cyc odd (by omega)
    rw [seven] at h
    exact (none7 u hu _ (.cons 11 a pp dv ha .nil)
      (by rw [add_zero, eq, h, add_comm])).elim
  · obtain ⟨q, b, qp, _, hb, part⟩ := cyc.one_if_short (by omega) (by omega)
    rw [part, card_cycleBag] at len
    obtain rfl : q = 5 := by omega
    rw [part] at eq
    rw [eq, Multiset.count_add, cycle_multiplicity pp (letter_ne_zero ko.pos.ne' ha),
      cycle_multiplicity qp (letter_ne_zero ko.pos.ne' hb), one_pow, one_pow] at twice
    have aa : a ^ 13 = 1 := by split_ifs at twice <;> first | omega | exact Eq.symm ‹_›
    have bb : b ^ 5 = 1 := by split_ifs at twice <;> first | omega | exact Eq.symm ‹_›
    exact (supp.no_thirteen ko.pos.ne' ha hb aa bb (by rw [eq]; exact le_self_add)
      (by rw [eq]; exact le_add_self)).elim
  · obtain ⟨q, b, qp, _, _, part⟩ := cyc.one_if_short (by omega) (by omega)
    rw [part, card_cycleBag] at len
    have := qp.two_le
    omega

private theorem polygons (cyc : Cycles k X)
    (only : ∀ p a, p.Prime → p ∣ k → a ∈ roots k → ∀ Y, Cycles k Y →
      X = cycleBag p a + Y → p = 3 ∨ p = 5) :
    ∃ r s : ℕ, X.card = 3 * r + 5 * s ∧
      ∃ f : Fin r → ℂ, ∃ g : Fin s → ℂ, IsRow k f ∧ IsRow k g ∧
        X = (∑ i, cycleBag 3 (f i)) + ∑ i, cycleBag 5 (g i) := by
  induction cyc with
  | nil =>
    exact ⟨0, 0, by simp, Fin.elim0, Fin.elim0, fun i => i.elim0,
      fun i => i.elim0, by simp⟩
  | @cons p a pp dv ha Y tail ih =>
    have step : ∀ q b, q.Prime → q ∣ k → b ∈ roots k → ∀ Z, Cycles k Z →
        Y = cycleBag q b + Z → q = 3 ∨ q = 5 := by
      intro q b qp qd hb Z cz ez
      exact only q b qp qd hb _ (.cons p a pp dv ha cz) (by rw [ez, add_left_comm])
    obtain ⟨r, s, size, f, g, hf, hg, eq⟩ := ih step
    rcases only p a pp dv ha _ tail rfl with rfl | rfl
    · refine ⟨r + 1, s, ?_, Fin.cons a f, g, ?_, hg, ?_⟩
      · rw [Multiset.card_add, card_cycleBag, size]; omega
      · intro i
        exact Fin.cases ha (fun j => by rw [Fin.cons_succ]; exact hf j) i
      · rw [Fin.sum_univ_succ, Fin.cons_zero, eq, add_assoc]
        simp only [Fin.cons_succ]
    · refine ⟨r, s + 1, ?_, f, Fin.cons a g, hf, ?_, ?_⟩
      · rw [Multiset.card_add, card_cycleBag, size]; omega
      · intro i
        exact Fin.cases ha (fun j => by rw [Fin.cons_succ]; exact hg j) i
      · rw [Fin.sum_univ_succ, Fin.cons_zero, eq, add_left_comm]
        simp only [Fin.cons_succ]

/-- The only other candidate besides a balanced list is a triangle
and three pentagons, with their original phases. -/
theorem alternatives (ko : Odd k) (least : 3 = k.minFac)
    (none7 : ∀ u ∈ roots k, ∀ Z, Cycles k Z → X = cycleBag 7 u + Z → False)
    (supp : Support X) (size : X.card = 18) (twice : 2 ≤ X.count 1)
    (cyc : Cycles k X) :
    Balanced X ∨ ∃ a ∈ roots k, ∃ b ∈ roots k, ∃ c ∈ roots k, ∃ d ∈ roots k,
      X = cycleBag 3 a + (cycleBag 5 b + cycleBag 5 c + cycleBag 5 d) := by
  obtain ⟨r, s, len, f, g, hf, hg, eq⟩ := polygons cyc fun _ _ pp pd ha _ tail h =>
    short_lengths ko least none7 supp size twice pp pd ha tail h
  rcases (show r = 6 ∧ s = 0 ∨ r = 1 ∧ s = 3 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left
    rw [eq, show (∑ i, cycleBag 5 (g i)) = 0 by simp, add_zero]
    intro x y e
    rw [Multiset.count_sum', Multiset.count_sum']
    exact Finset.sum_congr rfl fun i _ => balanced_triangle (letter_ne_zero ko.pos.ne' (hf i)) x y e
  · right
    exact ⟨f 0, hf 0, g 0, hg 0, g 1, hg 1, g 2, hg 2,
      by simpa only [Fin.sum_univ_one, Fin.sum_univ_three] using eq⟩

end ConductorDescent.Interval.Triangles
