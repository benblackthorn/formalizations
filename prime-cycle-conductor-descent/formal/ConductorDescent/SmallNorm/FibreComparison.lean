module

import ConductorDescent.SmallNorm.FibreChoice
public import ConductorDescent.SmallNorm.FibreRead
public import ConductorDescent.SmallNorm.FibreProgram

/-!
# Why the comparisons exclude a pair

The corrected congruences make the two principal keys add to
a constant. The first comparison then picks one of the two rows.
The ratio of its first two representatives gives complementary
keys on the second comparison as well, which is impossible.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

open Boundary

universe u

variable {G : Type u} [Group G] [Fintype G] {e : Fin 10 ≃ G} {A B : G → ℂ}
  {k m n w v l : ℕ} {H K : ℕ → ℂ} {U : Fin 10 → ℂ} {q : ℂ} {d : Bool} {s : Filter}

private theorem compare (h : Data k A B) (c : Clock d e) (x y : G)
    (marks : q = 1 ∧ l = 1 ∨ q ^ 3 ≠ 1 ∧ l = 0) :
    Balanced l (ratios (based e x A) d q) (ratios (based e y B) d q) := by
  intro j hj low r
  have nonzero : e r.succ ≠ 1 := fun eq =>
    Fin.succ_ne_zero r (e.injective (eq.trans c.one.symm))
  have p := h.balanced (e r.succ) nonzero (q * root 3 ^ 0) (q * root 3 ^ j)
    (by rw [mul_pow, mul_pow, period_cube, period_cube])
  have zero : (if 1 = q * root 3 ^ 0 then 2 else 0) = 2 * l := by
    rcases marks with ⟨rfl, rfl⟩ | ⟨other, rfl⟩
    · simp
    have ne : 1 ≠ q := by rintro rfl; simp at other
    simp [ne]
  have not_one : 1 ≠ q * root 3 ^ j := by
    intro eq
    rcases marks with ⟨rfl, _⟩ | ⟨other, _⟩
    · rw [one_mul] at eq
      have := phase_equal ((pow_zero (root 3)).trans eq)
      omega
    apply other
    have eq3 := congrArg (· ^ 3) eq
    rw [one_pow, mul_pow, period_cube, mul_one] at eq3
    exact eq3.symm
  rw [pooled, pooled, zero, ite_eq_right not_one, zero_add, c.count x, c.count y B,
    c.count x, c.count y B] at p
  exact p

private def key (d : Bool) (w : ℕ) := principal (loops (record d w))

private theorem initial (h : accepts s m (record d w) = true) :
    firstTest s (key d w) = true := (Bool.and_eq_true _ _).mp h |>.1

private theorem tests (h : accepts s m (record d w) = true)
    (large : 2 ≤ role s (key d w)) :
    (marked s (key d w) = true → 2 ≤ m) ∧
    ∀ l, Found m l (marked s (key d w)) →
      nextTest s (key d w) (cross (gather (record d w) l)) = true := by
  unfold key at *
  simp only [accepts, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at h
  obtain ⟨atLeast, all⟩ := h.2.resolve_left (not_lt_of_ge large)
  constructor
  · intro mark
    exact atLeast.resolve_left (by rw [mark]; decide)
  intro l ok
  have checked := allBefore_get all ok.1
  rw [ok.2] at checked
  exact checked

private theorem ratio (b : Bases k m H) (two : 2 ≤ m) :
    ∃ q : ℂ, q ∈ roots k ∧ q ^ 3 ≠ 1 ∧ 2 ≤ m ∧ q * H 1 = H 0 := by
  have u := b.root 0 (by omega)
  have v := b.root 1 two
  have prod : H 0 * star (H 1) * H 1 = H 0 := by
    rw [mul_assoc, mul_comm (star _), Wave.mul_star b.odd v, mul_one]
  refine ⟨_, letter_product_star u v, ?_, two, prod⟩
  intro eq
  have same := congrArg (· ^ 3) prod
  rw [mul_pow, eq, one_mul] at same
  exact one_ne_zero (b.separate 1 0 two (by omega) same)

private theorem check_match (b : Bases k m H) (u : Spells m H U w) (rootQ : q ∈ roots k)
    (other : q ^ 3 ≠ 1) (mark : marked s (key d w) = true → 2 ≤ m ∧ q * H 1 = H 0)
    (h : accepts s m (record d w) = true) (large : 2 ≤ role s (key d w)) :
    ∃ f, Reads (ratios U d q) f ∧ nextTest s (key d w) (cross f) = true := by
  obtain ⟨l, bound, good, sel⟩ := selection b rootQ other
  refine ⟨_, read_gather d b u sel, (tests h large).2 l (found b.pos b.bound bound good ?_)⟩
  intro hm
  obtain ⟨two, eq⟩ := mark hm
  exact (sel 0 1 0 (by omega) two (by decide)).mpr (by rw [pow_zero, mul_one, eq])

omit [Fintype G] in
theorem incompatible_of_balanced {x y : G}
    (principal : Balanced 1 (ratios (based e x A) d 1) (ratios (based e y B) d 1))
    (crossing : ∀ q ∈ roots k, q ^ 3 ≠ 1 →
      Balanced 0 (ratios (based e x A) d q) (ratios (based e y B) d q))
    (a : Bases k m H) (b : Bases k n K)
    (u : Spells m H (based e x A) w) (z : Spells n K (based e y B) v)
    (hw : test d m w = true) (hv : test d n v = true) : False := by
  let t := useFilter d
  have hw' : accepts t m (record d w) = true := hw
  have hv' : accepts t n (record d v) = true := hv
  have sum : key d w + key d v = top := principal_add (read_loops d a u) (read_loops d b z)
    principal
  obtain ⟨sa, sb, diff⟩ := first_pair sum (initial hw') (initial hv')
  have pick : ∃ q : ℂ, q ∈ roots k ∧ q ^ 3 ≠ 1 ∧
      (marked t (key d w) = true → 2 ≤ m ∧ q * H 1 = H 0) ∧
      (marked t (key d v) = true → 2 ≤ n ∧ q * K 1 = K 0) := by
    by_cases left : marked t (key d w) = true
    · obtain ⟨q, r, o, eq⟩ := ratio a ((tests hw' sa).1 left)
      exact ⟨q, r, o, fun _ => eq, fun p => (diff (left.trans p.symm)).elim⟩
    have right : marked t (key d v) = true := by
      cases hv : marked t (key d v)
      · exact (diff ((Bool.eq_false_iff.mpr left).trans hv.symm)).elim
      rfl
    obtain ⟨q, r, o, eq⟩ := ratio b ((tests hv' sb).1 right)
    exact ⟨q, r, o, fun p => (left p).elim, fun _ => eq⟩
  obtain ⟨q, rootQ, other, markA, markB⟩ := pick
  obtain ⟨f, rf, tf⟩ := check_match a u rootQ other markA hw' sa
  obtain ⟨g, rg, tg⟩ := check_match b z rootQ other markB hv' sb
  have first := initial hw'
  rw [firstTest, Bool.and_eq_true, bne_iff_ne] at first
  exact next_pair sum first.1 (cross_add rf rg (crossing q rootQ other)) tf tg

theorem incompatible (h : Data k A B) (c : Clock d e) {x y : G}
    (a : Bases k m H) (b : Bases k n K)
    (u : Spells m H (based e x A) w) (z : Spells n K (based e y B) v)
    (hw : test d m w = true) (hv : test d n v = true) : False := by
  exact incompatible_of_balanced (compare h c x y (.inl ⟨rfl, rfl⟩))
    (fun _ _ ne => compare h c x y (.inr ⟨ne, rfl⟩)) a b u z hw hv

end ConductorDescent.SmallNorm.Time.Ten.Fibre
