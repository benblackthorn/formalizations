module

public import ConductorDescent.SmallNorm.Labels
public import ConductorDescent.SmallNorm.CycleLengths
public import ConductorDescent.SmallNorm.EqualPowers

/-!
# Labels from a short row partition

If one row consists of two q-cycles, every projected q-cycle meeting
that row uses the base label or an oriented ratio of the qth powers
of the two phases.
If a power coprime to q gives at most p labels on the other row and
p(p−1)+1 < q, that row and the corrections cannot supply a q-cycle.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

universe u

variable {k p q r m : ℕ} {X : Multiset ℂ} {a b : ℂ}

/-- At most two labels after collapsing both blocks. -/
theorem Two.labels (h : Two k p q X) (pp : p.Prime) (qp : q.Prime) (pd : p ∣ m) (qd : q ∣ m) :
    (powerImage m X).card ≤ 2 := by
  obtain ⟨_, _, a, _, b, _, eq⟩ := h
  rw [eq]
  exact (labels_add _ _ _).trans (Nat.add_le_add (labels_cycle pp pd a) (labels_cycle qp qd b))

theorem Three.labels (h : Three k p q r X) (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (pd : p ∣ m) (qd : q ∣ m) (rd : r ∣ m) : (powerImage m X).card ≤ 3 := by
  obtain ⟨_, a, _, Y, tail, eq⟩ := h
  rw [eq]
  exact (labels_add _ _ _).trans
    (Nat.add_le_add (labels_cycle pp pd a) (tail.labels qp rp qd rd))

theorem extra_labels {S : Finset (Fin 7)} (sd : 7 ∣ m)
    (h : (powerImage m X).card ≤ p) : (powerImage m (seventhBag S + X)).card ≤ 1 + p :=
  (labels_add _ _ _).trans (Nat.add_le_add (labels_seventh sd _) h)

theorem unit_power (hk : 0 < k) (ha : a ∈ roots k) (q : ℕ) :
    a ^ q * star (a ^ q) = 1 := by
  rw [star_eq_inv hk.ne' (letter_pow ha), mul_inv_cancel₀
    (pow_ne_zero q (letter_ne_zero hk.ne' ha))]

variable {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

omit [Group G] in
private theorem two_equal (hk : 0 < k) (qp : q.Prime) (ha : a ∈ roots k) (hb : b ∈ roots k)
    (h : rowBag A = cycleBag q a + cycleBag q b) (x y : G) :
    ThreeLabels (a ^ q * star (b ^ q)) ((A x * star (A y)) ^ q) := by
  have hit (i : G) : A i ^ q = a ^ q ∨ A i ^ q = b ^ q := by
    have mem : A i ∈ rowBag A := Multiset.mem_map_of_mem A (mem_univ_val _)
    rw [h] at mem
    exact (Multiset.mem_add.mp mem).imp (cycle_power qp) (cycle_power qp)
  rw [mul_pow, ← star_pow]
  rcases hit x with hx | hx <;> rcases hit y with hy | hy <;> rw [hx, hy]
  · exact .inl (unit_power hk ha q)
  · exact .inr (.inl rfl)
  · exact .inr (.inr (by rw [star_mul, star_star]))
  exact .inl (unit_power hk hb q)

/-- The ratio constraint holds for every q-cycle of the corrected list
when the other row alone has too few labels to supply it. -/
theorem projected_labels (hk : 0 < k) (qp : q.Prime) (ha : a ∈ roots k) (hb : b ∈ roots k)
    (h : rowBag A = cycleBag q a + cycleBag q b) (row : IsRow k B) (cop : q.Coprime m)
    (few : (powerImage m (rowBag B)).card ≤ p) (size : p * (p - 1) + 1 < q)
    (t : G) {u : ℂ} (hu : u ∈ roots k) (sub : cycleBag q u ≤ rowBag (correctedList A B t)) :
    ThreeLabels (a ^ q * star (b ^ q)) (u ^ q) := by
  by_contra other
  let s := insert 1 (ratios (powerImage m (rowBag B)))
  have bound : s.card < q := ((card_insert_le _ _).trans
    (Nat.succ_le_succ (ratios_bound few))).trans_lt size
  have cover : powerImage m (cycleBag q u) ⊆ s := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hz)
    have eq := cycle_power qp hw
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le sub hw)
    simp only [s, mem_insert]
    rcases i with (_ | x) | (_ | x)
    · exact .inl (one_pow _)
    · exact (other (eq ▸ two_equal hk qp ha hb h x (x * t))).elim
    · exact .inl (one_pow _)
    exact ratio_hit hk row x (x * t) m
  exact bound.not_ge ((labels_exact hk hu qp cop).symm.trans_le (card_le_card cover))

end ConductorDescent.SmallNorm
