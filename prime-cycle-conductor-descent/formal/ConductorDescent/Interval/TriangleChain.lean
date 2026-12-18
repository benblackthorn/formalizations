module

public import ConductorDescent.Interval.TriangleEdges

/-!
# Repetition of a directed quotient

On three distinct labels in a group of odd order, two occurrences
of a nonidentity quotient d form a chain. If d is not cubic, the
quotient d squared occurs just once in the chain. The fourth power
can occur only if the fifth power is one.
-/

public section

namespace ConductorDescent.Interval.Triangles

variable {X : Fin 3 → ℂ} {d : ℂ}

theorem edge_iff {i j : Fin 3} : (i, j) ∈ edges X d ↔ X i / X j = d := by
  simp [edges]

theorem edge_pos (X : Fin 3 → ℂ) (i j : Fin 3) : 0 < (edges X (X i / X j)).card :=
  Finset.card_pos.mpr ⟨(i, j), edge_iff.mpr rfl⟩

private theorem chain (nonzero : ∀ i, X i ≠ 0) (shape : X = 1 ∨ Function.Injective X)
    (sq : d ^ 2 ≠ 1) (two : 2 ≤ (edges X d).card) :
    ∃ u v w, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ X u / X v = d ∧ X v / X w = d := by
  obtain ⟨⟨a, b⟩, l, ⟨c, e⟩, r, diff⟩ := Finset.one_lt_card.mp two
  rw [edge_iff] at l r
  have ne : d ≠ 1 := by rintro rfl; exact sq (one_pow _)
  have inj : Function.Injective X := shape.resolve_left (by
    rintro rfl
    exact ne (by simpa using l.symm))
  have ab : a ≠ b := by rintro rfl; exact ne (l.symm.trans (div_self (nonzero _)))
  have ce : c ≠ e := by rintro rfl; exact ne (r.symm.trans (div_self (nonzero _)))
  have ac : a ≠ c := by
    rintro rfl
    have products := (div_eq_div_iff (nonzero b) (nonzero e)).mp (l.trans r.symm)
    have h : b = e := inj (mul_left_cancel₀ (nonzero a) products.symm)
    exact diff (by rw [h])
  have be : b ≠ e := by
    rintro rfl
    exact ac (inj ((div_left_inj₀ (nonzero b)).mp (l.trans r.symm)))
  have next : a = e ∨ b = c := by
    have check : ∀ i j l m : Fin 3, i ≠ j → l ≠ m → i ≠ l → j ≠ m → i = m ∨ j = l :=
      by decide
    exact check a b c e ab ce ac be
  rcases next with h | h
  · subst e
    have cb : c ≠ b := by
      rintro rfl
      apply sq
      exact (pow_two d).trans ((congrArg₂ (· * ·) l.symm r.symm).trans
        ((div_mul_div_cancel₀ (nonzero _)).trans (div_self (nonzero _))))
    exact ⟨c, a, b, ce, ab, cb, r, l⟩
  · subst c
    have ae : a ≠ e := by
      rintro rfl
      apply sq
      exact (pow_two d).trans ((congrArg₂ (· * ·) l.symm r.symm).trans
        ((div_mul_div_cancel₀ (nonzero _)).trans (div_self (nonzero _))))
    exact ⟨a, b, e, ab, ce, ae, l, r⟩

private theorem possibilities (nonzero : ∀ i, X i ≠ 0)
    {u v w : Fin 3} (uv : u ≠ v) (vw : v ≠ w) (uw : u ≠ w)
    (a : X u / X v = d) (b : X v / X w = d)
    {q : ℂ} {e : Fin 3 × Fin 3} (h : e ∈ edges X q) :
    q = 1 ∨ (q = d ∧ (e = (u, v) ∨ e = (v, w))) ∨
      (q = d ^ 2 ∧ e = (u, w)) ∨ q * d = 1 ∨ q * d ^ 2 = 1 := by
  have all : ∀ x : Fin 3, x = u ∨ x = v ∨ x = w := by
    have check : ∀ i j m : Fin 3, i ≠ j → j ≠ m → i ≠ m →
        ∀ x : Fin 3, x = i ∨ x = j ∨ x = m := by decide
    exact check u v w uv vw uw
  have c : X u / X w = d ^ 2 :=
    (div_mul_div_cancel₀ (nonzero v)).symm.trans ((congrArg₂ (· * ·) a b).trans (pow_two d).symm)
  have reverse {r : ℂ} {i j : Fin 3} (eq : X i / X j = r) : X j / X i * r = 1 := by
    rw [← eq, div_mul_div_cancel₀ (nonzero _), div_self (nonzero _)]
  rcases e with ⟨i, j⟩
  rw [edge_iff] at h
  subst q
  rcases all i with rfl | rfl | rfl <;> rcases all j with rfl | rfl | rfl <;>
    first
    | exact .inl (div_self (nonzero _))
    | exact .inr (.inl ⟨a, .inl rfl⟩)
    | exact .inr (.inl ⟨b, .inr rfl⟩)
    | exact .inr (.inr (.inl ⟨c, rfl⟩))
    | exact .inr (.inr (.inr (.inl (reverse a))))
    | exact .inr (.inr (.inr (.inl (reverse b))))
    | exact .inr (.inr (.inr (.inr (reverse c))))

/-- In an odd-order group squaring cannot turn a nonidentity element
into the identity. -/
theorem no_square {k : ℕ} (ko : Odd k) (hd : d ∈ roots k) (ne : d ≠ 1) : d ^ 2 ≠ 1 := by
  intro eq
  obtain ⟨j, rfl⟩ := ko
  change d ^ (2 * j + 1) = 1 at hd
  rw [pow_succ, pow_mul, eq, one_pow, one_mul] at hd
  exact ne hd

theorem chain_counts {k : ℕ} (ko : Odd k) (hd : d ∈ roots k) (nc : d ^ 3 ≠ 1)
    (nonzero : ∀ i, X i ≠ 0) (shape : X = 1 ∨ Function.Injective X)
    (two : 2 ≤ (edges X d).card) :
    (edges X d).card ≤ 2 ∧ (edges X (d ^ 2)).card = 1 ∧
    (0 < (edges X (d ^ 4)).card → d ^ 5 = 1) := by
  have nz := Boundary.letter_ne_zero ko.pos.ne' hd
  have ne : d ≠ 1 := by rintro rfl; exact nc (one_pow _)
  have ns := no_square ko hd ne
  have fourth : d ^ 4 ≠ 1 := by
    rw [show 4 = 2 * 2 by rfl, pow_mul]
    exact no_square ko (Boundary.letter_pow hd) ns
  have sixth : d ^ 6 ≠ 1 := by
    rw [show 6 = 3 * 2 by rfl, pow_mul]
    exact no_square ko (Boundary.letter_pow hd) nc
  have diff : d ^ 2 ≠ d := by
    intro h
    exact ne (mul_left_cancel₀ nz ((pow_two d).symm.trans (h.trans (mul_one d).symm)))
  obtain ⟨u, v, w, uv, vw, uw, a, b⟩ := chain nonzero shape ns two
  have cases := @possibilities X d nonzero u v w uv vw uw a b
  refine ⟨?_, ?_, ?_⟩
  · have sub : edges X d ⊆ {(u, v), (v, w)} := by
      intro e hit
      rcases cases hit with h | ⟨_, h⟩ | ⟨h, _⟩ | h | h
      · exact (ne h).elim
      · simpa using h
      · exact (diff h.symm).elim
      · exact (ns ((pow_two _).trans h)).elim
      · exact (nc ((pow_succ' _ _).trans h)).elim
    exact (Finset.card_le_card sub).trans (by simp [uv])
  · apply Finset.card_eq_one.mpr
    refine ⟨(u, w), ?_⟩
    ext e
    constructor
    · intro hit
      rcases cases hit with h | ⟨h, _⟩ | ⟨_, h⟩ | h | h
      · exact (ns h).elim
      · exact (diff h).elim
      · exact Finset.mem_singleton.mpr h
      · exact (nc ((pow_succ _ _).trans h)).elim
      · exact (fourth ((pow_add _ 2 2).trans h)).elim
    · intro he
      obtain rfl := Finset.mem_singleton.mp he
      exact edge_iff.mpr ((div_mul_div_cancel₀ (nonzero v)).symm.trans
        ((congrArg₂ (· * ·) a b).trans (pow_two d).symm))
  · intro pos
    obtain ⟨e, hit⟩ := Finset.card_pos.mp pos
    rcases cases hit with h | ⟨h, _⟩ | ⟨h, _⟩ | h | h
    · exact (fourth h).elim
    · exact (nc (mul_right_cancel₀ nz ((pow_succ d 3).symm.trans (h.trans (one_mul _).symm)))).elim
    · exact (ns (mul_right_cancel₀ (pow_ne_zero 2 nz)
        ((pow_add d 2 2).symm.trans (h.trans (one_mul _).symm)))).elim
    · exact (pow_succ d 4).trans h
    · exact (sixth ((pow_add _ 4 2).trans h)).elim

end ConductorDescent.Interval.Triangles
