module

public import ConductorDescent.SmallNorm.Separation

/-!
# Solving for positions

Translate one site to the identity and specify a second site as
unit. The remaining free positions determine all the others by
linear forms. Each such form comes with a residue vector
certifying it directly from the time moment. A constant may be
added to every coefficient since the product of the positions
in a finite abelian group of odd order is one.
-/

public section

namespace ConductorDescent.SmallNorm.Time

open Finset

universe u

variable {G : Type u} [CommGroup G] {n m d r : ℕ}
  {D : Fin d → ℕ} {W : Fin n → ℕ} {t : Fin n ≃ G} {F : Fin r → Fin n}
  {a b i : Fin n} {p z : ℕ}

/-- Coefficient at each site, including a possible constant. -/
@[expose]
def column (D : Fin d → ℕ) (W : Fin n → ℕ) (z : ℕ) (j : Fin n) : ℕ :=
  coefficient n D (digit z) (W j) + digit z 105

/-- A form for the time of site i in terms of the free sites and b.
The choice of origin is a. -/
@[expose]
def Line (D : Fin d → ℕ) (W : Fin n → ℕ) (a b : Fin n) (F : Fin r → Fin n)
    (i : Fin n) (p z : ℕ) : Prop :=
  BaseTest n (digit z) ∧ (∑ j, column D W z j) % n = 0 ∧
  ∀ j, j ≠ a →
    (column D W z j + (if j = b then digit p r else 0) +
      ∑ l, if j = F l then digit p l.val else 0) % n = if j = i then 1 else 0

/-- Evaluate the linear form at the specified free positions. -/
@[expose]
def form (m : ℕ) (p y : ℕ) (x : Fin r → ℕ) : ℕ :=
  (digit p r * y + ∑ l, digit p l.val * x l) % m

private theorem odd_product (odd : Odd n) (t : Fin n ≃ G) : ∏ i, t i = 1 := by
  let := Fintype.ofEquiv (Fin n) t
  have size : Fintype.card G = n := (Fintype.card_congr t).symm.trans (Fintype.card_fin n)
  let u := ∏ i, t i
  have inv : u⁻¹ = u := by
    have eq : u = ∏ x : G, x := Equiv.prod_comp t id
    rw [eq, ← prod_inv_distrib]
    exact Equiv.prod_comp (Equiv.inv G) id
  have sq : u ^ 2 = 1 := (pow_two u).trans ((congrArg (u * ·) inv.symm).trans
    (mul_inv_cancel _))
  have exp : u ^ n = 1 := by rw [← size, pow_card_eq_one]
  obtain ⟨d, hd⟩ := odd
  rwa [hd, pow_succ, pow_mul, sq, one_pow, one_mul] at exp

private theorem column_product (odd : Odd n) (sys : Equations D W t)
    (line : Line D W a b F i p z) :
    ∏ j, (t j / t a) ^ column D W z j = 1 := by
  let := Fintype.ofEquiv (Fin n) t
  have size : Fintype.card G = n := (Fintype.card_congr t).symm.trans (Fintype.card_fin n)
  have exp : t a ^ n = 1 := (congrArg (t a ^ ·) size.symm).trans pow_card_eq_one
  simp only [div_pow, prod_div_distrib, prod_pow_eq_pow_sum]
  rw [pow_eq_pow_mod _ exp, line.2.1, pow_zero, div_one]
  simp only [column, pow_add, prod_mul_distrib, prod_pow, odd_product odd, one_pow, mul_one,
    sys _ line.1]

private theorem from_columns (odd : Odd n) (sys : Equations D W t)
    (line : Line D W a b F i p z) :
    t i / t a = (t b / t a) ^ digit p r * ∏ l, (t (F l) / t a) ^ digit p l.val := by
  let := Fintype.ofEquiv (Fin n) t
  have size : Fintype.card G = n := (Fintype.card_congr t).symm.trans (Fintype.card_fin n)
  let u := fun j => t j / t a
  have point (j : Fin n) :
      u j ^ column D W z j * (if j = b then u j ^ digit p r else 1) *
        (∏ l, if j = F l then u j ^ digit p l.val else 1) =
        if j = i then u j else 1 := by
    by_cases origin : j = a
    · simp [u, origin]
    have one (h : Prop) [Decidable h] (x : ℕ) :
        (if h then u j ^ x else 1) = u j ^ (if h then x else 0) := by split <;> simp
    have exp : u j ^ n = 1 := by rw [← size, pow_card_eq_one]
    simp only [one, prod_pow_eq_pow_sum, ← pow_add]
    rw [pow_eq_pow_mod _ exp, line.2.2 _ origin]
    split <;> simp
  have eq := prod_congr (s₁ := univ) rfl fun j _ => point j
  simp only [prod_mul_distrib, Fintype.prod_ite_eq'] at eq
  rw [prod_comm] at eq
  simp only [Fintype.prod_ite_eq'] at eq
  have van : ∏ j, u j ^ column D W z j = 1 := column_product odd sys line
  rw [van, one_mul] at eq
  exact eq.symm

/-- The normalized residues of the times in a cyclic quotient
or in the group itself. -/
@[expose]
def Positions (t : Fin n ≃ G) (a : Fin n) (x : Fin n → Fin m) : Prop :=
  ∃ (H : Type u) (_ : CommGroup H) (q : G →* H) (g : H), orderOf g = m ∧
    ∀ i, q (t i / t a) = g ^ (x i).val

theorem Positions.eval {x : Fin n → Fin m} (pos : Positions t a x)
    (odd : Odd n) (sys : Equations D W t) (line : Line D W a b F i p z) :
    (x i).val = form m p (x b).val (fun j => (x (F j)).val) := by
  obtain ⟨H, _, q, g, order, times⟩ := pos
  have eq := congrArg q (from_columns odd sys line)
  simp only [map_mul, map_pow, map_prod, times, ← pow_mul, prod_pow_eq_pow_sum, ← pow_add] at eq
  have mod := pow_eq_pow_iff_modEq.mp eq
  rw [order] at mod
  unfold Nat.ModEq at mod
  rw [Nat.mod_eq_of_lt (x i).isLt] at mod
  simpa only [form, mul_comm] using mod

end ConductorDescent.SmallNorm.Time
