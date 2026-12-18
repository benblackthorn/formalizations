module

public import ConductorDescent.SmallNorm.TenNumbers
public import ConductorDescent.SmallNorm.ExteriorParity

/-!
# Reading the parity columns

A selected occurrence in the base contributes the coefficient
against the marks. Each exterior occurrence contributes zero.
An independent test on the translate of an exterior site excludes
the case in which it is the only one on its side.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

open Boundary Finset

universe u

variable {G : Type u} [Fintype G] {A B : G → ℂ} {k d : ℕ} {ξ z : ℂ}
  {D : Fin d → ℕ} {w : ℕ → ℕ} {x : ℕ} {f : Bool}
  {s : G → Bool} {r : Fin 126} {W : Word} {t : Fin 10 ≃ G}

/-- Align the first side with either of the two cosets. -/
@[expose]
def Aligned (s : G → Bool) (r : Fin 126) (t : Fin 10 ≃ G) : Prop :=
  ∃ b : Bool, ∀ v i, s (t (slot r v i)) = if v then b else !b

theorem align (half : Halves 5 s) (t : Fin 10 ≃ G) : ∃ r, Aligned s r t := by
  let b := s (t 0)
  let v := fun i => s (t i) == b
  have side : Halves 5 (s ∘ t) := ⟨(Equiv.sum_comp t _).trans half.1,
    (Equiv.sum_comp t _).trans half.2⟩
  have valid : Halves 5 v := by
    cases hb : b
    · have eq (i) : (if v i then 1 else 0 : ℕ) = if (s ∘ t) i then 0 else 1 := by
        unfold v
        rw [hb]
        simp only [Function.comp_apply]
        exact (by decide : ∀ x : Bool, (if x == false then 1 else 0 : ℕ) = if x then 0 else 1) _
      have other (i) : (if v i then 0 else 1 : ℕ) = if (s ∘ t) i then 1 else 0 := by
        unfold v
        rw [hb]
        simp only [Function.comp_apply]
        exact (by decide : ∀ x : Bool, (if x == false then 0 else 1 : ℕ) = if x then 1 else 0) _
      exact ⟨by simpa only [eq] using side.2, by simpa only [other] using side.1⟩
    simpa [Halves, Function.comp_apply, v, hb] using side
  obtain ⟨r, all⟩ := includes_zero valid (by simp [v, b])
  refine ⟨r, b, fun c i => ?_⟩
  have eq := all c i
  dsimp only [v] at eq
  exact (by decide : ∀ a b c : Bool, (a == b) = c → a = if c then b else !b) _ _ _ eq

private theorem coefficient_cast (a b : ℕ) :
    (((a + 2 - b % 2) % 2 : ℕ) : ZMod 2) = a + (b : ZMod 2) := by
  rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_mod,
    show ((2 : ℕ) : ZMod 2) = 0 from ZMod.natCast_self _, add_zero, sub_eq_add_neg]
  exact congrArg ((a : ZMod 2) + ·) ((by decide : ∀ r : ZMod 2, -r = r) _)

private theorem contribution_read (mark : Completion k B ξ D) (test : BaseTest 2 w)
    (read : Reads ξ x z) :
    contribution (residue (n := 2) ξ w) (marks ξ D) z = coefficient 2 D w x := by
  rw [contribution, marks, rowBag, Multiset.map_map]
  by_cases base : x < 105
  · rw [Reads, ite_eq_left base] at read
    subst z
    have front (i) : ξ ^ x * star (ξ ^ D i) = ξ ^ ((x + 105 - D i) % 105) := by
      rw [star_eq_inv (by decide : 105 ≠ 0) (letter_pow mark.root.pow_eq_one),
        ← div_eq_mul_inv, residue_power mark.root _ (mark.small _)]
    have back (i) : ξ ^ D i * star (ξ ^ x) = ξ ^ ((D i + 105 - x) % 105) := by
      rw [star_eq_inv (by decide : 105 ≠ 0) (letter_pow mark.root.pow_eq_one),
        ← div_eq_mul_inv, residue_power mark.root _ base]
    rw [coefficient, ite_eq_left base, coefficient_cast, Nat.cast_sum, Nat.cast_sum,
      ← sum_add_distrib]
    apply sum_congr (s₁ := univ) rfl
    intro i _
    simp only [Function.comp_apply, front, back, residue_at mark.root w (Nat.mod_lt _ (by decide))]
  rw [Reads, ite_eq_right base] at read
  rw [coefficient, ite_eq_right base, Nat.cast_zero]
  apply sum_eq_zero (s := univ)
  intro i _
  have h : (ξ ^ D i) ^ 105 = 1 := letter_pow mark.root.pow_eq_one
  have left : (z * star (ξ ^ D i)) ^ 105 ≠ 1 := by
    rw [mul_pow, ← star_pow, h, star_one, mul_one]
    exact read
  have right : (ξ ^ D i * star z) ^ 105 ≠ 1 := by
    rw [mul_pow, ← star_pow, h, one_mul]
    exact fun e => read (star_injective (e.trans (star_one _).symm))
  simp only [Function.comp_apply, (residue_test mark.root test).1 _ left,
    (residue_test mark.root test).1 _ right, add_zero]

private theorem bit_xor (a b j : ℕ) :
    (bit (a ^^^ b) j : ZMod 2) = (bit a j : ZMod 2) + bit b j := by
  unfold bit
  rw [Nat.testBit_xor]
  cases a.testBit j <;> cases b.testBit j <;> decide

private theorem bits_zero (m : ℕ)
    (zero : ∀ j : Fin 12, (bit m j.val : ZMod 2) = 0) : m % 4096 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show 4096 = 2 ^ 12 by decide, Nat.testBit_mod_two_pow]
  by_cases low : i < 12
  · have z := zero ⟨i, low⟩
    dsimp only [bit] at z
    cases e : m.testBit i <;> simp [e, low] at z ⊢
  simp [low]

private theorem trim : ∀ f (i : Fin 210), column f (min i.val 105) = column f i.val := by
  decide +kernel

variable [Group G]

theorem Data.columns_zero (h : Data k A B s) (mark : Completion k B ξ D)
    (check : Checks D f) (matchup : Aligned s r t)
    (bound : ∀ i, W i < 210) (read : ∀ i, Reads ξ (plain W i) (B (t i))) :
    checkSum f W r = 0 := by
  obtain ⟨b, e⟩ := matchup
  apply bits_zero
  intro j
  have one : (1 : ℂ) ∈ roots k := one_pow k
  have eq : translate (residue (n := 2) ξ (bitWeight j)) 1 =
      residue (n := 2) ξ (bitWeight j) := by funext z; simp [translate]
  have van := h.parity (residue_test mark.root (valid j)) one mark.legal mark.sum mark.base b
  rw [eq, ← Equiv.sum_comp t, ← Equiv.sum_comp (scheduling r), Fintype.sum_prod_type,
    Fintype.sum_bool] at van
  have site (i) :
      contribution (residue (n := 2) ξ (bitWeight j)) (marks ξ D) (B (t i)) =
        bit (column f (W i)) j.val := by
    rw [contribution_read mark (valid j) (read i),
      check.2 ⟨_, by unfold plain; omega⟩ j]
    exact congrArg (fun z => (bit z j.val : ZMod 2)) (trim f ⟨_, bound i⟩)
  have right : (!b) ≠ b := by cases b <;> decide
  simp only [scheduling_apply, e, Bool.false_eq_true, ite_false, ite_true, right, site,
    sum_const_zero, add_zero, Fin.sum_univ_five] at van
  simp only [bit_xor]
  exact van

omit [Group G] in
private theorem exterior_iff (mark : Completion k B ξ D) (read : Reads ξ (min x 105) z) :
    z ^ 105 ≠ 1 ↔ 105 ≤ x := by
  by_cases lo : x < 105
  · rw [min_eq_left lo.le, Reads, ite_eq_left lo] at read
    subst z
    simp [pow_right_comm ξ x 105, mark.root.pow_eq_one, not_le.mpr lo]
  rw [min_eq_right (not_lt.mp lo), Reads, ite_eq_right (by decide)] at read
  exact iff_of_true read (not_lt.mp lo)

theorem Data.admitted (h : Data k A B s) (mark : Completion k B ξ D)
    (check : Checks D f) (matchup : Aligned s r t)
    (bound : ∀ i, W i < 210) (read : ∀ i, Reads ξ (plain W i) (B (t i))) :
    Admitted f W r := by
  refine ⟨h.columns_zero mark check matchup bound read, ?_⟩
  obtain ⟨b, e⟩ := matchup
  have out (i) : B (t i) ^ 105 ≠ 1 ↔ 105 ≤ W i := exterior_iff mark (read i)
  have neither (v : Bool) : outside W r v ≠ 1 := by
    rw [outside, ← card_filter, ne_eq, card_eq_one]
    rintro ⟨i, eq⟩
    have mem : 105 ≤ W (slot r v i) :=
      (mem_filter.mp (show i ∈ univ.filter (fun j => 105 ≤ side W r v j) by rw [eq]; simp)).2
    apply h.no_singleton mark (valid 0) check.1 _ _ (e v i) ((out _).mpr mem)
    intro y hy ne
    obtain ⟨j, rfl⟩ := t.surjective y
    obtain ⟨⟨c, l⟩, rfl⟩ := (scheduling r).surjective j
    rw [scheduling_apply, e] at hy
    have same : c = v := (by decide : ∀ c v b : Bool,
      (if c then b else !b) = (if v then b else !b) → c = v) _ _ _ hy
    subst c
    rw [scheduling_apply] at ne ⊢
    by_contra outside
    have hit : l ∈ univ.filter (fun j => 105 ≤ side W r v j) :=
      mem_filter.mpr ⟨mem_univ _, (out _).mp outside⟩
    rw [eq, mem_singleton] at hit
    exact ne (by rw [hit])
  exact ⟨neither _, neither _⟩

end ConductorDescent.SmallNorm.Time.Ten
