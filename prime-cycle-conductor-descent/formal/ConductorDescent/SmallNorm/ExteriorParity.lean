module

public import ConductorDescent.SmallNorm.TenParity
import ConductorDescent.Interval.PowerImages

/-!
# An exterior singleton cannot occur on either side

Test parity on the translate of the unique exterior site. Only
its forward products against the marks contribute. Its reverse
products are outside this translate because the alphabet is odd.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

open Boundary Finset

universe u

variable {G : Type u} [Group G] [Fintype G] {A B : G → ℂ} {k d : ℕ}
  {s : G → Bool} {w : ℕ → ℕ} {D : Fin d → ℕ} {a ξ : ℂ}

/-- The marked vanishing relation used by both parity tests. -/
structure Completion (k : ℕ) (B : G → ℂ) (ξ : ℂ) (D : Fin d → ℕ) : Prop where
  root : IsPrimitiveRoot ξ 105
  legal : AllLetters k (marks ξ D)
  sum : rowSum B + (marks ξ D).sum = 0
  small : ∀ i, D i < 105

omit [Group G] in
theorem Completion.base (h : Completion k B ξ D) : AllLetters 105 (marks ξ D) :=
  letters_rowBag _ fun _ => letter_pow h.root.pow_eq_one

omit [Group G] in
private theorem forward (h : Completion k B ξ D) (ho : Odd k) (ha : a ∈ roots k)
    (out : a ^ 105 ≠ 1) (w : ℕ → ℕ) :
    contribution (translate (residue (n := 2) ξ w) a) (marks ξ D) a =
      ∑ i, (w ((105 - D i) % 105) : ZMod 2) := by
  have nz := letter_ne_zero ho.pos.ne' ha
  have diff : (a ^ 105) ^ 2 ≠ 1 :=
    fun eq => out (Interval.coprime_roots (Nat.coprime_two_left.mpr ho) eq (letter_pow ha))
  rw [contribution, marks, rowBag, Multiset.map_map]
  apply sum_congr (s₁ := univ) rfl
  intro i _
  have front : a * star (ξ ^ D i) * star a = ξ ^ ((105 - D i) % 105) := by
    rw [mul_right_comm, star_eq_inv ho.pos.ne' ha, mul_inv_cancel₀ nz, one_mul,
      star_eq_inv (by decide : 105 ≠ 0) (letter_pow h.root.pow_eq_one)]
    have eq := residue_power h.root 0 (h.small i)
    simpa using eq.symm
  have back : (ξ ^ D i * star a * star a) ^ 105 ≠ 1 := by
    rw [star_eq_inv ho.pos.ne' ha, mul_pow, mul_pow, inv_pow, pow_right_comm ξ,
      h.root.pow_eq_one, one_pow, one_mul, ← pow_two, inv_pow]
    simpa using diff
  simp only [Function.comp_apply, translate, front, residue_at h.root w (Nat.mod_lt _ (by decide)),
    residue_out _ _ back, add_zero]

omit [Group G] in
private theorem absent (h : Completion k B ξ D) (ho : Odd k) (ha : a ∈ roots k)
    (out : a ^ 105 ≠ 1) (w : ℕ → ℕ) {z : ℂ} (base : z ^ 105 = 1) :
    contribution (translate (residue (n := 2) ξ w) a) (marks ξ D) z = 0 := by
  have no {x y : ℂ} (hx : x ^ 105 = 1) (hy : y ^ 105 = 1) :
      (x * star y * star a) ^ 105 ≠ 1 := by
    rw [star_eq_inv ho.pos.ne' ha, mul_pow, mul_pow, ← star_pow, hy, hx, star_one, mul_one,
      one_mul, inv_pow]
    simpa using out
  rw [contribution, marks, rowBag, Multiset.map_map]
  apply sum_eq_zero (s := univ)
  intro i _
  have low : (ξ ^ D i) ^ 105 = 1 := letter_pow h.root.pow_eq_one
  simp only [Function.comp_apply, translate, residue_out _ _ (no base low),
    residue_out _ _ (no low base), add_zero]

theorem Data.no_singleton (h : Data k A B s) (mark : Completion k B ξ D)
    (test : BaseTest 2 w) (detect : (∑ i, w ((105 - D i) % 105)) % 2 = 1)
    (b : Bool) (x : G) (sel : s x = b) (out : B x ^ 105 ≠ 1)
    (unique : ∀ y, s y = b → y ≠ x → B y ^ 105 = 1) : False := by
  have ha : B x ∈ roots k := h.pair.2.1 x
  have van := h.parity (residue_test mark.root test) ha mark.legal mark.sum mark.base b
  rw [sum_eq_single_of_mem x (mem_univ _)] at van
  · rw [ite_eq_left sel, forward mark h.odd ha out, ← Nat.cast_sum, ← ZMod.natCast_mod,
      detect, Nat.cast_one] at van
    exact one_ne_zero van
  intro y _ ne
  split
  · exact absent mark h.odd ha out w (unique y ‹_› ne)
  rfl

end ConductorDescent.SmallNorm.Time.Ten
