module

public import Mathlib.Algebra.Algebra.ZMod
public import PEMateCost

import Mathlib.FieldTheory.Finite.Basic

public section
noncomputable section

/-! # A common Frobenius power for all cheap pairs -/

section

namespace PolylogExtractors.Amplify

open Module
local notation "𝔽" => ZMod 2

variable {K E : Type} [Field K] [Fintype K]

/-- A collision of ordered pairs writes any scalar as a ratio of differences. -/
private theorem mate_ratio (s : Finset K) (h : Fintype.card K < s.card ^ 2) (v : K) :
    ∃ a b c d : s, (c : K) ≠ d ∧ v = ((a : K) - b) / ((c : K) - d) := by
  have hc : Fintype.card K < Fintype.card (↥s × ↥s) := by
    simpa only [Fintype.card_prod, Fintype.card_coe, sq] using h
  obtain ⟨⟨x, y⟩, ⟨u, w⟩, hn, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun p : ↥s × ↥s => p.1.val + v * p.2.val) hc
  change x.val + v * y.val = u.val + v * w.val at he
  have hy : y.val ≠ w.val := by
    intro hyw
    rw [hyw] at he
    exact hn (Prod.ext (Subtype.ext (add_right_cancel he)) (Subtype.ext hyw))
  refine ⟨u, x, y, w, hy, (eq_div_iff (sub_ne_zero.mpr hy)).mpr ?_⟩
  rw [mul_sub, sub_eq_sub_iff_add_eq_add, add_comm (v * y.val)]
  exact he

private theorem mate_combine {a b c m : ℕ} (hc : c ≤ a + b)
    (ha : a * 1000 < m) (hb : b * 1000 < m) : c * 1000 < 2 * m := by
  refine (Nat.mul_le_mul_right 1000 hc).trans_lt ?_
  rw [Nat.add_mul, Nat.two_mul]
  exact Nat.add_lt_add ha hb

variable [AddCommGroup E] [Module K E] [Module 𝔽 E] [FiniteDimensional 𝔽 E]
  (U : E ≃ₗ[𝔽] E) (s : Finset K)

/-- Four cheap pairs suffice to produce a mate for every scalar. -/
private theorem mate_extend (h : Fintype.card K < s.card ^ 2)
    (hs : ∀ z ∈ s, ∃ z', mateCost U z z' * 1000 < finrank 𝔽 E) (v : K) :
    ∃ v', mateCost U v v' * 1000 < 4 * finrank 𝔽 E := by
  obtain ⟨a, b, c, d, hcd, rfl⟩ := mate_ratio s h v
  obtain ⟨a', ha⟩ := hs a a.property
  obtain ⟨b', hb⟩ := hs b b.property
  obtain ⟨c', hc⟩ := hs c c.property
  obtain ⟨d', hd⟩ := hs d d.property
  have hn : c' ≠ d' := by
    intro heq
    rw [← heq] at hd
    apply hcd
    apply mateCost_left_unique U (c := c')
    omega
  refine ⟨(a' - b') / (c' - d'), ?_⟩
  have hdiv := mateCost_div U (a.val - b.val) (a' - b')
    (sub_ne_zero.mpr hcd) (sub_ne_zero.mpr hn)
  have hab := mateCost_sub U a.val a' b.val b'
  have hden := mateCost_sub U c.val c' d.val d'
  rw [show 4 = 2 * 2 by decide, Nat.mul_assoc]
  exact mate_combine hdiv (mate_combine hab ha hb) (mate_combine hden hc hd)

/-- Uniqueness makes the extended correspondence a field automorphism. -/
theorem mateCost_equiv (h : Fintype.card K < s.card ^ 2)
    (hs : ∀ z ∈ s, ∃ z', mateCost U z z' * 1000 < finrank 𝔽 E) :
    ∃ φ : K ≃+* K, ∀ z z', mateCost U z z' * 1000 < finrank 𝔽 E → z' = φ z := by
  choose g hg using mate_extend U s h hs
  have unique (z z' : K) (hz : mateCost U z z' * 1000 < 8 * finrank 𝔽 E) : z' = g z := by
    apply mateCost_right_unique U (c := z)
    have := hg z
    omega
  have pos : 0 < 8 * finrank 𝔽 E :=
    (Nat.zero_le _).trans_lt ((hg 0).trans_le (Nat.mul_le_mul_right _ (by decide : 4 ≤ 8)))
  let φ : K →+* K :=
    { toFun := g
      map_zero' := (unique 0 0 (by rw [mateCost_zero, Nat.zero_mul]; exact pos)).symm
      map_one' := (unique 1 1 (by rw [mateCost_one, Nat.zero_mul]; exact pos)).symm
      map_add' := by
        intro x y
        symm
        apply unique
        rw [show 8 = 2 * 4 by decide, Nat.mul_assoc]
        exact mate_combine (mateCost_add U x (g x) y (g y)) (hg x) (hg y)
      map_mul' := by
        intro x y
        symm
        apply unique
        rw [show 8 = 2 * 4 by decide, Nat.mul_assoc]
        exact mate_combine (mateCost_mul U x (g x) y (g y)) (hg x) (hg y) }
  refine ⟨RingEquiv.ofBijective φ ⟨φ.injective, Finite.surjective_of_injective φ.injective⟩, ?_⟩
  intro z z' hz
  exact unique z z' (hz.trans_le (Nat.le_mul_of_pos_left _ (by decide)))

variable [CharP K 2]

private theorem mate_power (φ : K ≃+* K) :
    ∃ a : Fin (Nat.log 2 (Fintype.card K)), ∀ x : K, φ x = x ^ (2 ^ a.val : ℕ) := by
  let := ZMod.algebra K 2
  let ψ : K →ₐ[𝔽] K :=
    { φ.toRingHom with
      commutes' := fun r => RingHom.ext_iff.mp (Subsingleton.elim
        (φ.toRingHom.comp (algebraMap 𝔽 K)) (algebraMap 𝔽 K)) r }
  obtain ⟨a, ha⟩ := (FiniteField.bijective_frobeniusAlgHom_pow 𝔽 K).surjective ψ
  have deg : Nat.log 2 (Fintype.card K) = finrank 𝔽 K := by
    rw [Module.card_eq_pow_finrank (K := 𝔽), ZMod.card, Nat.log_pow (by decide : 1 < 2)]
  refine ⟨⟨a.val, a.isLt.trans_eq deg.symm⟩, fun x => ?_⟩
  change ψ x = x ^ (2 ^ a.val : ℕ)
  rw [← ha, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, ZMod.card]

/-- More than the square root of the field size in distinct first scalars forces
one Frobenius power on every cheap pair, including those outside the given set.
The second power gives the inverse correspondence. -/
theorem mateCost_frobenius (h : Fintype.card K < s.card ^ 2)
    (hs : ∀ z ∈ s, ∃ z', mateCost U z z' * 1000 < finrank 𝔽 E) :
    ∃ a b : Fin (Nat.log 2 (Fintype.card K)), ∀ z z' : K,
      mateCost U z z' * 1000 < finrank 𝔽 E →
      z' = z ^ (2 ^ a.val : ℕ) ∧ z = z' ^ (2 ^ b.val : ℕ) := by
  obtain ⟨φ, hφ⟩ := mateCost_equiv U s h hs
  obtain ⟨a, ha⟩ := mate_power φ
  obtain ⟨b, hb⟩ := mate_power φ.symm
  refine ⟨a, b, fun z z' hz => ?_⟩
  rw [hφ z z' hz]
  exact ⟨ha z, (φ.symm_apply_apply z).symm.trans (hb (φ z))⟩

end PolylogExtractors.Amplify

end
