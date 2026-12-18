module

public import ConductorDescent.SmallNorm.LinearForms

/-!
# Choosing the unit of time

At order nine, first rule out the chosen difference having
order three. In that case the three cosets give balanced colors
in which the two chosen positions have the same color. Otherwise
the difference generates, and we can number the sites by the
powers of that element.
-/

public section

namespace ConductorDescent.SmallNorm.Time

open Finset

universe u

variable {G : Type u} [CommGroup G] {n : ℕ} {a b : Fin n}

/-- Encoding each time by the corresponding power of a generator. -/
@[expose]
def Numbered (t : Fin n ≃ G) (a b : Fin n) (x : Fin n ≃ Fin n) : Prop :=
  orderOf (t b / t a) = n ∧ ∀ i, t i / t a = (t b / t a) ^ (x i).val

private noncomputable def powers [Finite G] (g : G) (size : Nat.card G = n)
    (order : orderOf g = n) : Fin n ≃ G := by
  let := Fintype.ofFinite G
  apply Equiv.ofBijective (fun i => g ^ i.val)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨fun i j eq => Fin.ext ?_, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, size]⟩
  have h := pow_eq_pow_iff_modEq.mp eq
  rw [order] at h
  exact h.eq_of_lt_of_lt i.isLt j.isLt

theorem numbered (t : Fin n ≃ G) (a b : Fin n) (order : orderOf (t b / t a) = n) :
    ∃ x, Numbered t a b x := by
  have size : Nat.card G = n := (Nat.card_congr t.symm).trans (Nat.card_fin _)
  let := Fintype.ofEquiv (Fin n) t
  let e := powers _ size order
  let u := t.trans (Equiv.divRight (t a))
  refine ⟨u.trans e.symm, order, fun i => ?_⟩
  exact (e.apply_symm_apply (u i)).symm

theorem numbered_prime (t : Fin n ≃ G) (np : n.Prime) (ne : a ≠ b) :
    ∃ x, Numbered t a b x := by
  have size : Nat.card G = n := (Nat.card_congr t.symm).trans (Nat.card_fin _)
  apply numbered
  exact ((Nat.dvd_prime np).mp (size ▸ orderOf_dvd_natCard (t b / t a))).resolve_left
    (fun h => ne (t.injective (div_eq_one.mp (orderOf_eq_one_iff.mp h)).symm))

theorem Numbered.positions {t : Fin n ≃ G} {x : Fin n ≃ Fin n} (h : Numbered t a b x) :
    Positions t a x := ⟨G, inferInstance, MonoidHom.id _, _, h.1, h.2⟩

theorem Numbered.unit {t : Fin n ≃ G} {x : Fin n ≃ Fin n} (h : Numbered t a b x)
    (pos : 1 < n) : (x b).val = 1 := by
  have eq := pow_eq_pow_iff_modEq.mp ((h.2 b).symm.trans (pow_one _).symm)
  rw [h.1] at eq
  exact eq.eq_of_lt_of_lt (x b).isLt pos

theorem Numbered.origin {t : Fin n ≃ G} {x : Fin n ≃ Fin n} (h : Numbered t a b x) :
    (x a).val = 0 := by
  have eq := pow_eq_pow_iff_modEq.mp
    ((h.2 a).symm.trans ((show t a / t a = 1 by simp).trans (pow_zero _).symm))
  rw [h.1] at eq
  exact eq.eq_of_lt_of_lt (x a).isLt (Nat.zero_lt_of_lt a.isLt)

private theorem colors (t : Fin 9 ≃ G) (a b : Fin 9) (order : orderOf (t b / t a) = 3) :
    ∃ x : Fin 9 → Fin 3, Positions t a x ∧ (x b).val = 0 ∧ ∑ i, 16 ^ (x i).val = (819 : ℕ) := by
  classical
  let := Fintype.ofEquiv (Fin 9) t
  let H := Subgroup.zpowers (t b / t a)
  have hs : Nat.card H = 3 := (Nat.card_zpowers _).trans order
  let := Fintype.ofFinite (G ⧸ H)
  have size : Nat.card (G ⧸ H) = 3 := by
    have eq := H.card_eq_card_quotient_mul_card_subgroup
    rw [hs, Nat.card_congr t.symm, Nat.card_fin] at eq
    omega
  have : Nontrivial (G ⧸ H) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [← Nat.card_eq_fintype_card, size]; decide)
  obtain ⟨g, ng⟩ := exists_ne (1 : G ⧸ H)
  have og : orderOf g = 3 :=
    ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp
      ((orderOf_dvd_natCard g).trans size.dvd)).resolve_left (orderOf_eq_one_iff.not.mpr ng)
  let e := powers g size og
  let u := t.trans (Equiv.divRight (t a))
  let q := QuotientGroup.mk' H
  let x := fun i => e.symm (q (u i))
  have times (i) : q (t i / t a) = g ^ (x i).val := (e.apply_symm_apply (q (u i))).symm
  refine ⟨x, ⟨_, inferInstance, q, g, og, times⟩, ?_, ?_⟩
  · have eq : e (x b) = e 0 := by
      change g ^ (x b).val = g ^ 0
      rw [← times, pow_zero]
      exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
    exact congrArg Fin.val (e.injective eq)
  let v := u.trans (Subgroup.groupEquivQuotientProdSubgroup (s := H))
  let f := fun p : (G ⧸ H) × H => 16 ^ (e.symm p.1).val
  change ∑ i, f (v i) = (819 : ℕ)
  rw [Equiv.sum_comp v, Fintype.sum_prod_type, ← Equiv.sum_comp e]
  simp only [f, e.symm_apply_apply, sum_const, card_univ, ← Nat.card_eq_fintype_card, hs,
    smul_eq_mul]
  decide

theorem nine_cases (t : Fin 9 ≃ G) {a b : Fin 9} (ne : a ≠ b) :
    (∃ x : Fin 9 → Fin 3, Positions t a x ∧ (x b).val = 0 ∧
      ∑ i, 16 ^ (x i).val = (819 : ℕ)) ∨ ∃ x, Numbered t a b x := by
  have size : Nat.card G = 9 := (Nat.card_congr t.symm).trans (Nat.card_fin _)
  obtain ⟨i, low, hi⟩ := (Nat.dvd_prime_pow (m := 2) (by decide : Nat.Prime 3)).mp
    ((orderOf_dvd_natCard (t b / t a)).trans size.dvd)
  interval_cases i
  · exact (ne (t.injective (div_eq_one.mp (orderOf_eq_one_iff.mp hi)).symm)).elim
  · exact .inl (colors t a b hi)
  exact .inr (numbered t a b hi)

end ConductorDescent.SmallNorm.Time
