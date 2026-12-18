module

public import ConductorDescent.Statements.NineteenProfiles
public import ConductorDescent.Interval.NineteenSymmetry

/-!
# Inversion and telescoping for the four nonidentity phases
-/

public section

namespace ConductorDescent.Statements

open Order19

namespace Order19

open Finset Interval.Nineteen

variable {w v : Word} {D : Profiles} {t : Time}

/-- The bin congruences needed for the distance and propagation arguments. -/
theorem Fits.bins (h : Fits w v D) : TallyConditions w v := by
  refine ⟨by simp [Time, CyclicTime], fun t ht => (h t ht).2.2.1, ?_⟩
  intro t ht i hi
  change N w v t i % 7 = 1
  rw [(h t ht).2.2.2 i hi]
  omega

private theorem four_shapes (U : Multiset Digit) (hc : U.card = 4) (nz : 0 ∉ U)
    (hs : U.sum = 0) : Symmetric U ∨ Asymmetric U := by
  have check : ∀ a b c d : Digit, 0 ∉ ({a,b,c,d} : Multiset Digit) →
      ({a,b,c,d} : Multiset Digit).sum = 0 →
      Symmetric {a,b,c,d} ∨ Asymmetric {a,b,c,d} := by
    unfold Symmetric Asymmetric
    decide +kernel
  obtain ⟨a,b,c,d,rfl⟩ := Multiset.card_eq_four.mp hc
  exact check a b c d nz hs

/-- Sum with multiplicities over all five digits, including unused bins. -/
theorem sum_weights {M : Type} [AddCommMonoid M] (U : Multiset Digit) (f : Digit → M) :
    (U.map f).sum = ∑ d, U.count d • f d := by
  rw [sum_multiset_map_count]
  apply sum_subset (subset_univ _)
  intro d _ hd
  rw [Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.mpr hd),zero_smul]

/-- Summing a weighted profile gives one copy of each digit, five further
zeros and seven copies of the profile. -/
theorem Fits.weighted {M : Type} [AddCommMonoid M] (h : Fits w v D) (ht : t ≠ 1)
    (f : Digit → M) :
    ∑ d, N w v t d • f d = (∑ d, f d) + 5 • f 0 + 7 • ((D t).map f).sum := by
  have formula (d : Digit) :
      N w v t d = 1 + (if d = 0 then 5 else 0) + 7 * (D t).count d := by
    by_cases hd : d = 0
    · subst d
      rw [(h t ht).2.2.1, Multiset.count_eq_zero_of_notMem (h t ht).2.1]
      decide
    rw [ite_eq_right hd,(h t ht).2.2.2 d hd,add_zero]
  rw [sum_weights]
  simp only [formula,add_smul,mul_smul,one_smul,ite_smul,zero_smul,
    sum_add_distrib,sum_ite_eq',mem_univ,ite_true,smul_sum]

theorem Fits.total (h : Fits w v D) (ht : t ≠ 1) : (D t).sum = 0 := by
  have e := h.weighted ht id
  have tel (u : Word) : ∑ x, differenceWord u t x = 0 := by
    simp only [differenceWord,sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.mulRight t) u).symm
  change ∑ d, tally w v t d • d = _ at e
  rw [tally_sum w v t (fun d => d),tel,tel,Multiset.map_id,
    show (∑ d : Digit, id d) = 0 by decide, id_eq, smul_zero, zero_add, zero_add] at e
  exact (show ∀ d : Digit, 0 = 7 • d → d = 0 by decide) _ e

theorem Fits.reversed (h : Fits w v D) (ht : t ≠ 1) :
    D t⁻¹ = (D t).map Neg.neg := by
  refine Multiset.ext.mpr ?_
  intro j
  obtain ⟨d,rfl⟩ := neg_surjective j
  rw [Multiset.count_map_eq_count' _ _ neg_injective]
  have hi := inv_ne_one.mpr ht
  by_cases hd : d = 0
  · subst d
    rw [neg_zero, Multiset.count_eq_zero_of_notMem (h t ht).2.1,
      Multiset.count_eq_zero_of_notMem (h _ hi).2.1]
  have e : N w v t⁻¹ (-d) = N w v t d := reverse_tally w v t d
  rw [(h _ hi).2.2.2 _ (neg_ne_zero.mpr hd), (h _ ht).2.2.2 d hd] at e
  omega

end Order19

/-- Telescoping gives zero exponent sum. The two shapes and the inversion law
follow for every pair of words satisfying the profile counts. -/
theorem profile_shapes_at_nineteen :
  (∀ U : Multiset Digit, U.card = 4 → 0 ∉ U → U.sum = 0 →
    Symmetric U ∨ Asymmetric U) ∧
  ∀ w v D, Fits w v D → ∀ t, t ≠ 1 →
    (D t).sum = 0 ∧ (Symmetric (D t) ∨ Asymmetric (D t)) ∧
    D t⁻¹ = (D t).map Neg.neg := by
  refine ⟨four_shapes, fun w v D h t ht => ?_⟩
  have z := h.total ht
  exact ⟨z,four_shapes _ (h t ht).1 (h t ht).2.1 z,h.reversed ht⟩

theorem profile_shapes_at_nineteen_statement : ProfileShapesAtNineteen :=
  profile_shapes_at_nineteen

end ConductorDescent.Statements
