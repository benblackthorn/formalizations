module

public import PSRandom
import Mathlib.Algebra.Field.ZMod

/-! Counts for linear and polar coefficient tests on independent prefix shifts. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {n d h : ℕ}

/-- A basis of columns of the shift matrix lies outside the suffix. -/
private theorem shift_pivots (S : Finset (Fin n)) (z : Fin h → V n)
    (hz : ∀ j, ∀ i ∈ S, z j i = 0) (hind : LinearIndependent F z) :
    ∃ P ⊆ Sᶜ, P.card = h ∧
      ∀ y : V h, ∃ c : V n, ∀ j, ∑ i ∈ P, c i * z j i = y j := by
  let Z : Matrix (Fin h) (Fin n) F := Matrix.of z
  have hrow : LinearIndependent F Z.row := hind
  have htop : Submodule.span F (Set.range Z.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.finrank_span_range_col, hrow.rank_matrix, Module.finrank_pi]
  obtain ⟨B, -, -, hgen, hli⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty F Z.col) (Set.empty_subset Set.univ)
  rw [Set.image_univ] at hgen
  have hspan : Submodule.span F (Z.col '' B) = ⊤ := by
    apply top_unique
    rw [← htop]
    exact Submodule.span_le.mpr hgen
  refine ⟨B.toFinset, ?_, ?_, ?_⟩
  · intro i hi
    apply Finset.mem_compl.mpr
    intro his
    apply hli.ne_zero (Set.mem_toFinset.mp hi)
    exact funext fun j => hz j i his
  · rw [Set.image_eq_range] at hspan
    rw [Set.toFinset_card, ← finrank_span_eq_card hli, hspan, finrank_top,
      Module.finrank_pi, Fintype.card_fin]
  · intro y
    have hy : y ∈ Submodule.span F (Z.col '' (↑B.toFinset : Set (Fin n))) := by
      rw [Set.coe_toFinset, hspan]
      trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' F).mp hy
    refine ⟨c, fun j => ?_⟩
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using! congrFun hc j

variable {ι : Type}

private theorem insert_fresh_injective (A : ι → Finset (Fin n)) (P : Finset (Fin n))
    (hinj : Function.Injective A) (hfresh : ∀ a, ∀ p ∈ P, p ∉ A a) :
    Function.Injective (fun x : ι × ↥P => insert x.2.val (A x.1)) := by
  rintro ⟨a, p⟩ ⟨b, q⟩ heq
  change insert p.val (A a) = insert q.val (A b) at heq
  have hp : p.val ∈ insert q.val (A b) := heq ▸ Finset.mem_insert_self _ _
  have hpq : p = q :=
    Subtype.ext ((Finset.mem_insert.mp hp).resolve_right (hfresh b _ p.property))
  subst q
  have hab := hinj ((Finset.insert_right_inj
    (hfresh a _ p.property) (hfresh b _ p.property)).mp heq)
  rw [hab]

private def shiftMap (d : ℕ) (z : Fin h → V n) (A C : ι → Finset (Fin n)) :
    Coeff n (d + 1) →ₗ[F] (ι → V h) where
  toFun f a j := ∑ k ∈ C a, suffixTopCoeff f (insert k (A a)) * z j k
  map_add' f g := by
    funext a j
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold suffixTopCoeff
    split <;> simp [add_mul]
  map_smul' r f := by
    funext a j
    simp only [RingHom.id_apply, Pi.smul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold suffixTopCoeff
    split <;> simp [mul_assoc]

/-- Each set of size `d` has its own coefficients obtained by adjoining one pivot.
They suffice to prescribe all the sums over the shifts. -/
private theorem shiftMap_surjective (z : Fin h → V n) (P : Finset (Fin n))
    (hsolve : ∀ y : V h, ∃ c : V n, ∀ j, ∑ i ∈ P, c i * z j i = y j)
    (A C : ι → Finset (Fin n)) (hinj : Function.Injective A)
    (hsize : ∀ a, (A a).card = d) (hfresh : ∀ a, ∀ p ∈ P, p ∉ A a)
    (hsub : ∀ a, P ⊆ C a) :
    Function.Surjective (shiftMap d z A C) := by
  intro y
  choose c hc using fun a => hsolve (y a)
  let term : ι × ↥P → Finset (Fin n) := fun x => insert x.2.val (A x.1)
  have ht : Function.Injective term := insert_fresh_injective A P hinj hfresh
  let value : ι × ↥P → F := fun x => c x.1 x.2
  let f : Coeff n (d + 1) := fun t => Function.extend term value 0 t.val
  refine ⟨f, ?_⟩
  funext a j
  change ∑ k ∈ C a, suffixTopCoeff f (insert k (A a)) * z j k = y a j
  rw [← Finset.sum_subset (hsub a), ← hc a j]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hcard : (insert p (A a)).card = d + 1 := by
      rw [Finset.card_insert_of_notMem (hfresh a p hp), hsize]
    rw [suffixTopCoeff, dite_eq_left hcard]
    exact congrArg (· * z j p) (ht.extend_apply value 0 (a, ⟨p, hp⟩))
  · intro k _ hk
    have hmiss : ¬∃ x, term x = insert k (A a) := by
      rintro ⟨⟨b, p⟩, heq⟩
      have hp : p.val ∈ insert k (A a) := heq ▸ Finset.mem_insert_self _ _
      have hpk := (Finset.mem_insert.mp hp).resolve_right (hfresh a _ p.property)
      exact hk (hpk ▸ p.property)
    unfold suffixTopCoeff
    split
    · change Function.extend term value 0 (insert k (A a)) * z j k = 0
      rw [Function.extend_apply' _ _ _ hmiss, Pi.zero_apply, zero_mul]
    · exact zero_mul _

private theorem shift_fiber_count [Fintype ι] (L : Coeff n (d + 1) →ₗ[F] (ι → V h))
    (hsurj : Function.Surjective L) (y : ι → V h) :
    Nat.card {f // L f = y} * 2 ^ (h * Fintype.card ι) = Fintype.card (Coeff n (d + 1)) := by
  have hcard : Nat.card (ι → V h) = 2 ^ (h * Fintype.card ι) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fin, ZMod.card, pow_mul]
  have hfib : Nat.card {f // L f = y} = Nat.card L.toAddMonoidHom.ker :=
    Nat.card_congr (AddMonoidHom.fiberEquivKerOfSurjective (f := L.toAddMonoidHom) hsurj y)
  rw [hfib, ← hcard, ← Nat.card_eq_fintype_card]
  exact AddSubgroup.card_ker_mul_card_of_surjective (f := L.toAddMonoidHom) hsurj

variable (S : Finset (Fin n)) (z : Fin h → V n) (W : Finset (Finset (Fin n)))
  (U : Finset (Fin n))

private def coefficientTests (d : ℕ) :
    Coeff n (d + 1) →ₗ[F] (↥(S.powersetCard d) ⊕ ↥W × ↥U → V h) :=
  shiftMap d z
    (Sum.elim Subtype.val fun r => insert r.2.val r.1.val)
    (Sum.elim (fun _ => Sᶜ) fun r => Sᶜ.erase r.2.val)

private theorem coefficientTests_surjective (hd : 2 ≤ d) (P : Finset (Fin n))
    (hP : P ⊆ Sᶜ) (hsolve : ∀ y : V h, ∃ c : V n, ∀ j, ∑ i ∈ P, c i * z j i = y j)
    (hW : W ⊆ S.powersetCard (d - 1)) (hU : U ⊆ Sᶜ) (hdis : Disjoint U P) :
    Function.Surjective (coefficientTests S z W U d) := by
  have hw (J : ↥W) := Finset.mem_powersetCard.mp (hW J.property)
  have hu (i : ↥U) := Finset.mem_compl.mp (hU i.property)
  have hne (i : ↥U) (p : Fin n) (hp : p ∈ P) : p ≠ i.val := by
    intro heq
    exact Finset.disjoint_left.mp hdis i.property (heq ▸ hp)
  unfold coefficientTests
  refine shiftMap_surjective z P hsolve _ _ ?_ ?_ ?_ ?_
  · refine Function.Injective.sumElim Subtype.val_injective
      (insert_fresh_injective _ U Subtype.val_injective ?_) ?_
    · intro J i hi hij
      exact Finset.mem_compl.mp (hU hi) ((hw J).1 hij)
    · rintro J ⟨K, i⟩ heq
      have hi : i.val ∈ J.val := heq.symm ▸ Finset.mem_insert_self _ _
      exact hu i ((Finset.mem_powersetCard.mp J.property).1 hi)
  · rintro (J | ⟨J, i⟩)
    · exact (Finset.mem_powersetCard.mp J.property).2
    · change (insert i.val J.val).card = d
      rw [Finset.card_insert_of_notMem (fun hi => hu i ((hw J).1 hi)), (hw J).2,
        Nat.sub_add_cancel (by omega)]
  · rintro (J | ⟨J, i⟩) p hp hmem
    · exact Finset.mem_compl.mp (hP hp) ((Finset.mem_powersetCard.mp J.property).1 hmem)
    · have hpJ := (Finset.mem_insert.mp hmem).resolve_left (hne i p hp)
      exact Finset.mem_compl.mp (hP hp) ((hw J).1 hpJ)
  · rintro (J | ⟨J, i⟩)
    · exact hP
    · exact fun p hp => Finset.mem_erase.mpr ⟨hne i p hp, hP hp⟩

private theorem coefficientTests_eq_iff (hz : ∀ j, ∀ i ∈ S, z j i = 0) (hU : U ⊆ Sᶜ)
    (M : Matrix (Fin h × ↥W) ↥U F) (f : Coeff n (d + 1)) :
    ((∀ j, z j ∈ suffixKernel f S) ∧ suffixPolarMatrix f S z W U = M) ↔
      coefficientTests S z W U d f = Sum.elim (fun _ => 0) (fun r j => M (j, r.1) r.2) := by
  have hpolar (j : Fin h) (J : ↥W) (i : ↥U) :
      coefficientTests S z W U d f (.inr (J, i)) j = suffixPolarMatrix f S z W U (j, J) i := by
    change ∑ k ∈ Sᶜ.erase i.val, suffixTopCoeff f (insert k (insert i.val J.val)) * z j k =
      suffixPolar f S J.val (z j) i.val
    rw [suffixPolar, ite_eq_right (Finset.mem_compl.mp (hU i.property))]
    exact Finset.sum_congr rfl fun k _ => by rw [Finset.insert_comm]
  constructor
  · rintro ⟨hk, hM⟩
    funext a j
    rcases a with J | ⟨J, i⟩
    · exact (Finset.mem_filter.mp (hk j)).2.2 _ J.property
    · rw [hpolar, hM]
      rfl
  · intro heq
    constructor
    · intro j
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz j,
        fun J hJ => congrFun (congrFun heq (.inl ⟨J, hJ⟩)) j⟩
    · ext ⟨j, J⟩ i
      rw [← hpolar]
      exact congrFun (congrFun heq (.inr (J, i))) j

/-- For independent prefix shifts, the kernel equations and the prescribed polar entries
outside a common pivot set each cost one bit. -/
theorem shift_coefficient_count : ShiftCoefficientCount := by
  intro n d h hd S z hz hind
  obtain ⟨P, hP, hcard, hsolve⟩ := shift_pivots S z hz hind
  refine ⟨P, hP, hcard, ?_⟩
  intro W hW U hU hdis M
  have hsurj := coefficientTests_surjective S z W U hd P hP hsolve hW hU hdis
  have hfiber := Nat.card_congr (Equiv.subtypeEquivRight
    (coefficientTests_eq_iff (d := d) S z W U hz hU M))
  have hdim : h * S.card.choose d + h * W.card * U.card =
      h * Fintype.card (↥(S.powersetCard d) ⊕ ↥W × ↥U) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe,
      Finset.card_powersetCard, Nat.mul_add, Nat.mul_assoc]
  rw [hfiber, hdim]
  exact shift_fiber_count _ hsurj _

end PolynomialSums
