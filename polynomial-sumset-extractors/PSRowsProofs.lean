module

public import PSRows
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.FieldTheory.Finiteness

/-! Counting dual rows by incidences with combinations of initial products. -/

public section
noncomputable section
open Classical Module
namespace PolynomialSums

variable {l m : ℕ}

private theorem binary_card (A : Type) [AddCommGroup A] [Module F A] [Fintype A] :
    Fintype.card A = 2 ^ finrank F A := by
  rw [Module.card_eq_pow_finrank (K := F), ZMod.card]

section Dot

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def dotPerp (U : Submodule F (ι → F)) : Submodule F (ι → F) :=
  U.dualAnnihilator.map (dotProductEquiv F ι).symm.toLinearMap

private theorem mem_dotPerp (U : Submodule F (ι → F)) (x : ι → F) :
    x ∈ dotPerp U ↔ ∀ y ∈ U, dotProduct x y = 0 := by
  rw [dotPerp, Submodule.mem_map_equiv, Submodule.mem_dualAnnihilator]
  rfl

private theorem finrank_dotPerp (U : Submodule F (ι → F)) :
    finrank F U + finrank F (dotPerp U) = finrank F (ι → F) := by
  rw [dotPerp, LinearEquiv.finrank_map_eq]
  exact Subspace.finrank_add_finrank_dualAnnihilator_eq U

private theorem isotropic_bound (U : Submodule F (ι → F))
    (h : ∀ x ∈ U, ∀ y ∈ U, dotProduct x y = 0) :
    2 * finrank F U ≤ Fintype.card ι := by
  have hsub : U ≤ dotPerp U := fun x hx => (mem_dotPerp U x).mpr (h x hx)
  rw [two_mul, ← finrank_pi F, ← finrank_dotPerp U]
  exact Nat.add_le_add_left (Submodule.finrank_mono hsub) _

end Dot

section Orthogonal

variable {P : Submodule F (DualRow l)}

private theorem first_injective (hp : ∀ x : V l, ∃ z : V l, (x, z) ∈ P)
    {r s : DualRow l} (hr : r ∈ orthogonalRows P) (hs : s ∈ orthogonalRows P)
    (heq : r.1 = s.1) : r = s := by
  refine Prod.ext heq (sub_eq_zero.mp (dotProduct_eq_zero_iff.mp ?_))
  intro x
  obtain ⟨z, hz⟩ := hp x
  rw [sub_dotProduct, sub_eq_zero]
  apply add_left_cancel (a := dotProduct s.1 z)
  rw [← heq, hr (x, z) hz, heq, hs (x, z) hz]

private theorem orthogonal_card (hp : ∀ x : V l, ∃ z : V l, (x, z) ∈ P) :
    Nat.card (orthogonalRows P) ≤ 2 ^ l := by
  have hinj : Function.Injective (fun r : orthogonalRows P => r.val.1) :=
    fun r s h => Subtype.ext (first_injective hp r.property s.property h)
  have h := Nat.card_le_card_of_injective _ hinj
  simpa only [Nat.card_eq_fintype_card, V, Fintype.card_fun, ZMod.card,
    Fintype.card_fin] using h

/-- At a fixed multiplier b the compatible rows form a linear space. -/
private def compatible (P : Submodule F (DualRow l)) (b : DualRow l) :
    Submodule F (DualRow l) where
  carrier := {r | r ∈ orthogonalRows P ∧ dualMul r b ∈ P}
  zero_mem' := by
    constructor
    · intro s _
      simp
    · simp [dualMul]
      exact P.zero_mem
  add_mem' := by
    rintro r s ⟨hr, hrb⟩ ⟨hs, hsb⟩
    constructor
    · intro t ht
      simp only [Prod.fst_add, Prod.snd_add, add_dotProduct]
      rw [add_add_add_comm, hr t ht, hs t ht, zero_add]
    · simpa only [dualMul, Prod.fst_add, Prod.snd_add, add_mul, Prod.mk_add_mk,
        add_add_add_comm (r.1 * b.2) (s.1 * b.2)] using P.add_mem hrb hsb
  smul_mem' := by
    rintro c r ⟨hr, hrb⟩
    constructor
    · intro t ht
      simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, ← smul_add, hr t ht, smul_zero]
    · simpa only [dualMul, Prod.smul_fst, Prod.smul_snd, smul_mul_assoc, smul_add,
        Prod.smul_mk] using P.smul_mem c hrb

private def marked (b : DualRow l) : Finset (Fin l) :=
  Finset.univ.filter fun i => b.1 i = 0 ∧ b.2 i = 1

private def restrictFirst (R : Submodule F (DualRow l)) (I : Finset (Fin l)) :
    R →ₗ[F] (↥I → F) where
  toFun r i := r.val.1 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem marked_pairing {b r s : DualRow l}
    (hr : r ∈ orthogonalRows P) (hs : dualMul s b ∈ P)
    (hr0 : ∀ i ∉ marked b, r.1 i = 0) (hs0 : ∀ i ∉ marked b, s.1 i = 0) :
    dotProduct (fun i : ↥(marked b) => r.1 i) (fun i => s.1 i) = 0 := by
  have h := hr _ hs
  have hzero : s.1 * b.1 = 0 := by
    ext i
    by_cases hi : i ∈ marked b
    · simp [(Finset.mem_filter.mp hi).2.1]
    · simp [hs0 i hi]
  simp only [dualMul, hzero, dotProduct_zero, add_zero] at h
  unfold dotProduct at h ⊢
  rw [← Finset.sum_subtype (marked b) (fun _ => Iff.rfl) (fun i => r.1 i * s.1 i)]
  refine Eq.trans ?_ h
  rw [← Finset.sum_subset (Finset.subset_univ (marked b))
    (f := fun i => r.1 i * (s.1 * b.2 + s.2 * b.1) i) (fun i _ hi => by simp [hr0 i hi])]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hu, hv⟩ := (Finset.mem_filter.mp hi).2
  simp [hu, hv]

/-- Restricting to first components supported on the marked coordinates leaves
a totally isotropic space for their ordinary dot product. -/
private theorem compatible_dim (hp : ∀ x : V l, ∃ z : V l, (x, z) ∈ P)
    (b : DualRow l) :
    2 * finrank F (compatible P b) + (marked b).card ≤ 2 * l := by
  let I := marked b
  let outside := restrictFirst (compatible P b) Iᶜ
  let inside := (restrictFirst (compatible P b) I).comp outside.ker.subtype
  have hsupp (r : outside.ker) (i : Fin l) (hi : i ∉ I) : r.val.val.1 i = 0 :=
    congrFun (LinearMap.mem_ker.mp r.property) ⟨i, Finset.mem_compl.mpr hi⟩
  have hinj : Function.Injective inside := by
    intro r s heq
    apply Subtype.ext
    apply Subtype.ext
    apply first_injective hp r.val.property.1 s.val.property.1
    ext i
    by_cases hi : i ∈ I
    · exact congrFun heq ⟨i, hi⟩
    · rw [hsupp r i hi, hsupp s i hi]
  have hiso : 2 * finrank F inside.range ≤ Fintype.card ↥I := by
    apply isotropic_bound
    rintro _ ⟨r, rfl⟩ _ ⟨s, rfl⟩
    exact marked_pairing r.val.property.1 s.val.property.2 (hsupp r) (hsupp s)
  rw [LinearMap.finrank_range_of_inj hinj, Fintype.card_coe] at hiso
  have hout := outside.range.finrank_le
  rw [finrank_pi, Fintype.card_coe, Finset.card_compl, Fintype.card_fin] at hout
  have hle := I.card_le_univ
  rw [Fintype.card_fin] at hle
  rw [← outside.finrank_range_add_finrank_ker]
  change 2 * _ + I.card ≤ _
  omega

end Orthogonal

section Coefficients

variable {j d : ℕ}

private def combination (X Z : Fin l → V m) (c : Coeff m j) : DualRow l :=
  ∑ t, c t • productRow j X Z t

private theorem combination_fst (X Z : Fin l → V m) (c : Coeff m j) (i : Fin l) :
    (combination X Z c).1 i = dotProduct (values j (X i)) c := by
  rw [dotProduct_comm]
  simp only [combination, Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, productRow,
    Pi.smul_apply, smul_eq_mul, dotProduct]

private theorem combination_snd (X Z : Fin l → V m) (c : Coeff m j) (i : Fin l) :
    (combination X Z c).2 i = dotProduct (tangent j (X i) (Z i)) c := by
  rw [dotProduct_comm]
  simp only [combination, Prod.snd_sum, Finset.sum_apply, Prod.smul_snd, productRow,
    Pi.smul_apply, smul_eq_mul, dotProduct]

private def rowTimes (j : ℕ) (X Z : Fin l → V m) (r : DualRow l) :
    Coeff m j →ₗ[F] DualRow l where
  toFun c := ∑ t, c t • dualMul r (productRow j X Z t)
  map_add' c c' := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a c := by simp only [Pi.smul_apply, smul_assoc, RingHom.id_apply, Finset.smul_sum]

private theorem rowTimes_apply (X Z : Fin l → V m) (r : DualRow l) (c : Coeff m j) :
    rowTimes j X Z r c = dualMul r (combination X Z c) := by
  change (∑ t, c t • dualMul r (productRow j X Z t)) = _
  apply Prod.ext
  · simp only [combination, dualMul, Prod.fst_sum, Prod.smul_fst, Finset.mul_sum, mul_smul_comm]
  · simp only [combination, dualMul, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst,
      Prod.smul_snd, Finset.mul_sum, mul_smul_comm, smul_add, Finset.sum_add_distrib]

private theorem codim_comap {C : Type} [AddCommGroup C] [Module F C] [Module.Finite F C]
    {P A : Submodule F (DualRow l)} (hPA : P ≤ A) (f : C →ₗ[F] DualRow l)
    (hf : ∀ c, f c ∈ A) :
    finrank F C + finrank F P ≤ finrank F (P.comap f) + finrank F A := by
  have hr : (P.mkQ.comp f).range ≤ (P.mkQ.comp A.subtype).range := by
    rintro _ ⟨c, rfl⟩
    exact ⟨⟨f c, hf c⟩, rfl⟩
  have hdim := Submodule.finrank_mono hr
  have hc := (P.mkQ.comp f).finrank_range_add_finrank_ker
  have ha := (P.mkQ.comp A.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.ker_comp, P.ker_mkQ] at hc ha
  rw [(Submodule.comapSubtypeEquivOfLe hPA).finrank_eq] at ha
  omega

/-- The coefficient space mapping into P loses at most the dimension gained by P. -/
private theorem coefficient_space (X Z : Fin l → V m) (P : Submodule F (DualRow l))
    (r : DualRow l) (q : ℕ)
    (hg : finrank F (adjoinRow d X Z P r) ≤ finrank F P + 4 * q) :
    ∃ K : Submodule F (Coeff m (d - 1)), finrank F (dotPerp K) ≤ 4 * q ∧
      ∀ c ∈ K, dualMul r (combination X Z c) ∈ P := by
  let f := rowTimes (d - 1) X Z r
  have hf (c) : f c ∈ adjoinRow d X Z P r := by
    apply Submodule.mem_sup_right
    change (∑ t, c t • dualMul r (productRow (d - 1) X Z t)) ∈ _
    apply Submodule.sum_mem
    intro t _
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨t, rfl⟩
  refine ⟨P.comap f, ?_, ?_⟩
  · have h := codim_comap (P := P) (A := adjoinRow d X Z P r) le_sup_left f hf
    unfold Coeff at h
    rw [← finrank_dotPerp (P.comap f)] at h
    omega
  · intro c hc
    rw [← rowTimes_apply]
    exact hc

end Coefficients

section Averaging

private theorem incidence_swap {A B : Type} (s : Finset A) (t : Finset B)
    (p : A → B → Prop) [∀ a b, Decidable (p a b)] :
    ∑ a ∈ s, (t.filter fun b => p a b).card =
      ∑ b ∈ t, (s.filter fun a => p a b).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]

private theorem pair_fiber {A : Type} [AddCommGroup A] [Fintype A]
    (f : A →+ F × F) (hz : ∃ z, f z = (0, 1)) :
    Fintype.card A ≤ 4 * (Finset.univ.filter fun x => f x = (0, 1)).card := by
  obtain ⟨z, hz⟩ := hz
  let fiber (b : F × F) := Finset.univ.filter fun x => f x = b
  have hle (b : F × F) : (fiber b).card ≤ (fiber (0, 1)).card := by
    by_cases hb : (fiber b).Nonempty
    · obtain ⟨y, hy⟩ := hb
      have hy' : f y = b := (Finset.mem_filter.mp hy).2
      apply Finset.card_le_card_of_injOn (fun x => x - y + z)
      · intro x hx
        have hx' : f x = b := (Finset.mem_filter.mp hx).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [map_add, map_sub, hx', hy', sub_self, zero_add, hz]⟩
      · exact fun _ _ _ _ h => sub_left_inj.mp (add_right_cancel h)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hb]
  have hmap : Set.MapsTo f (↑(Finset.univ : Finset A)) ↑(Finset.univ : Finset (F × F)) :=
    fun _ _ => Finset.mem_univ _
  calc
    Fintype.card A = ∑ b, (fiber b).card := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hmap]
    _ ≤ ∑ _ : F × F, (fiber (0, 1)).card := Finset.sum_le_sum fun b _ => hle b
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card]; rfl

private theorem exceptional_frequency {j : ℕ} (X Z : Fin l → V m)
    (K : Submodule F (Coeff m j)) (i : Fin l) (hi : i ∈ exceptionalColumns X Z (dotPerp K)) :
    Fintype.card K ≤
      4 * (Finset.univ.filter fun c : K => i ∈ marked (combination X Z c.val)).card := by
  let u := values j (X i)
  let v := tangent j (X i) (Z i)
  let f : K →+ F × F :=
    { toFun := fun c => (dotProduct u c.val, dotProduct v c.val)
      map_zero' := by simp
      map_add' := by intros; simp [dotProduct_add] }
  obtain ⟨hv, hvu⟩ := (Finset.mem_filter.mp hi).2
  rw [mem_dotPerp] at hv hvu
  obtain ⟨x, hx⟩ := not_forall.mp hv
  obtain ⟨hxK, hxv⟩ := not_imp.mp hx
  obtain ⟨y, hy⟩ := not_forall.mp hvu
  obtain ⟨hyK, hyv⟩ := not_imp.mp hy
  rw [add_dotProduct] at hyv
  have hz : ∃ z, f z = (0, 1) := by
    have bits : ∀ a b c d : F, b ≠ 0 → d + c ≠ 0 →
        (a, b) = (0, 1) ∨ (c, d) = (0, 1) ∨ (a, b) + (c, d) = (0, 1) := by decide
    rcases bits (dotProduct u x) _ _ _ hxv hyv with h | h | h
    · exact ⟨⟨x, hxK⟩, h⟩
    · exact ⟨⟨y, hyK⟩, h⟩
    · exact ⟨⟨x, hxK⟩ + ⟨y, hyK⟩, (map_add f _ _).trans h⟩
  have hf (c : K) : f c = (dotProduct u c.val, dotProduct v c.val) := rfl
  simpa only [marked, Finset.mem_filter, Finset.mem_univ, true_and, combination_fst,
    combination_snd, hf, Prod.mk.injEq, u, v] using pair_fiber f hz

/-- Count marked coordinates only inside J, where every coordinate is marked
at least a quarter of the time. This keeps the fraction independent of l. -/
private theorem many_marks {A B : Type} [Fintype A] [DecidableEq B]
    (J : Finset B) (f : A → Finset B) (E : ℕ) (he : E ≤ J.card)
    (hf : ∀ i ∈ J, Fintype.card A ≤ 4 * (Finset.univ.filter fun a => i ∈ f a).card) :
    Fintype.card A ≤ 8 * (Finset.univ.filter fun a => E ≤ 8 * (f a).card).card := by
  by_cases hj : J.card = 0
  · have hE : E = 0 := by omega
    simp [hE]
    omega
  let n (a : A) := (J.filter fun i => i ∈ f a).card
  have lower : J.card * Fintype.card A ≤ 4 * ∑ a, n a := by
    have h := Finset.sum_le_sum hf
    rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum,
      incidence_swap J Finset.univ (fun i a => i ∈ f a)] at h
    exact h
  have upper (a : A) :
      8 * n a ≤ J.card + (if E ≤ 8 * (f a).card then 1 else 0) * (8 * J.card) := by
    split
    · have h : n a ≤ J.card := Finset.card_le_card (Finset.filter_subset _ _)
      omega
    · have h : n a ≤ (f a).card :=
        Finset.card_le_card fun _ hi => (Finset.mem_filter.mp hi).2
      omega
  have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ => upper a)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, ← Finset.sum_mul, Finset.sum_boole, Nat.cast_id, mul_comm (Fintype.card A),
    mul_comm _ (8 * J.card), mul_assoc 8] at h
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hj)
  rw [mul_left_comm J.card 8]
  omega

end Averaging

private def incident (P : Submodule F (DualRow l)) (E : ℕ) (r b : DualRow l) : Prop :=
  E ≤ 8 * (marked b).card ∧ dualMul r b ∈ P

/-- Every row of small growth has enough multipliers in the full coefficient space,
even though the coefficient subspace can depend on that row. -/
private theorem row_frequency {d : ℕ} (q : ℕ) (X Z : Fin l → V m)
    (P : Submodule F (DualRow l)) (r : DualRow l)
    (hg : finrank F (adjoinRow d X Z P r) ≤ finrank F P + 4 * q) :
    Fintype.card (Coeff m (d - 1)) ≤
      (Finset.univ.filter fun c : Coeff m (d - 1) =>
        incident P (exceptionCount d q X Z) r (combination X Z c)).card * 2 ^ (4 * q + 3) := by
  obtain ⟨K, hdim, hK⟩ := coefficient_space X Z P r q hg
  let E := exceptionCount d q X Z
  let J := exceptionalColumns X Z (dotPerp K)
  have he : E ≤ J.card := Nat.sInf_le ⟨dotPerp K, hdim, rfl⟩
  let good := Finset.univ.filter fun c : K => E ≤ 8 * (marked (combination X Z c.val)).card
  have hgood : Fintype.card K ≤ 8 * good.card :=
    many_marks J (fun c : K => marked (combination X Z c.val)) E he
      (exceptional_frequency X Z K)
  let allGood := Finset.univ.filter fun c : Coeff m (d - 1) =>
    incident P E r (combination X Z c)
  have hle : good.card ≤ allGood.card := by
    apply Finset.card_le_card_of_injOn (fun c : K => c.val) _ Subtype.val_injective.injOn
    intro c hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2,
      hK _ c.property⟩
  calc
    Fintype.card (Coeff m (d - 1)) ≤ Fintype.card K * 2 ^ (4 * q) := by
      rw [binary_card, binary_card, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      exact (finrank_dotPerp K).symm.le.trans (Nat.add_le_add_left hdim _)
    _ ≤ 8 * allGood.card * 2 ^ (4 * q) :=
      Nat.mul_le_mul_right _ (hgood.trans (Nat.mul_le_mul_left 8 hle))
    _ = allGood.card * 2 ^ (4 * q + 3) := by
      rw [pow_add, mul_assoc, mul_comm 8, mul_assoc]
      rfl

private theorem multiplier_frequency {A : Type} [Fintype A]
    {P : Submodule F (DualRow l)} (hp : ∀ x : V l, ∃ z : V l, (x, z) ∈ P)
    (row : A → DualRow l) (hinj : Function.Injective row)
    (horth : ∀ a, row a ∈ orthogonalRows P) (E : ℕ) (b : DualRow l) :
    (Finset.univ.filter fun a => incident P E (row a) b).card * 2 ^ (E / 16) ≤ 2 ^ l := by
  let S := Finset.univ.filter fun a => incident P E (row a) b
  by_cases hs : S.Nonempty
  · obtain ⟨a, ha⟩ := hs
    have hmark : E ≤ 8 * (marked b).card := (Finset.mem_filter.mp ha).2.1
    have hdim := compatible_dim hp b
    let f : ↥S → compatible P b := fun x =>
      ⟨row x.val, horth x.val, (Finset.mem_filter.mp x.property).2.2⟩
    have hfi : Function.Injective f := by
      intro x y h
      exact Subtype.ext (hinj (congrArg Subtype.val h))
    have hle := Fintype.card_le_of_injective f hfi
    rw [Fintype.card_coe, binary_card] at hle
    refine (Nat.mul_le_mul_right _ hle).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · change S.card * _ ≤ _
    simp [Finset.not_nonempty_iff_eq_empty.mp hs]

private theorem count_incident {A B : Type} [Fintype A] [Fintype B] [Nonempty B]
    (p : A → B → Prop) [∀ a b, Decidable (p a b)] (cost saving bound : ℕ)
    (lower : ∀ a, Fintype.card B ≤ (Finset.univ.filter fun b => p a b).card * cost)
    (upper : ∀ b, (Finset.univ.filter fun a => p a b).card * saving ≤ bound) :
    Fintype.card A * saving ≤ bound * cost := by
  have hlow := Finset.sum_le_sum (s := Finset.univ) (fun a _ => lower a)
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Finset.sum_mul,
    incidence_swap Finset.univ Finset.univ p] at hlow
  have hupp := Finset.sum_le_sum (s := Finset.univ) (fun b _ => upper b)
  rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hupp
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := B))
  rw [← mul_assoc, mul_comm (Fintype.card B), ← mul_assoc]
  refine (Nat.mul_le_mul_right _ hlow).trans ?_
  rw [mul_right_comm _ cost]
  exact Nat.mul_le_mul_right _ hupp

/-- For d ≥ 2, a row orthogonal to a space projecting onto all first components
costs at most l bits. Small dimension growth saves one bit per sixteen exceptions,
with a loss of at most 4q + 3 bits from averaging over multipliers. -/
theorem one_row_bound (d : ℕ) (hd : 2 ≤ d) : OneRowBound d := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_succ_le hd)
  intro m l q X Z P hp
  refine ⟨orthogonal_card hp, ?_⟩
  let A := {r : DualRow l // r ∈ orthogonalRows P ∧
    finrank F (adjoinRow (j + 1) X Z P r) ≤ finrank F P + 4 * q}
  let E := exceptionCount (j + 1) q X Z
  let p (a : A) (c : Coeff m j) := incident P E a.val (combination X Z c)
  rw [Nat.card_eq_fintype_card, add_assoc l, pow_add 2 l]
  apply count_incident p
  · exact fun a => row_frequency q X Z P a.val a.property.2
  · intro c
    exact multiplier_frequency hp (fun a : A => a.val) Subtype.val_injective
      (fun a => a.property.1) E (combination X Z c)

end PolynomialSums
