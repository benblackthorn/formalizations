module

public import ConductorDescent.Statements.Cycles
public import ConductorDescent.Boundary.Shortage

/-!
# Realizing cycles on occurrences

A multiset identity remembers all multiplicities. Match the two fibres
over each value to transfer a multiset decomposition to the original
positions. The resulting equivalence retains a distinct index even for
two cycles with the same phase.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u v

variable {I : Type u} {J : Type v} [Fintype I] [Fintype J] {k p h : ℕ}

/-- Counting in the bag and counting sites give the same multiplicity. -/
theorem count_rowBag (A : I → ℂ) (z : ℂ) : (rowBag A).count z = occurrences A z := by
  simp [rowBag, Multiset.count_map, ← Finset.filter_val, occurrences, eq_comm (a := z)]

/-- Equal bags have matching occurrences over every value. -/
theorem match_bags {A : I → ℂ} {B : J → ℂ} (eq : rowBag A = rowBag B) :
    ∃ e : I ≃ J, ∀ i, B (e i) = A i := by
  have same (z : ℂ) : Fintype.card {i // A i = z} = Fintype.card {j // B j = z} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact (count_rowBag A z).symm.trans ((congrArg (Multiset.count z) eq).trans (count_rowBag B z))
  let e (z : ℂ) := Fintype.equivOfCardEq (same z)
  refine ⟨(Equiv.sigmaFiberEquiv A).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv B)), fun i => ?_⟩
  exact (e (A i) ⟨i, rfl⟩).2

/-- Index the full root alphabet by the powers of a chosen generator. -/
theorem index_roots [NeZero p] {ζ : ℂ} (prim : IsPrimitiveRoot ζ p) :
    ∃ e : Fin p ≃ ↥(roots p), ∀ j, (e j).val = ζ ^ j.val := by
  let f : Fin p → ↥(roots p) := fun j => ⟨ζ ^ j.val, letter_pow prim.pow_eq_one⟩
  have bij : Function.Bijective f := by
    constructor
    · exact fun i j e => Fin.ext (prim.pow_inj i.isLt j.isLt (congrArg Subtype.val e))
    · intro z
      obtain ⟨j, hj, eq⟩ := prim.eq_pow_of_pow_eq_one z.2
      exact ⟨⟨j, hj⟩, Subtype.ext eq⟩
  exact ⟨Equiv.ofBijective f bij, fun _ => rfl⟩

/-- Enumerating a rectangular array gives the sum of the bags of its cycles. -/
theorem cycle_product (p : ℕ) (c : Fin h → ℂ) :
    rowBag (fun x : Fin h × Fin p => c x.1 * root p ^ x.2.val) =
      ∑ i, cycleBag p (c i) := by
  ext z
  simp only [Multiset.count_sum', cycleBag, count_rowBag, occurrences, Finset.card_filter,
    Fintype.sum_prod_type]

/-- A fixed-length bag decomposition gives the occurrence partition from
the statement. The phases may belong to a larger alphabet than the cycle. -/
theorem realize_cycles {A : I → ℂ} (hp : 0 < p) (c : Fin h → ℂ)
    (unit : ∀ i, ‖c i‖ = 1) (eq : rowBag A = ∑ i, cycleBag p (c i)) :
    SplitsIntoCycles h p A := by
  let : NeZero p := ⟨hp.ne'⟩
  obtain ⟨e, he⟩ := index_roots (root_primitive p hp.ne')
  obtain ⟨u, hu⟩ := match_bags ((cycle_product p c).trans eq.symm)
  refine ⟨c, unit, ((Equiv.refl (Fin h)).prodCongr e.symm).trans u, fun i z => ?_⟩
  change A (u (i, e.symm z)) = c i * z.val
  rw [hu]
  change c i * root p ^ (e.symm z).val = _
  rw [← he, e.apply_symm_apply]

/-- When all constituent cycles have the same length, an arbitrary decomposition records
a number of cycles and one alphabet multiplier for each. -/
theorem homogeneous {X : Multiset ℂ} (cyc : Cycles k X)
    (only : ∀ q : ℕ, q.Prime → q ∣ k → ∀ a ∈ roots k, cycleBag q a ≤ X → q = p) :
    ∃ h : ℕ, X.card = h * p ∧ ∃ c : Fin h → ℂ,
      (∀ i, c i ∈ roots k) ∧ X = ∑ i, cycleBag p (c i) := by
  induction cyc with
  | nil => exact ⟨0, by simp, Fin.elim0, fun i => Fin.elim0 i, by simp⟩
  | cons q θ qp dv phase _ ih =>
    obtain rfl := only q qp dv θ phase le_self_add
    obtain ⟨h, card, c, hc, eq⟩ := ih (fun r rp rd a ha sub =>
      only r rp rd a ha (sub.trans le_add_self))
    refine ⟨h + 1, ?_, Fin.cons θ c, ?_, ?_⟩
    · rw [Multiset.card_add, card_cycleBag, card, Nat.succ_mul, add_comm]
    · intro i
      refine Fin.cases phase (fun j => ?_) i
      rw [Fin.cons_succ]
      exact hc j
    · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, eq]

/-- When all available primes agree, an arbitrary decomposition records
a number of cycles and one alphabet multiplier for each. -/
theorem uniform_decomposition (only : ∀ q : ℕ, q.Prime → q ∣ k → q = p)
    {X : Multiset ℂ} (cyc : Cycles k X) :
    ∃ h : ℕ, X.card = h * p ∧ ∃ c : Fin h → ℂ,
      (∀ i, c i ∈ roots k) ∧ X = ∑ i, cycleBag p (c i) := by
  exact homogeneous cyc (fun q qp dv _ _ _ => only q qp dv)

/-- If the bag decomposes over a single available prime, all its cycles
can be realized on the original positions. -/
theorem realize_uniform (hk : k ≠ 0) (pp : p.Prime) (only : ∀ q : ℕ, q.Prime → q ∣ k → q = p)
    {A : I → ℂ} (cyc : Cycles k (rowBag A)) (eq : Fintype.card I = h * p) :
    SplitsIntoCycles h p A := by
  obtain ⟨j, size, c, hc, bag⟩ := uniform_decomposition only cyc
  rw [card_rowBag, eq] at size
  obtain rfl := Nat.eq_of_mul_eq_mul_right pp.pos size
  exact realize_cycles pp.pos c (fun i => Complex.norm_eq_one_of_pow_eq_one (hc i) hk) bag

/-- The extra site in a completed row has its own occurrence of one. -/
theorem Assembly.completed (A : I → ℂ) : rowBag (completedRow A) = 1 ::ₘ rowBag A := by
  ext z
  rw [Multiset.count_cons, count_rowBag, count_rowBag]
  simp only [occurrences, Finset.card_filter, Fintype.sum_option]
  simp [completedRow, add_comm, eq_comm]

end ConductorDescent.Interval
