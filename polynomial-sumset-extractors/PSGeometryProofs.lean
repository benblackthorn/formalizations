module

public import PSGeometry
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Complementary subspaces for the inputs through a stopping edge. -/

public section
noncomputable section
open Classical Module
namespace PolynomialSums

variable {n k : ℕ}

private theorem intermediate_subspace {P Q : Submodule F (V n)} (hPQ : P ≤ Q)
    (hP : finrank F P ≤ k) (hQ : k ≤ finrank F Q) :
    ∃ K : Submodule F (V n), P ≤ K ∧ K ≤ Q ∧ finrank F K = k := by
  induction k, hP using Nat.le_induction with
  | base => exact ⟨P, le_rfl, hPQ, rfl⟩
  | succ i _ ih =>
    obtain ⟨R, hPR, hRQ, hR⟩ := ih (Nat.le_of_succ_le hQ)
    have hlt : R < Q := lt_of_le_not_ge hRQ fun hQR => by
      have := Submodule.finrank_mono hQR
      omega
    obtain ⟨v, hvQ, hvR⟩ := exists_mem_notMem_of_lt hlt
    refine ⟨R ⊔ Submodule.span F {v}, hPR.trans le_sup_left,
      sup_le hRQ ((Submodule.span_singleton_le_iff_mem v Q).mpr hvQ), ?_⟩
    rw [Submodule.finrank_sup_span_singleton hvR, hR]

/-- The second summand varies in a `k`-space invisible to the past tests.
Its complement is invisible to all future tests. -/
private theorem complementary_directions (hkn : 2 * k ≤ n)
    (U W : Submodule F (V n →ₗ[F] F)) (hUW : Disjoint U W)
    (hU : finrank F U ≤ n - k) (hW : finrank F W ≤ k) :
    ∃ L K : Submodule F (V n), L ≤ W.dualCoannihilator ∧ K ≤ U.dualCoannihilator ∧
      IsCompl L K ∧ finrank F K = k := by
  have hsum : Codisjoint U.dualCoannihilator W.dualCoannihilator := by
    rw [codisjoint_iff, ← Subspace.dualCoannihilator_inf, hUW.eq_bot,
      Submodule.dualCoannihilator_bot]
  obtain ⟨P, hPU, hPW⟩ := hsum.exists_isCompl
  have hP : finrank F P ≤ k := by
    have hdim := Submodule.finrank_add_eq_of_isCompl hPW
    have hcodim := Subspace.finrank_add_finrank_dualCoannihilator_eq W
    exact (Nat.add_right_cancel (hdim.trans hcodim.symm)).le.trans hW
  have hfree : k ≤ finrank F U.dualCoannihilator := by
    have hdim : finrank F U + finrank F U.dualCoannihilator = finrank F (V n) :=
      Subspace.finrank_add_finrank_dualCoannihilator_eq U
    rw [finrank_pi, Fintype.card_fin] at hdim
    omega
  obtain ⟨K, hPK, hKU, hK⟩ := intermediate_subspace hPU hP hfree
  obtain ⟨L, hLW, hLK⟩ := (hPW.codisjoint.mono_left hPK).symm.exists_isCompl
  exact ⟨L, K, hLW, hKU, hLK, hK⟩

private theorem card_sums_of_isCompl {L K : Submodule F (V n)} (hLK : IsCompl L K)
    {A B : Finset (V n)} (hA : ∀ x ∈ A, x ∈ L) (hB : ∀ y ∈ B, y ∈ K) :
    ((A ×ˢ B).image (fun p => p.1 + p.2)).card = A.card * B.card := by
  rw [← Finset.card_product]
  apply Finset.card_image_of_injOn
  intro p hp q hq heq
  obtain ⟨hpx, hpy⟩ := Finset.mem_product.mp hp
  obtain ⟨hqx, hqy⟩ := Finset.mem_product.mp hq
  have hpq : (⟨p.1, hA _ hpx⟩, ⟨p.2, hB _ hpy⟩) =
      ((⟨q.1, hA _ hqx⟩, ⟨q.2, hB _ hqy⟩) : L × K) :=
    (L.prodEquivOfIsCompl K hLK).injective heq
  exact congrArg (fun z : L × K => ((z.1 : V n), (z.2 : V n))) hpq

/-- A large part at a stopping edge is a sum of two sets with unique representations.
The output on the part depends only on the second summand. -/
theorem large_part_decomposition : LargePartDecomposition := by
  intro n k _ hkn U W hUW hU hW M h hlarge hmem hout
  obtain ⟨L, K, hLW, hKU, hLK, hK⟩ := complementary_directions hkn U W hUW hU hW
  let A := M.filter (· ∈ L)
  let B := (K : Set (V n)).toFinset
  have memA {x : V n} : x ∈ A ↔ x ∈ M ∧ x ∈ L := Finset.mem_filter
  have memB {y : V n} : y ∈ B ↔ y ∈ K := Set.mem_toFinset
  have stable (x y : V n) (hy : y ∈ K) : x + y ∈ M ↔ x ∈ M := by
    have heq (u : V n →ₗ[F] F) (hu : u ∈ U) : u (x + y) = u x := by
      rw [map_add, (Submodule.mem_dualCoannihilator y).mp (hKU hy) u hu, add_zero]
    exact ⟨fun hxy => hmem _ hxy _ heq, fun hx => hmem _ hx _ fun u hu => (heq u hu).symm⟩
  have add_mem {x y : V n} (hx : x ∈ A) (hy : y ∈ B) : x + y ∈ M :=
    (stable x y (memB.mp hy)).mpr (memA.mp hx).1
  have hsum : M = (A ×ˢ B).image (fun p => p.1 + p.2) := by
    ext z
    constructor
    · intro hz
      obtain ⟨x, y, hx, hy, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp hLK.codisjoint z
      have hxA := memA.mpr ⟨(stable x y hy).mp hz, hx⟩
      exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hxA, memB.mpr hy⟩, rfl⟩
    · intro hz
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_product.mp hp).elim add_mem
  have hcard : M.card = A.card * B.card := by
    rw [hsum]
    exact card_sums_of_isCompl hLK (fun _ hx => (memA.mp hx).2) (fun _ hy => memB.mp hy)
  have hB : B.card = 2 ^ k := by
    rw [Set.toFinset_card]
    change Fintype.card K = 2 ^ k
    rw [Module.card_eq_pow_finrank (K := F), hK, ZMod.card]
  have hA : 2 ^ k ≤ A.card := by
    rw [hcard, hB, two_mul, pow_add] at hlarge
    exact Nat.le_of_mul_le_mul_right hlarge (Nat.pow_pos (by decide))
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (lt_of_lt_of_le (Nat.pow_pos (by decide)) hA)
  refine ⟨A, B, fun y => h (a + y), hA, hB.ge, hsum, hcard, ?_⟩
  intro x hx y hy
  apply hout _ (add_mem hx hy) _ (add_mem ha hy)
  intro w hw
  have vanishes {z : V n} (hz : z ∈ A) : w z = 0 :=
    (Submodule.mem_dualCoannihilator z).mp (hLW (memA.mp hz).2) w hw
  rw [map_add, map_add, vanishes hx, vanishes ha]

end PolynomialSums
