module

public import PolynomialSums
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness

/-! The dimension cost of directions with derivatives in a fixed space. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {m r h D : ℕ}

/-- The kernel of this map consists of directions killed by every block form. -/
private def blockMap (u : Forms m r h) : V m →ₗ[F] (Fin r × Fin h → F) where
  toFun z ib := ∑ p, u ib.1 ib.2 p * z p
  map_add' z y := by
    funext ib
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c z := by
    funext ib
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => mul_left_comm _ _ _

private def monDeriv (s : Finset (Fin m)) (x z : V m) : F :=
  ∑ p ∈ s, z p * mon x (s.erase p)

private theorem monDeriv_singleton (p : Fin m) (x z : V m) :
    monDeriv {p} x z = z p := by
  simp [monDeriv, mon]

private theorem monDeriv_insert {s : Finset (Fin m)} {p : Fin m} (hp : p ∉ s) (x z : V m) :
    monDeriv (insert p s) x z = z p * mon x s + x p * monDeriv s x z := by
  unfold monDeriv
  rw [Finset.sum_insert hp, Finset.erase_insert hp, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun q hq => ?_
  have hpq : p ≠ q := fun e => hp (e ▸ hq)
  rw [Finset.erase_insert_of_ne hpq, mon, Finset.prod_insert (Finset.notMem_mono
    (Finset.erase_subset q s) hp), mul_left_comm]
  rfl

private def factor (u : Forms m r h) (w : Fin r → Option (Fin h)) (x : V m) (i : Fin r) : F :=
  match w i with
  | none => 1
  | some b => ∑ p, u i b p * x p

private def Avoids (u : Forms m r h) (I : Finset (Fin r)) (s : Finset (Fin m)) : Prop :=
  ∀ i ∈ I, ∀ b, ∀ p ∈ s, u i b p = 0

private def Contracts (D : ℕ) (u : Forms m r h) (w : Fin r → Option (Fin h))
    (I : Finset (Fin r)) (s : Finset (Fin m)) : Prop :=
  ∃ L : Coeff m D →ₗ[F] F, ∀ x z, blockMap u z = 0 →
    L (tangent D x z) = monDeriv s x z * ∏ i ∈ I, factor u w x i

private theorem contract_insert {u : Forms m r h} (hu : DisjointBlocks u)
    (w : Fin r → Option (Fin h)) {I : Finset (Fin r)} {i : Fin r} (hi : i ∉ I)
    (ih : ∀ t, t.card + I.card ≤ D → Avoids u I t → Contracts D u w I t)
    (s : Finset (Fin m)) (hsize : s.card + I.card + 1 ≤ D) (hrest : Avoids u I s)
    (hoverlap : ∀ b, ∀ p ∈ s, u i b p = 0 ∨ s = {p}) :
    Contracts D u w (insert i I) s := by
  cases hw : w i with
  | none =>
    obtain ⟨L, hL⟩ := ih s (by omega) hrest
    refine ⟨L, fun x z hz => ?_⟩
    simp [hL x z hz, Finset.prod_insert hi, factor, hw]
  | some b =>
    have step : ∀ p, ∃ L : Coeff m D →ₗ[F] F, ∀ x z, blockMap u z = 0 →
        L (tangent D x z) = u i b p *
          ((z p * mon x s + x p * monDeriv s x z) * ∏ j ∈ I, factor u w x j) := by
      intro p
      by_cases hc : u i b p = 0
      · exact ⟨0, fun _ _ _ => by simp [hc]⟩
      by_cases hp : p ∈ s
      · -- The repeated coordinate would contribute the derivative of a square.
        have hs := (hoverlap b p hp).resolve_left hc
        refine ⟨0, fun x z _ => ?_⟩
        simp [hs, monDeriv_singleton, mon, mul_comm (x p) (z p), CharTwo.add_self_eq_zero]
      have havoid : Avoids u I (insert p s) := by
        intro j hj c q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact (hu i j (fun e => hi (e ▸ hj)) b c q).resolve_left hc
        exact hrest j hj c q hq
      obtain ⟨L, hL⟩ := ih (insert p s) (by rw [Finset.card_insert_of_notMem hp]; omega) havoid
      refine ⟨u i b p • L, fun x z hz => ?_⟩
      rw [LinearMap.smul_apply, smul_eq_mul, hL x z hz, monDeriv_insert hp]
    choose L hL using step
    refine ⟨∑ p, L p, fun x z hz => ?_⟩
    have hzero : ∑ p, u i b p * z p = 0 := congrFun hz (i, b)
    rw [LinearMap.sum_apply, Finset.prod_insert hi]
    calc
      _ = ((∑ p, u i b p * z p) * mon x s + (∑ p, u i b p * x p) * monDeriv s x z) *
          ∏ j ∈ I, factor u w x j := by
        simp only [hL _ x z hz, Finset.sum_mul, ← Finset.sum_add_distrib, mul_add, ← mul_assoc]
      _ = _ := by
        rw [hzero, zero_mul, zero_add, mul_comm _ (monDeriv s x z), mul_assoc]
        simp [factor, hw]

private theorem contract_disjoint {u : Forms m r h} (hu : DisjointBlocks u)
    (w : Fin r → Option (Fin h)) (I : Finset (Fin r)) (s : Finset (Fin m))
    (hsize : s.card + I.card ≤ D) (havoid : Avoids u I s) :
    Contracts D u w I s := by
  induction I using Finset.induction_on generalizing s with
  | empty =>
    refine ⟨LinearMap.proj ⟨s, by simpa using hsize⟩, fun x z _ => ?_⟩
    rw [Finset.prod_empty, mul_one]
    rfl
  | @insert i I hi ih =>
    rw [Finset.card_insert_of_notMem hi] at hsize
    refine contract_insert hu w hi ih s (by omega) ?_ ?_
    · exact fun j hj => havoid j (Finset.mem_insert_of_mem hj)
    exact fun b p hp => Or.inl (havoid i (Finset.mem_insert_self ..) b p hp)

/-- Each coordinate of the product vector times a kernel direction is a fixed
linear functional of the formal tangent vector. -/
private theorem block_contraction {u : Forms m r h} (hu : DisjointBlocks u)
    (hD : r + 1 ≤ D) (w : Fin r → Option (Fin h)) (p : Fin m) :
    ∃ L : Coeff m D →ₗ[F] F, ∀ x z, blockMap u z = 0 →
      L (tangent D x z) = z p * products u x w := by
  have hc : Contracts D u w Finset.univ {p} := by
    by_cases hp : ∃ i b, u i b p ≠ 0
    · -- Expand the only block that can use p first.
      obtain ⟨i, b, hib⟩ := hp
      let I := Finset.univ.erase i
      have hI : I.card + 1 = r := by
        simpa [I] using Finset.card_erase_add_one (Finset.mem_univ i)
      have hrest : Avoids u I {p} := by
        intro j hj c q hq
        obtain rfl := Finset.mem_singleton.mp hq
        exact (hu i j (Finset.mem_erase.mp hj).1.symm b c q).resolve_left hib
      rw [← Finset.insert_erase (Finset.mem_univ i)]
      refine contract_insert hu w (Finset.notMem_erase i _) (contract_disjoint hu w I)
        {p} ?_ hrest ?_
      · rw [Finset.card_singleton]
        change 1 + I.card + 1 ≤ D
        omega
      exact fun c q hq => Or.inr (by rw [Finset.mem_singleton.mp hq])
    · refine contract_disjoint hu w _ _ (by simpa [Nat.add_comm] using hD) ?_
      intro i _ b q hq
      rw [Finset.mem_singleton.mp hq]
      exact byContradiction fun hne => hp ⟨i, b, hne⟩
  obtain ⟨L, hL⟩ := hc
  refine ⟨L, fun x z hz => ?_⟩
  rw [hL x z hz, monDeriv_singleton]
  rfl

private def tangentMap (D : ℕ) (x : V m) : V m →ₗ[F] Coeff m D where
  toFun := tangent D x
  map_add' z y := by
    funext s
    simp only [tangent, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c z := by
    funext s
    simp only [tangent, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

private def directions (W : Submodule F (Coeff m D)) (x : V m) : Submodule F (V m) :=
  W.comap (tangentMap D x)

private def kernelDirections (u : Forms m r h) (W : Submodule F (Coeff m D)) (x : V m) :
    Submodule F (V m) :=
  directions W x ⊓ LinearMap.ker (blockMap u)

private theorem kernel_dimension {k : ℕ} {u : Forms m r h} (hforms : 100 * (r * h) ≤ k)
    (W : Submodule F (Coeff m D)) (x : V m)
    (hmark : k < 50 * Module.finrank F (directions W x)) :
    k ≤ 100 * Module.finrank F (kernelDirections u W x) := by
  have hrange : Module.finrank F (LinearMap.range (blockMap u)) ≤ r * h := by
    simpa only [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] using
      Submodule.finrank_le (LinearMap.range (blockMap u))
  have hnull := LinearMap.finrank_range_add_finrank_ker (blockMap u)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (directions W x)
    (LinearMap.ker (blockMap u))
  have hle := Submodule.finrank_le (directions W x ⊔ LinearMap.ker (blockMap u))
  unfold kernelDirections
  omega

private theorem contracted_sum_zero {ι : Type} [Fintype ι] {u : Forms m r h}
    (hu : DisjointBlocks u) (hD : r + 1 ≤ D) (X Z : ι → V m)
    (hker : ∀ i, blockMap u (Z i) = 0) (hsum : ∑ i, tangent D (X i) (Z i) = 0)
    (p : Fin m) : ∑ i, Z i p • products u (X i) = 0 := by
  funext w
  obtain ⟨L, hL⟩ := block_contraction hu hD w p
  have heq := congrArg L hsum
  rw [map_sum, map_zero] at heq
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  exact (Finset.sum_congr rfl fun i _ => (hL (X i) (Z i) (hker i)).symm).trans heq

/-- At independent product vectors the tangent images of the kernel directions
form a direct sum in W. -/
private theorem independent_directions {ι : Type} [Fintype ι] {u : Forms m r h}
    (hu : DisjointBlocks u) (hD : r + 1 ≤ D) (W : Submodule F (Coeff m D)) (X : ι → V m)
    (hind : LinearIndependent F (fun i => products u (X i))) :
    ∑ i, Module.finrank F (kernelDirections u W (X i)) ≤ Module.finrank F W := by
  let U := fun i => kernelDirections u W (X i)
  let T : (∀ i, U i) →ₗ[F] Coeff m D :=
    ∑ i, (tangentMap D (X i)).comp ((U i).subtype.comp (LinearMap.proj i))
  have hT (Z : ∀ i, U i) : T Z = ∑ i, tangent D (X i) (Z i) := by
    unfold T
    rw [LinearMap.sum_apply]
    rfl
  have hmem (Z : ∀ i, U i) : T Z ∈ W := by
    rw [hT]
    exact W.sum_mem fun i _ => (Z i).property.1
  have hinj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    refine LinearMap.ker_eq_bot'.mpr fun Z hZ => ?_
    rw [hT] at hZ
    have hker (i : ι) : blockMap u (Z i) = 0 := (Z i).property.2
    funext i
    apply Subtype.ext
    funext p
    exact Fintype.linearIndependent_iff.mp hind (fun j => (Z j).val p)
      (contracted_sum_zero hu hD X (fun j => Z j) hker hZ p) i
  have h := LinearMap.finrank_le_finrank_of_injective
    (f := T.codRestrict W hmem) (fun _ _ e => hinj (congrArg Subtype.val e))
  rw [Module.finrank_pi_fintype] at h
  exact h

variable {l k q : ℕ}

/-- Thinness bounds the number of positions with more than k/50 free directions. -/
private theorem marked_count {u : Forms m r h} (hforms : 100 * (r * h) ≤ k)
    (hu : DisjointBlocks u) (hD : r + 1 ≤ D) (X : Fin l → V m)
    (hthin : Thin k q (fun i => products u (X i)))
    (W : Submodule F (Coeff m D)) (hW : Module.finrank F W ≤ 4 * q)
    (I : Finset (Fin l)) (hmark : ∀ i ∈ I, k < 50 * Module.finrank F (directions W (X i))) :
    k * I.card ≤ 800 * q := by
  let v := fun i => products u (X i)
  obtain ⟨J, hsub, -, hspan, hind⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty F v) (Set.empty_subset (I : Set (Fin l)))
  have hdim : spanDim (v '' (I : Set (Fin l))) = Fintype.card J := by
    unfold spanDim
    rw [Submodule.span_eq_of_le _ hspan (Submodule.span_mono (Set.image_mono hsub)),
      Set.image_eq_range]
    exact finrank_span_eq_card hind
  have hrank : k * spanDim (v '' (I : Set (Fin l))) ≤ 400 * q := by
    rw [hdim]
    calc
      k * Fintype.card J = ∑ _ : J, k := by simp [mul_comm]
      _ ≤ ∑ j : J, 100 * Module.finrank F (kernelDirections u W (X j)) :=
        Finset.sum_le_sum fun j _ =>
          kernel_dimension hforms W (X j) (hmark j (hsub j.property))
      _ ≤ 400 * q := by
        rw [← Finset.mul_sum]
        have hsum := independent_directions hu hD W (fun j : J => X j) hind
        omega
  have hc : I.card ≤ 2 * spanDim (v '' (I : Set (Fin l))) := hthin I hrank
  calc
    k * I.card ≤ k * (2 * spanDim (v '' (I : Set (Fin l)))) := Nat.mul_le_mul_left k hc
    _ ≤ 800 * q := by rw [mul_left_comm]; omega

private theorem dimension_budget {a : ℕ} (hk : 20 ≤ k) (f : Fin (a * q) → ℕ)
    (hf : ∀ i, f i ≤ a / 100)
    (hcount : k * (Finset.univ.filter fun i => k < 50 * f i).card ≤ 800 * q) :
    ∑ i, f i ≤ k * (a * q) / 20 := by
  let I := Finset.univ.filter fun i => k < 50 * f i
  have hI : I.card ≤ 40 * q := by
    have h := (Nat.mul_le_mul_right I.card hk).trans hcount
    omega
  have hcost : 100 * (I.card * (a / 100)) ≤ 40 * (a * q) := by
    calc
      _ = (100 * (a / 100)) * I.card := by ac_rfl
      _ ≤ a * (40 * q) := Nat.mul_le_mul (Nat.mul_div_le a 100) hI
      _ = _ := mul_left_comm _ _ _
  have hsum : 50 * ∑ i, f i ≤ k * (a * q) + 50 * (I.card * (a / 100)) := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i, (k + if k < 50 * f i then 50 * (a / 100) else 0) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have := hf i
        split <;> omega
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
        change a * q * k + I.card * (50 * (a / 100)) = _
        rw [mul_comm _ k, mul_left_comm I.card]
  have := Nat.mul_le_mul_right (a * q) hk
  omega

private theorem card_directions (X : Fin l → V m) (W : Submodule F (Coeff m D)) :
    Nat.card {Z : Fin l → V m // ∀ i, tangent D (X i) (Z i) ∈ W} =
      2 ^ ∑ i, Module.finrank F (directions W (X i)) := by
  have e : {Z : Fin l → V m // ∀ i, tangent D (X i) (Z i) ∈ W} ≃
      (∀ i, directions W (X i)) :=
    Equiv.subtypePiEquivPi (p := fun i z => z ∈ directions W (X i))
  rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := F), Nat.card_zmod,
    Module.finrank_pi_fintype]

/-- For admissible initial rows, at most two to the power kl/20 direction lists
have all their derivatives in the prescribed space. -/
theorem direction_bound_twenty (d : ℕ) (hd : 2 ≤ d) (a k q : ℕ) (hk : 20 ≤ k)
    (X : Fin (a * q) → V (a / 100)) (hX : Admissible d k q X)
    (W : Submodule F (Coeff (a / 100) (d - 1))) (hW : Module.finrank F W ≤ 4 * q) :
    Nat.card {Z : Fin (a * q) → V (a / 100) //
      ∀ i, tangent (d - 1) (X i) (Z i) ∈ W} ≤ 2 ^ (k * (a * q) / 20) := by
  obtain ⟨h, u, hforms, hu, hthin⟩ := hX.2
  rw [card_directions]
  apply Nat.pow_le_pow_right (by decide)
  refine dimension_budget hk _ ?_ ?_
  · intro i
    simpa only [V, Module.finrank_pi, Fintype.card_fin] using
      Submodule.finrank_le (directions W (X i))
  exact marked_count hforms hu (by omega) X hthin W hW _ fun _ hi => (Finset.mem_filter.mp hi).2

/-- Lemma 3.4. An admissible list leaves few choices of direction. -/
theorem direction_bound : Statement.directionBound := fun d hd =>
  ⟨20, fun a k q hk _ _ => direction_bound_twenty d hd a k q hk⟩

end PolynomialSums
