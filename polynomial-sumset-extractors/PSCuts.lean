module

public import PSBlocks
import Mathlib.Algebra.Field.ZMod

/-! Rank growth under successive balanced cuts over the binary field. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {a h : ℕ}

private theorem three_quarters {s m : ℕ}
    (hs : s ^ 2 * 16 * 2 ^ 1 ≤ m ^ 2 * (16 + 2 ^ 1)) : 4 * s ≤ 3 * m := by
  apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
  rw [Nat.mul_pow, Nat.mul_pow]
  omega

/-- A binary linear form divides the set into two parts of size at least one quarter. -/
private theorem balanced_cut (hh : LinearHash) (v : V a → V h) (T : Finset (V a))
    (hf : ∀ z, (T.filter fun x => v x = z).card * 16 ≤ T.card) :
    ∃ (c : V h) (U W : Finset (V a)), U ⊆ T ∧ W ⊆ T ∧
      T.card ≤ 4 * U.card ∧ T.card ≤ 4 * W.card ∧
      (∀ x ∈ U, ∑ i, c i * v x i = 0) ∧ (∀ x ∈ W, ∑ i, c i * v x i = 1) := by
  obtain ⟨f, _, hhash⟩ := hh a h 1 16 T v Finset.univ (by decide) (by
    intro y
    simpa only [Finset.mem_univ, forall_const, ← funext_iff] using hf y)
  let g (x : V a) := blockValues f (v x) 0
  have hside (z : F) : 4 * (T.filter fun x => g x = z).card ≤ 3 * T.card := by
    have heq : (T.filter fun x => g x = z) =
        T.filter fun x => blockValues f (v x) = fun _ => z := by
      apply Finset.filter_congr
      intro x _
      constructor
      · intro hx
        funext i
        rw [Fin.eq_zero i]
        exact hx
      · exact fun hx => congrFun hx 0
    rw [heq]
    exact three_quarters (hhash _)
  have hbinary : ∀ z : F, (¬z = 0) ↔ z = 1 := by decide
  have hsum := Finset.card_filter_add_card_filter_not (s := T) fun x => g x = 0
  simp only [hbinary] at hsum
  have hzero := hside 0
  have hone := hside 1
  exact ⟨f 0, _, _, Finset.filter_subset (fun x => g x = 0) T,
    Finset.filter_subset (fun x => g x = 1) T, by omega, by omega,
    fun _ hx => (Finset.mem_filter.mp hx).2, fun _ hx => (Finset.mem_filter.mp hx).2⟩

variable {I J : Type}

/-- The kernel contains the span on the zero side. The image contains the span
of the lower-degree vectors on the one side. -/
private theorem rank_cut [Fintype I] (P : V a → I → F) (Q : V a → J → F)
    (L : (I → F) →ₗ[F] (J → F)) {T U W : Finset (V a)} (hu : U ⊆ T) (hw : W ⊆ T)
    (hzero : ∀ x ∈ U, L (P x) = 0) (hone : ∀ x ∈ W, L (P x) = Q x) :
    spanDim (P '' (U : Set (V a))) + spanDim (Q '' (W : Set (V a))) ≤
      spanDim (P '' (T : Set (V a))) := by
  let D := Submodule.span F (P '' (T : Set (V a)))
  let f := L.domRestrict D
  have hmem (x : V a) (hx : x ∈ T) : P x ∈ D := Submodule.subset_span ⟨x, hx, rfl⟩
  have hker : Submodule.span F (P '' (U : Set (V a))) ≤ f.ker.map D.subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨P x, hmem x (hu hx)⟩, LinearMap.mem_ker.mpr (hzero x hx), rfl⟩
  have hrange : Submodule.span F (Q '' (W : Set (V a))) ≤ f.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨P x, hmem x (hw hx)⟩, hone x hx⟩
  have hdim := Nat.add_le_add (Submodule.finrank_mono hker) (Submodule.finrank_mono hrange)
  rw [Submodule.finrank_map_subtype_eq, Nat.add_comm (Module.finrank F f.ker),
    f.finrank_range_add_finrank_ker] at hdim
  exact hdim

private theorem cut_map (v : V a → V h) (P : V a → I → F) (Q : V a → J → F)
    (pick : Fin h → J → I) (hp : ∀ x i j, P x (pick i j) = v x i * Q x j) (c : V h) :
    ∃ L : (I → F) →ₗ[F] (J → F), ∀ x, L (P x) = (∑ i, c i * v x i) • Q x := by
  refine ⟨LinearMap.pi fun j => ∑ i, c i • (LinearMap.proj (pick i j) : (I → F) →ₗ[F] F),
    ?_⟩
  intro x
  funext j
  simp only [LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, hp, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]

private theorem cut_factor_le (n m : ℕ) : 4 ^ (n + 1) ≤ 4 ^ (m + n + 1) :=
  Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (Nat.le_add_left _ _))

private theorem compose_size {s t u m n : ℕ} (hst : s ≤ 4 ^ m * t) (htu : t ≤ 4 ^ n * u) :
    s ≤ 4 ^ (n + m) * u := by
  rw [Nat.add_comm, Nat.pow_add, Nat.mul_assoc]
  exact hst.trans (Nat.mul_le_mul_left _ htu)

private theorem restrict_size {s t u m n : ℕ}
    (hs : s * 4 ^ (n + m + 1) ≤ t) (ht : t ≤ 4 ^ m * u) :
    s * 4 ^ (n + 1) ≤ u := by
  apply Nat.le_of_mul_le_mul_left (c := 4 ^ m) _ (Nat.pow_pos (by decide))
  rw [Nat.mul_left_comm, ← Nat.pow_add, ← Nat.add_assoc, Nat.add_comm m n]
  exact hs.trans ht

private theorem restrict_fibers {m n : ℕ} {v : V a → V h} {T U : Finset (V a)}
    (hf : ∀ z, (T.filter fun x => v x = z).card * 4 ^ (n + m + 1) ≤ T.card)
    (hu : U ⊆ T) (hs : T.card ≤ 4 ^ m * U.card) :
    ∀ z, (U.filter fun x => v x = z).card * 4 ^ (n + 1) ≤ U.card := by
  intro z
  have hle := Finset.card_le_card (Finset.filter_subset_filter (fun x => v x = z) hu)
  exact (Nat.mul_le_mul_right _ hle).trans (restrict_size (hf z) hs)

/-- Each successive cut retains all coordinates on the zero side and contributes
the rank of the smaller family on the one side. -/
private theorem repeated_cuts [Fintype I] (hh : LinearHash) (v : V a → V h)
    (P : V a → I → F) (Q : V a → J → F) (pick : Fin h → J → I)
    (hp : ∀ x i j, P x (pick i j) = v x i * Q x j)
    (n b : ℕ) (T : Finset (V a))
    (hf : ∀ z, (T.filter fun x => v x = z).card * 4 ^ (n + 1) ≤ T.card)
    (hsmall : ∀ U ⊆ T, T.card ≤ 4 ^ n * U.card → b ≤ spanDim (Q '' (U : Set (V a)))) :
    n * b ≤ spanDim (P '' (T : Set (V a))) := by
  induction n generalizing T with
  | zero => simp
  | succ n ih =>
    obtain ⟨c, U, W, hu, hw, hsu, hsw, hzero, hone⟩ := balanced_cut hh v T fun z =>
      (Nat.mul_le_mul_left _ (cut_factor_le 1 n)).trans (hf z)
    obtain ⟨L, hL⟩ := cut_map v P Q pick hp c
    have huL (x) (hx : x ∈ U) : L (P x) = 0 := by rw [hL, hzero x hx, zero_smul]
    have hwL (x) (hx : x ∈ W) : L (P x) = Q x := by rw [hL, hone x hx, one_smul]
    rw [Nat.succ_mul]
    refine le_trans (Nat.add_le_add ?_ ?_) (rank_cut P Q L hu hw huL hwL)
    · apply ih U (restrict_fibers (m := 1) hf hu hsu)
      intro A ha hsa
      exact hsmall A (ha.trans hu) (compose_size (m := 1) hsu hsa)
    · exact hsmall W hw (hsw.trans (Nat.mul_le_mul_right W.card (cut_factor_le 0 n)))

private theorem quarter_power (m : ℕ) : 2 ^ (2 * m + 2) = 4 ^ (m + 1) :=
  Nat.pow_mul 2 2 (m + 1)

private theorem products_cons {r : ℕ} (u : Forms a (r + 1) h) (x : V a) (i : Fin h)
    (w : Fin r → Option (Fin h)) :
    products u x (Fin.cons (some i) w) =
      blockValues (u 0) x i * products (fun k : Fin r => u k.succ) x w := by
  rw [products, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, blockValues, products]

/-- Cutting successively with each of the `r` blocks gives rank at least `n ^ r`. -/
theorem block_cuts (hh : LinearHash) : BlockCuts := by
  intro a r h n u T hT hf
  simp only [quarter_power] at hf
  induction r generalizing T with
  | zero =>
    obtain ⟨x, hx⟩ := hT
    rw [Nat.pow_zero]
    apply Submodule.one_le_finrank_iff.mpr
    intro hbot
    have hx' : products u x ∈ Submodule.span F (products u '' (T : Set (V a))) :=
      Submodule.subset_span ⟨x, hx, rfl⟩
    rw [hbot, Submodule.mem_bot] at hx'
    have hval := congrFun hx' (fun _ => none)
    simp [products] at hval
  | succ r ih =>
    rw [Nat.succ_mul] at hf
    rw [Nat.pow_succ']
    refine repeated_cuts hh (blockValues (u 0)) (products u)
      (products (fun k : Fin r => u k.succ)) (fun i w => Fin.cons (some i) w)
      (products_cons u) n (n ^ r) T ?_ ?_
    · intro z
      exact (Nat.mul_le_mul_left _ (cut_factor_le n (r * n))).trans (hf 0 z)
    · intro U hu hs
      have hne := Nat.pos_of_mul_pos_left ((Finset.card_pos.mpr hT).trans_le hs)
      apply ih _ U (Finset.card_pos.mp hne)
      intro i
      exact restrict_fibers (hf i.succ) hu hs

private def insertVar {e : ℕ} (i : Fin a) (s : Term a e) : Term a (e + 1) :=
  ⟨insert i s.val, (Finset.card_insert_le i s.val).trans (Nat.succ_le_succ s.property)⟩

private theorem values_insert {e : ℕ} (x : V a) (i : Fin a) (s : Term a e) :
    values (e + 1) x (insertVar i s) = x i * values e x s := by
  change (∏ t ∈ insert i s.val, x t) = x i * ∏ t ∈ s.val, x t
  by_cases hi : i ∈ s.val
  · have hbinary : ∀ z : F, z * z = z := by decide
    rw [Finset.insert_eq_of_mem hi, ← Finset.mul_prod_erase s.val x hi, ← mul_assoc, hbinary]
  · exact Finset.prod_insert hi

/-- Each extra degree multiplies the uniform lower bound for the rank by `n`. -/
theorem evaluation_cuts (hh : LinearHash) : EvaluationCuts := by
  intro a e j n b T hsize hsmall
  rw [quarter_power] at hsize
  simp only [Nat.pow_mul 2 2] at hsmall
  induction j generalizing T with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul, Nat.add_zero]
    exact hsmall T (Finset.Subset.refl T) (by simp)
  | succ j ih =>
    rw [Nat.succ_mul] at hsize hsmall
    rw [Nat.pow_succ', Nat.mul_assoc]
    refine repeated_cuts hh id (values (e + j + 1)) (values (e + j))
      insertVar values_insert n (n ^ j * b) T ?_ ?_
    · intro z
      have hf : (T.filter fun x => x = z).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro x hx y hy
        exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
      simpa only [id_eq, Nat.one_mul] using
        Nat.mul_le_mul hf ((cut_factor_le n (j * n)).trans hsize)
    · intro U hu hs
      apply ih U
      · simpa only [Nat.one_mul] using
          restrict_size (s := 1) (n := j * n) (by simpa only [Nat.one_mul] using hsize) hs
      · intro W hw hsw
        exact hsmall W (hw.trans hu) (compose_size hs hsw)

end PolynomialSums
