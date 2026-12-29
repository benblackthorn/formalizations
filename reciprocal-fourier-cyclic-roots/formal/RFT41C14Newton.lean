module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import RFT41C14SixSplitLift
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

/- No root in characteristic seven is used. -/
noncomputable section
namespace RF.T41.Fourteen.Newton

/-- One integer cyclic coefficient vector witnesses both sides. -/
@[expose] def Linked (ψ z : ℂ) (m : I) : Prop :=
  ∃ c : I → ℤ, spec ψ c 1 = z ∧ (∑ j : I, (c j : I)) = m

variable {ψ : ℂ}

theorem shadow_zero (hp : IsPrimitiveRoot ψ 7) {z : ℂ} {m : I}
    (h : Linked ψ z m) (hz : z = 0) : m = 0 := by
  obtain ⟨c,hc,hm⟩ := h
  have hs := spec_one_augmentation ψ hp c (hc.trans hz)
  have h7 : ((7 : ℤ) : I) = 0 := by
    simpa using ZMod.natCast_self 7
  rw [← hm, ← Int.cast_sum, hs, Int.cast_mul, h7, zero_mul]

theorem lift_nonzero (hp : IsPrimitiveRoot ψ 7) {z : ℂ} {m : I}
    (h : Linked ψ z m) (hm : m ≠ 0) : z ≠ 0 :=
  fun hz => hm (shadow_zero hp h hz)

private theorem monomial (ψ : ℂ) (a : ℤ) (k : I) :
    Linked ψ ((a : ℂ) * wave ψ k) (a : I) := by
  refine ⟨fun j => if j = k then a else 0,?_,?_⟩
  · simp [spec, ite_mul]
  · simp

theorem int_link (ψ : ℂ) (a : ℤ) : Linked ψ (a : ℂ) (a : I) := by
  simpa [wave] using monomial ψ a 0

theorem wave_link (ψ : ℂ) (k : I) : Linked ψ (wave ψ k) 1 := by
  simpa using monomial ψ 1 k

theorem add_link {z w : ℂ} {a b : I} (h : Linked ψ z a) (g : Linked ψ w b) :
    Linked ψ (z+w) (a+b) := by
  obtain ⟨c,rfl,rfl⟩ := h
  obtain ⟨d,rfl,rfl⟩ := g
  refine ⟨fun k => c k+d k,?_,?_⟩
  · simp only [spec, Int.cast_add, add_mul, Finset.sum_add_distrib]
  · simp only [Int.cast_add, Finset.sum_add_distrib]

private def conv (c d : I → ℤ) (k : I) : ℤ :=
  ∑ i : I, ∑ j : I, if k = i+j then c i * d j else 0

private theorem conv_sum {R : Type*} [CommRing R] (c d : I → ℤ)
    (f : I → R) (join : ∀ i j, f (i+j) = f i * f j) :
    (∑ k : I, (conv c d k : R) * f k) =
      (∑ i : I, (c i : R) * f i) * (∑ j : I, (d j : R) * f j) := by
  simp only [conv, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [Finset.sum_eq_single (i+j)]
  · rw [ite_eq_left rfl, Int.cast_mul, join]
    ring
  · intro k _ hk
    rw [ite_eq_right hk, Int.cast_zero, zero_mul]
  · simp

theorem JOne.join (hp : IsPrimitiveRoot ψ 7) (i j : I) :
    wave ψ (i+j) = wave ψ i * wave ψ j := by
  have h := power_key ψ hp.pow_eq_one 1 (i.val+j.val)
  have back : ∀ k : I, (k.val : I) = k := by decide
  have w : wave ψ 1 = ψ := by unfold wave; rw [show (1 : I).val = 1 by decide,pow_one]
  rw [Nat.cast_add, back i, back j, mul_one, w, pow_add] at h
  exact h

theorem mul_link (hp : IsPrimitiveRoot ψ 7) {z w : ℂ} {a b : I}
    (h : Linked ψ z a) (g : Linked ψ w b) : Linked ψ (z*w) (a*b) := by
  obtain ⟨c,rfl,rfl⟩ := h
  obtain ⟨d,rfl,rfl⟩ := g
  refine ⟨conv c d,?_,?_⟩
  · simp only [spec, mul_one]
    exact conv_sum c d (wave ψ) (JOne.join hp)
  · simpa only [mul_one] using conv_sum c d (fun _ => (1 : I)) (by intros; rw [one_mul])

private theorem sum_link {α : Type} (f : α → ℂ) (g : α → I)
    (h : ∀ i, Linked ψ (f i) (g i)) (S : Finset α) :
    Linked ψ (∑ i ∈ S, f i) (∑ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using int_link ψ 0
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact add_link (h i) ih

private theorem prod_link (hp : IsPrimitiveRoot ψ 7) {α : Type}
    (f : α → ℂ) (g : α → I) (h : ∀ i, Linked ψ (f i) (g i)) (S : Finset α) :
    Linked ψ (∏ i ∈ S, f i) (∏ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using int_link ψ 1
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mul_link hp (h i) ih

/-- The signed permutation is shared, including for an empty matrix. -/
theorem det_link (hp : IsPrimitiveRoot ψ 7) {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (B : Matrix ι ι I)
    (h : ∀ i j, Linked ψ (A i j) (B i j)) : Linked ψ A.det B.det := by
  rw [Matrix.det_apply, Matrix.det_apply]
  refine sum_link (fun σ : Equiv.Perm ι => (Equiv.Perm.sign σ : ℤ) • ∏ i : ι, A (σ i) i)
    (fun σ : Equiv.Perm ι => (Equiv.Perm.sign σ : ℤ) • ∏ i : ι, B (σ i) i) ?_ Finset.univ
  intro σ
  rw [zsmul_eq_mul, zsmul_eq_mul]
  refine mul_link hp (int_link ψ (Equiv.Perm.sign σ : ℤ)) ?_
  exact prod_link hp (fun i => A (σ i) i) (fun i => B (σ i) i)
    (fun i => h (σ i) i) Finset.univ

/-- D z t i is the coefficient of the i-th Newton polynomial for X^t.
No division by a difference of nodes, either complex or modular. -/
@[expose] def D (z : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0, 0 => 1
  | 0, _+1 => 0
  | t+1, 0 => z 0 * D z t 0
  | t+1, i+1 => D z t i + z (i+1) * D z t (i+1)

/-- Newton basis polynomial built by adjoining one node at each step. -/
@[expose] def N (z : ℕ → ℂ) (X : ℂ) : ℕ → ℂ
  | 0 => 1
  | i+1 => N z X i * (X-z i)

theorem binomial_link (hp : IsPrimitiveRoot ψ 7) (x : ℕ → I) (t i : ℕ) :
    Linked ψ (D (fun a => wave ψ (x a)) t i) (t.choose i : I) := by
  induction t generalizing i with
  | zero =>
    cases i with
    | zero => simpa [D] using int_link ψ 1
    | succ i => simpa [D] using int_link ψ 0
  | succ t ih =>
    cases i with
    | zero =>
      simpa only [D,Nat.choose_zero_right,Nat.cast_one,one_mul] using
        mul_link hp (wave_link ψ (x 0)) (ih 0)
    | succ i =>
      simpa only [D,Nat.choose_succ_succ,Nat.cast_add,one_mul] using
        add_link (ih i) (mul_link hp (wave_link ψ (x (i+1))) (ih (i+1)))

private theorem step (z : ℕ → ℂ) (X : ℂ) (t m : ℕ) :
    (∑ i ∈ Finset.range (m+1), D z (t+1) i * N z X i) + D z t m * N z X (m+1) =
       X * (∑ i ∈ Finset.range (m+1), D z t i * N z X i) := by
  induction m with
  | zero => simp [D,N]; ring
  | succ m ih =>
    rw [Finset.sum_range_succ _ (m+1), Finset.sum_range_succ _ (m+1)]
    calc
      _ = ((∑ i ∈ Finset.range (m+1), D z (t+1) i * N z X i) +
            D z t m * N z X (m+1)) + X * (D z t (m+1) * N z X (m+1)) := by
        rw [show D z (t+1) (m+1) = D z t m + z (m+1) * D z t (m+1) by rfl,
            show N z X (m+1+1) = N z X (m+1) * (X-z (m+1)) by rfl]
        ring
      _ = _ := by rw [ih]; ring

/-- Exact reconstruction of the unnormalized row from earlier
normalized rows of its own layer only; duplicates are allowed here. -/
theorem reconstruct (z : ℕ → ℂ) (m t : ℕ) :
    (∑ i ∈ Finset.range (m+1), D z t i * N z (z m) i) = z m ^ t := by
  induction t with
  | zero =>
    rw [Finset.sum_eq_single 0]
    · simp [D,N]
    · intro i _ hi
      cases i with
      | zero => exact (hi rfl).elim
      | succ i => simp [D]
    · simp
  | succ t ih =>
    have h := step z (z m) t m
    rw [show N z (z m) (m+1) = N z (z m) m * (z m-z m) by rfl,
        sub_self, mul_zero, mul_zero, add_zero, ih, mul_comm (z m) (z m ^ t)] at h
    rw [pow_succ]
    exact h

theorem diagonal_ne (z : ℕ → ℂ) (X : ℂ) (m : ℕ)
    (sep : ∀ i < m, X ≠ z i) : N z X m ≠ 0 := by
  induction m with
  | zero => rw [N]; exact one_ne_zero
  | succ m ih =>
    rw [N]
    exact mul_ne_zero (ih (fun i hi => sep i (Nat.lt_succ_of_lt hi)))
      (sub_ne_zero.mpr (sep m (Nat.lt_succ_self m)))

theorem wave_diagonal_ne (hp : IsPrimitiveRoot ψ 7) (x : ℕ → I) (m : ℕ)
    (sep : ∀ i < m, x m ≠ x i) :
    N (fun i => wave ψ (x i)) (wave ψ (x m)) m ≠ 0 := by
  refine diagonal_ne _ _ _ ?_
  intro i hi eq
  apply sep i hi
  exact ZMod.val_injective 7 (hp.pow_inj (ZMod.val_lt (x m)) (ZMod.val_lt (x i)) eq)

/-- Original order-14 bit sign, with the index product still in ℕ. -/
@[expose] def crtSign (a b : ZMod 14) : ℤ := (-1 : ℤ)^((a.val*b.val)%2)

theorem sign_same {a d : ZMod 14} (h : a.val%2 = d.val%2) (b : ZMod 14) :
    crtSign a b = crtSign d b := by
  unfold crtSign
  rw [Nat.mul_mod a.val b.val 2, Nat.mul_mod d.val b.val 2, h]

theorem entry14 {q : ℂ} (hq : IsPrimitiveRoot q 14) (a b : ZMod 14) :
    q^(a.val*b.val) =
      (crtSign a b : ℂ) * wave (-q) ((a.val : I)*(b.val : I)) := by
  have h7 := seven_root hq
  have h := power_key (-q) h7.pow_eq_one 1 (a.val*b.val)
  have hw : wave (-q) 1 = -q := by unfold wave; rw [show (1 : I).val = 1 by decide,pow_one]
  rw [Nat.cast_mul, mul_one, hw] at h
  have s (k : ℕ) : (-1 : ℂ)^(k%2) = (-1 : ℂ)^k := by
    calc
      _ = (-1 : ℂ)^(k%2 + 2*(k/2)) := by
        rw [pow_add, pow_mul, neg_sq, one_pow, one_pow, mul_one]
      _ = _ := by rw [Nat.mod_add_div]
  unfold crtSign
  rw [h, Int.cast_pow, Int.cast_neg, Int.cast_one, s, ← mul_pow, neg_one_mul, neg_neg]

theorem reconstruct_signed (hp : IsPrimitiveRoot ψ 7) (x : ℕ → I)
    (m : ℕ) (t : I) (σ : ℤ) :
    (∑ i ∈ Finset.range (m+1),
        ((σ : ℂ) * D (fun a => wave ψ (x a)) t.val i) *
          N (fun a => wave ψ (x a)) (wave ψ (x m)) i) =
      (σ : ℂ) * wave ψ (x m * t) := by
  have h := power_key ψ hp.pow_eq_one (x m) t.val
  have back : ∀ j : I, (j.val : I) = j := by decide
  rw [back, mul_comm t] at h
  simp only [mul_assoc]
  rw [← Finset.mul_sum, reconstruct, h]

private theorem triangular_zero (z g : ℕ → ℂ) (r : ℕ)
    (diag : ∀ m < r, N z (z m) m ≠ 0)
    (zero : ∀ m < r, (∑ i ∈ Finset.range (m+1), g i * N z (z m) i) = 0) :
    ∀ i < r, g i = 0 := by
  suffices sub : ∀ l, l ≤ r → ∀ i < l, g i = 0 from sub r le_rfl
  intro l
  induction l with
  | zero => intro _ i hi; omega
  | succ l ih =>
    intro hl i hi
    have prev := ih (by omega)
    by_cases h : i < l
    · exact prev i h
    have eq : i = l := by omega
    subst i
    have lt : l < r := by omega
    have e := zero l lt
    rw [Finset.sum_range_succ] at e
    have s : (∑ k ∈ Finset.range l, g k * N z (z l) k) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro k hk
      rw [prev k (Finset.mem_range.mp hk), zero_mul]
    rw [s, zero_add] at e
    exact (mul_eq_zero.mp e).resolve_right (diag l lt)

/-- A right-kernel relation on one original time parity layer descends
to every normalized row. The signs are arbitrary per column but FIXED
along that layer, as in sign_same. No full-rank premise is needed. -/
theorem normalize_layer {α : Type} [Fintype α] (hp : IsPrimitiveRoot ψ 7)
    (x : ℕ → I) (r : ℕ) (t : α → I) (σ : α → ℤ) (v : α → ℂ)
    (sep : ∀ m < r, ∀ i < m, x m ≠ x i)
    (van : ∀ m < r, (∑ j : α, (σ j : ℂ) * wave ψ (x m * t j) * v j) = 0) :
    ∀ i < r, (∑ j : α, (σ j : ℂ) * D (fun a => wave ψ (x a)) (t j).val i * v j) = 0 := by
  let z := fun a => wave ψ (x a)
  let g := fun i => ∑ j : α, (σ j : ℂ) * D z (t j).val i * v j
  refine triangular_zero z g r (fun m hm => wave_diagonal_ne hp x m (sep m hm)) ?_
  intro m hm
  rw [← van m hm]
  dsimp only [g]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [← reconstruct_signed hp x m (t j) (σ j), Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i _
  dsimp only [z]
  ring

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The stream x i lists the time layer of row i; k i is its
ordinal there. The caller may use σ i j=(-1)^(εᵢηⱼ). -/
def normalized (ψ : ℂ) (x : ι → ℕ → I) (k : ι → ℕ) (t : ι → I)
    (σ : ι → ι → ℤ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => (σ i j : ℂ) * D (fun a => wave ψ (x i a)) (t j).val (k i)

/-- Signed binomial coefficient matrix modulo seven. -/
@[expose] def binomialRows (k : ι → ℕ) (t : ι → I) (σ : ι → ι → ℤ) : Matrix ι ι I :=
  Matrix.of fun i j => (σ i j : I) * ((t j).val.choose (k i) : I)

/-- A common integral cyclic coefficient vector for the two signed
determinants, including the sign of every Leibniz term. -/
theorem signed_det (hp : IsPrimitiveRoot ψ 7) (x : ι → ℕ → I) (k : ι → ℕ)
    (t : ι → I) (σ : ι → ι → ℤ) :
    Linked ψ (normalized ψ x k t σ).det (binomialRows k t σ).det := by
  refine det_link hp _ _ ?_
  intro i j
  exact mul_link hp (int_link ψ (σ i j)) (binomial_link hp (x i) (t j).val (k i))

theorem signed_det_ne (hp : IsPrimitiveRoot ψ 7) (x : ι → ℕ → I) (k : ι → ℕ)
    (t : ι → I) (σ : ι → ι → ℤ) (hn : (binomialRows k t σ).det ≠ 0) :
    (normalized ψ x k t σ).det ≠ 0 :=
  lift_nonzero hp (signed_det hp x k t σ) hn

/-- Ordered original square, on the untouched CRT labels. -/
@[expose] def raw (q : ℂ) (a b : ι → ZMod 14) : Matrix ι ι ℂ :=
  Matrix.of fun i j => q^((a i).val * (b j).val)

/-- Parity of the representative modulo fourteen. -/
@[expose] def bit (u : ZMod 14) : Bool := decide (u.val % 2 = 1)
/-- Reduction of the position to its residue modulo seven. -/
@[expose] def key (u : ZMod 14) : I := u.val
/-- Sequence of residues read from the selected order of labels. -/
@[expose] def stream (a : ι → ZMod 14) (s : ι → ℕ → ι) (i : ι) (n : ℕ) : I :=
  key (a (s i n))

theorem bit_eq : ∀ u v : ZMod 14, bit u = bit v → u.val % 2 = v.val % 2 := by
  decide

theorem crt_ext : ∀ u v : ZMod 14, bit u = bit v → key u = key v → u = v := by
  decide

/-- Only entries through the requested position are constrained.
Their actual row labels all lie on the same time parity. -/
structure Prefix (a : ι → ZMod 14) (s : ι → ℕ → ι) (k : ι → ℕ) : Prop where
  here : ∀ i, s i (k i) = i
  same : ∀ i m, m < k i + 1 → bit (a (s i m)) = bit (a i)
  sep : ∀ i m, m < k i + 1 → ∀ l < m, stream a s i m ≠ stream a s i l

/-- Binomial rows signed by the two parity components. -/
@[expose] def signedRows (a b : ι → ZMod 14) (k : ι → ℕ) : Matrix ι ι I :=
  binomialRows k (fun j => key (b j)) (fun i j => crtSign (a i) (b j))

/-- Normalized Newton rows over the complex numbers with parity signs. -/
def complexRows (q : ℂ) (a b : ι → ZMod 14) (s : ι → ℕ → ι) (k : ι → ℕ) :
    Matrix ι ι ℂ :=
  normalized (-q) (stream a s) k (fun j => key (b j))
    (fun i j => crtSign (a i) (b j))

omit [DecidableEq ι] in
theorem kernel_le {q : ℂ} (hq : IsPrimitiveRoot q 14) (a b : ι → ZMod 14)
    (s : ι → ℕ → ι) (k : ι → ℕ) (ha : Prefix a s k) :
    LinearMap.ker (raw q a b).mulVecLin ≤ LinearMap.ker (complexRows q a b s k).mulVecLin := by
  intro v hv
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
  funext i
  have h := normalize_layer (seven_root hq) (stream a s i) (k i + 1)
    (fun j => key (b j)) (fun j => crtSign (a i) (b j)) v (ha.sep i)
  refine h ?_ (k i) (Nat.lt_succ_self _)
  intro m hm
  calc
    _ = ∑ j : ι, q^((a (s i m)).val * (b j).val) * v j := by
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [entry14 hq, sign_same (bit_eq _ _ (ha.same i m hm))]
      rfl
    _ = 0 := congrFun hv (s i m)

omit [DecidableEq ι] in
private theorem rank_null (M : Matrix ι ι ℂ) :
    M.rank + Module.finrank ℂ (LinearMap.ker M.mulVecLin) = Fintype.card ι := by
  have hr := M.finrank_range_mulVecLin.symm
  rw [hr, LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi]

/-- Conditional rank step. No rank at a split place is required. -/
theorem raw_rank_of_shadow {q : ℂ} (hq : IsPrimitiveRoot q 14) (a b : ι → ZMod 14)
    (s : ι → ℕ → ι) (k : ι → ℕ) (ha : Prefix a s k)
    (hn : (signedRows a b k).det ≠ 0) : (raw q a b).rank = Fintype.card ι := by
  have hl : (complexRows q a b s k).det ≠ 0 :=
    signed_det_ne (seven_root hq) (stream a s) k (fun j => key (b j))
      (fun i j => crtSign (a i) (b j)) hn
  have h := Submodule.finrank_mono (kernel_le hq a b s k ha)
  have e := rank_null (complexRows q a b s k)
  rw [Matrix.rank_of_det_ne_zero hl] at e
  have d := rank_null (raw q a b)
  omega

end RF.T41.Fourteen.Newton
