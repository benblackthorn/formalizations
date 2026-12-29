module

public import RFT41CyclicKernelExchange
public import RFT41C14Newton
public import RFT41C14PrimeSeven
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Field.ZMod

public section

/- Depends on the coefficient-enabled Newton branch. No mass, boundary or historical arithmetic
input. The residue field here is F₇, NOT a split place. -/
noncomputable section

namespace RF.T41.Fourteen.Newton

/-- Multiplication by the variable in the binomial basis, first over ℕ.
No division by (i+1), or by a factorial, is used in either field. -/
private theorem choose_product (n i : ℕ) :
    n * n.choose i = i * n.choose i + (i+1) * n.choose (i+1) := by
  induction n generalizing i with
  | zero => cases i <;> simp
  | succ n ih =>
    cases i with
    | zero =>
      have h := ih 0
      rw [Nat.choose_zero_right] at h
      change n * 1 = 0 * 1 + (0+1) * n.choose (Nat.succ 0) at h
      rw [Nat.choose_zero_right, Nat.choose_succ_succ n 0, Nat.choose_zero_right]
      omega
    | succ i =>
      rw [Nat.choose_succ_succ n i, Nat.choose_succ_succ n (i+1)]
      nlinarith only [ih i, ih (i+1)]

/-- Binomial coefficient of the residue representative at the indicated index. -/
@[expose] def bin (t : I) (i : ℕ) : I := t.val.choose i

private theorem multiply_bin (t : I) (i : ℕ) :
    t * bin t i = (i : I) * bin t i + ((i : I)+1) * bin t (i+1) := by
  have h := congrArg (fun x : ℕ => (x : I)) (choose_product t.val i)
  have back : ∀ u : I, (u.val : I) = u := by decide
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, back] at h
  exact h

variable {ι : Type} [DecidableEq ι]

/-- Weighted binomial moment over the selected subset. -/
@[expose] def moment (t : ι → I) (S : Finset ι) (v : ι → I) (i : ℕ) : I :=
  ∑ j ∈ S, bin (t j) i * v j

/-- First |S| moments on a single layer, including the empty layer.
The largest possible row ordinal is six. -/
theorem erasure (t : ι → I) (S : Finset ι) (cap : S.card ≤ 7)
    (sep : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → t j ≠ t k)
    (v : ι → I) (van : ∀ i < S.card, moment t S v i = 0) :
    ∀ j ∈ S, v j = 0 := by
  revert cap sep v
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    intro cap sep v van
    rw [Finset.card_insert_of_notMem ha] at cap van
    let w := fun j => (t j - t a) * v j
    have cut : ∀ i < S.card, moment t S w i = 0 := by
      intro i hi
      calc
        _ = moment t (insert a S) w i := by
          unfold moment
          rw [Finset.sum_insert ha]
          simp only [w, sub_self, zero_mul, mul_zero, zero_add]
        _ = ((i : I) - t a) * moment t (insert a S) v i +
            ((i : I) + 1) * moment t (insert a S) v (i+1) := by
          unfold moment
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl ?_
          intro j _
          dsimp only [w]
          calc
            _ = (t j * bin (t j) i - t a * bin (t j) i) * v j := by ring
            _ = _ := by rw [multiply_bin (t j) i]; ring
        _ = 0 := by rw [van i (by omega), van (i+1) (by omega), mul_zero, mul_zero, zero_add]
    have tail := ih (by omega) (fun j hj k hk hjk =>
      sep j (Finset.mem_insert.mpr (.inr hj)) k (Finset.mem_insert.mpr (.inr hk)) hjk) w cut
    have rest : ∀ j ∈ S, v j = 0 := by
      intro j hj
      have ne := sep j (Finset.mem_insert.mpr (.inr hj)) a (Finset.mem_insert_self a S)
        (fun e => ha (e ▸ hj))
      exact (mul_eq_zero.mp (tail j hj)).resolve_left (sub_ne_zero.mpr ne)
    have e := van 0 (by omega)
    have z : (∑ j ∈ S, bin (t j) 0 * v j) = 0 := by
      exact Finset.sum_eq_zero (fun j hj => by rw [rest j hj, mul_zero])
    unfold moment at e
    rw [Finset.sum_insert ha, z, add_zero] at e
    intro j hj
    rcases Finset.mem_insert.mp hj with h | h
    · subst j
      simpa [bin] using e
    · exact rest j h

/-- Negative sign exactly when both bits are set. -/
def chi (e f : Bool) : I := if e && f then -1 else 1

private theorem sign_mod (u v : ZMod 14) :
    (crtSign u v : I) = chi (bit u) (bit v) := by
  unfold crtSign
  rw [Nat.mul_mod u.val v.val 2]
  have hu : u.val%2=0 ∨ u.val%2=1 := by omega
  have hv : v.val%2=0 ∨ v.val%2=1 := by omega
  rcases hu with hu|hu <;> rcases hv with hv|hv <;> simp [chi, bit, hu, hv]

private theorem chi_ne (e f : Bool) : chi e f ≠ 0 := by
  cases e <;> cases f <;> simp [chi]

private theorem short_zero (e f : Bool) (u v : I)
    (h : chi e f * u + chi e (!f) * v = 0)
    (h' : chi (!e) f * u + chi (!e) (!f) * v = 0) : v = 0 := by
  have E : chi e (!f) * (chi e f * u + chi e (!f) * v) +
      chi (!e) (!f) * (chi (!e) f * u + chi (!e) (!f) * v) = 2*v := by
    cases e <;> cases f <;> simp [chi] <;> ring
  rw [h, h', mul_zero, mul_zero, zero_add] at E
  exact (mul_eq_zero.mp E.symm).resolve_left (by decide : (2 : I) ≠ 0)

variable [Fintype ι]

/-- Actual ordered square sublists. a,b are the two injective lists of
original labels. C,D are the long/short column slots. The ordinal k
covers precisely the corresponding row lengths on the stated bits.
Either physical bit may be the long bit, independently on each side. -/
structure SortedLists (a b : ι → ZMod 14) (k : ι → ℕ)
    (C D : Finset ι) (e f : Bool) : Prop where
  rowInj : Function.Injective a
  colInj : Function.Injective b
  disjoint : Disjoint C D
  cover : C ∪ D = Finset.univ
  sorted : D.card ≤ C.card
  cap : C.card ≤ 7
  longBit : ∀ j ∈ C, bit (b j) = f
  shortBit : ∀ j ∈ D, bit (b j) = !f
  longAt : ∀ i < C.card, ∃ j, bit (a j) = e ∧ k j = i
  shortAt : ∀ i < D.card, ∃ j, bit (a j) = !e ∧ k j = i
  bound : ∀ j, k j < (if bit (a j) = e then C.card else D.card)

variable {a b : ι → ZMod 14} {k : ι → ℕ} {C D : Finset ι} {e f : Bool}

omit [DecidableEq ι] [Fintype ι] in
private theorem keys_distinct (inj : Function.Injective b) (S : Finset ι)
    (g : Bool) (same : ∀ j ∈ S, bit (b j) = g) :
    ∀ j ∈ S, ∀ l ∈ S, j ≠ l → key (b j) ≠ key (b l) := by
  intro j hj l hl ne H
  exact ne (inj (crt_ext _ _ ((same j hj).trans (same l hl).symm) H))

omit [DecidableEq ι] [Fintype ι] in
private theorem factor_row (a b : ι → ZMod 14) (k : ι → ℕ) (j : ι)
    (v : ι → I) (S : Finset ι) (g : Bool) (same : ∀ l ∈ S, bit (b l) = g) :
    (∑ l ∈ S, signedRows a b k j l * v l) =
      chi (bit (a j)) g * moment (fun l => key (b l)) S v (k j) := by
  unfold moment
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro l hl
  change (crtSign (a j) (b l) : I) * bin (key (b l)) (k j) * v l = _
  rw [sign_mod, same l hl, mul_assoc]

/-- Both parity equations isolate the short-layer moments. Once that
layer vanishes the long-layer equations suffice on their own. -/
theorem signed_kernel (h : SortedLists a b k C D e f) (v : ι → I)
    (van : ∀ i, (∑ j : ι, signedRows a b k i j * v j) = 0) : v = 0 := by
  let t := fun j => key (b j)
  have row (i : ι) : chi (bit (a i)) f * moment t C v (k i) +
      chi (bit (a i)) (!f) * moment t D v (k i) = 0 := by
    have hv := van i
    rw [← h.cover, Finset.sum_union h.disjoint, factor_row a b k i v C f h.longBit,
        factor_row a b k i v D (!f) h.shortBit] at hv
    exact hv
  have short : ∀ j ∈ D, v j = 0 := by
    refine erasure t D (h.sorted.trans h.cap)
      (keys_distinct h.colInj D (!f) h.shortBit) v ?_
    intro i hi
    obtain ⟨l,bl,kl⟩ := h.longAt i (lt_of_lt_of_le hi h.sorted)
    obtain ⟨s,bs,ks⟩ := h.shortAt i hi
    have L := row l
    have R := row s
    rw [bl,kl] at L
    rw [bs,ks] at R
    exact short_zero e f _ _ L R
  have long : ∀ j ∈ C, v j = 0 := by
    refine erasure t C h.cap (keys_distinct h.colInj C f h.longBit) v ?_
    intro i hi
    obtain ⟨l,bl,kl⟩ := h.longAt i hi
    have z : moment t D v i = 0 := by
      unfold moment
      refine Finset.sum_eq_zero ?_
      intro j hj
      rw [short j hj, mul_zero]
    have L := row l
    rw [bl, kl, z, mul_zero, add_zero] at L
    exact (mul_eq_zero.mp L).resolve_left (chi_ne e f)
  funext j
  have hj : j ∈ C ∪ D := by rw [h.cover]; exact Finset.mem_univ _
  exact (Finset.mem_union.mp hj).elim (long j) (short j)

theorem signed_det_nonzero (h : SortedLists a b k C D e f) :
    (signedRows a b k).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit]
  intro v w he
  apply sub_eq_zero.mp
  apply signed_kernel h
  intro i
  have same := congrFun he i
  change (∑ j : ι, signedRows a b k i j * v j) =
         (∑ j : ι, signedRows a b k i j * w j) at same
  change (∑ j : ι, signedRows a b k i j * (v j - w j)) = 0
  simp only [mul_sub, Finset.sum_sub_distrib, same, sub_self]

theorem ordered_prefix (h : SortedLists a b k C D e f) :
    ∃ s : ι → ℕ → ι, Prefix a s k := by
  classical
  have before (i : ι) (m : ℕ) (hm : m < k i) :
      ∃ j, bit (a j) = bit (a i) ∧ k j = m := by
    have H := h.bound i
    by_cases b0 : bit (a i) = e
    · rw [ite_eq_left b0] at H
      rw [b0]
      exact h.longAt m (lt_trans hm H)
    · rw [ite_eq_right b0] at H
      have comp : ∀ u v : Bool, u ≠ v → u = !v := by decide
      rw [comp _ _ b0]
      exact h.shortAt m (lt_trans hm H)
  let s := fun i m => if hm : m < k i then Classical.choose (before i m hm) else i
  have used (i : ι) (m : ℕ) (hm : m < k i + 1) :
      bit (a (s i m)) = bit (a i) ∧ k (s i m) = m := by
    by_cases ha : m < k i
    · dsimp only [s]
      rw [dite_eq_left ha]
      exact Classical.choose_spec (before i m ha)
    · dsimp only [s]
      rw [dite_eq_right ha]
      exact ⟨rfl, by omega⟩
  refine ⟨s, ?_, ?_, ?_⟩
  · intro i
    simp [s]
  · exact fun i m hm => (used i m hm).1
  · intro i m hm l hl eq
    have L := used i l (lt_trans hl hm)
    have M := used i m hm
    have same := h.rowInj (crt_ext _ _ (M.1.trans L.1.symm) eq)
    have bad : m = l := M.2.symm.trans ((congrArg k same).trans L.2)
    omega

/-- Equal ordered layer lengths on the selected square: full rank on
the literal q, for either bit ordering and all allowed sizes, including
the zero-size short layer. No determinant or field ticket is assumed. -/
theorem sorted_raw_rank {q : ℂ} (hq : IsPrimitiveRoot q 14)
    (h : SortedLists a b k C D e f) : (raw q a b).rank = Fintype.card ι := by
  obtain ⟨s,hs⟩ := ordered_prefix h
  exact raw_rank_of_shadow hq a b s k hs (signed_det_nonzero h)

/-- The selected lists are literal labels from the two given shores.
This is a lower bound on the full original rectangle, not a claim that
every choice of smaller and larger-layer lengths is tight. -/
theorem selected_bound {q : ℂ} (hq : IsPrimitiveRoot q 14)
    (U V : Finset (ZMod 14)) (r : ι → ↥U) (c : ι → ↥V)
    (h : SortedLists (fun i => (r i).val) (fun i => (c i).val) k C D e f) :
    C.card + D.card ≤ (RF.T41.Cyclic.physical q U V).rank := by
  have slots := Finset.card_union_of_disjoint h.disjoint
  rw [h.cover, Finset.card_univ] at slots
  rw [← slots, ← sorted_raw_rank hq h]
  exact Matrix.rank_submatrix_le (RF.T41.Cyclic.physical q U V) r c

end RF.T41.Fourteen.Newton
