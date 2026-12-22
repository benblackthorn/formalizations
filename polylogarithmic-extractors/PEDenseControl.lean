module

public import PEDenseLinear

public section
noncomputable section

/-! # Evaluating a reciprocal seed at its pole list -/

section

namespace PolylogExtractors.Dense.Seed
open Binary Finset Classical

variable {X : Type} {N : X → ℕ} {v : X → ℕ → ℕ} {n d m : X → ℕ} {T : X → View}

theorem exponent_program (D : ℕ) (hm : Small N v m) (hi : Small N v d) :
    Program N v (fun x => Poles.exponent D (Poles.primeFor D (m x)) (d x)) := by
  have hp := Poles.small_modulus (hm.add (.const (2*D)))
  exact ((hi.power 2).mod hp).p.add (((Program.const (2*D+2)).mul hp.p).mul hi.p)

theorem point_program (H : Usable N v T) (D : ℕ) (hm : Small N v m)
    {i : (x : X) → Fin (m x)} (hi : Small N v (fun x => (i x).val)) :
    Eval N v T (fun x => Poles.point (T x) D (m x) (i x)) :=
  H.root (exponent_program D hm hi)

theorem raw_program (H : Usable N v T) (hd : Small N v d) (hm : Small N v m)
    {z : (x : X) → Fin (m x) → (T x).F}
    (hs : Usable (fun i : Steps m => N i.1) (Program.indexed v m) (fun i => T i.1))
    (hz : Eval (fun i : Steps m => N i.1) (Program.indexed v m) (fun i => T i.1)
      (fun i => z i.1 i.2)) : Program N v (fun x => number (raw (T x) (d x) (z x))) := by
  have e := Program.sumWords H.len hm
    (u:=fun x i => (T x).coord (z x i)⁻¹) (hs.inv hz)
  refine (e.extract hd (.const 0)).agree ?_
  intro x
  simp only [raw,map_sum]

theorem shifted_program (R : ℕ) (hn : Small N v n) (hd : Small N v d) (hm : Small N v m)
    {P : (x : X) → Fin (m x) → (menu (n x) R).F}
    (hp : Eval (fun i : Steps m => N i.1) (Program.indexed v m) (fun i => menu (n i.1) R)
      (fun i => P i.1 i.2))
    {w : (x : X) → Word (n x)} (hw : Program N v (fun x => number (w x))) :
    Program N v (fun x => number (shifted (menu (n x) R) (d x) (P x) (w x))) := by
  have H := Usable.select hn R
  have hs := Usable.select (hn.ix m) R
  exact raw_program H hd hm (z:=fun x i => embed (menu (n x) R) (w x) + P x i)
    hs (hs.add (hs.read (hw.ix m)) hp)

theorem many_program (R D : ℕ) (hn : Small N v n) (hd : Small N v d) (hm : Small N v m)
    {w : (x : X) → Word (n x)} (hw : Program N v (fun x => number (w x))) :
    Program N v (fun x => number (many R (d x) D (m x) (w x))) :=
  shifted_program R hn hd hm (P:=fun x => Poles.point (menu (n x) R) D (m x))
    (point_program (Usable.select (hn.ix m) R) D (hm.ix m) (i:=fun i => i.2) hm.index) hw

theorem one_program (R : ℕ) (hn : Small N v n) (hd : Small N v d)
    {w : (x : X) → Word (n x)} (hw : Program N v (fun x => number (w x))) :
    Program N v (fun x => number (one R (d x) (w x))) :=
  shifted_program R hn hd (.const 1) (P:=fun _ _ => 0) Usable.zero hw

end PolylogExtractors.Dense.Seed

end

/-! ## A reciprocal evaluated at separate arguments -/

section

namespace PolylogExtractors.Dense.Seed
open Binary Finset Classical

theorem point_nonzero {v : View} {D m : ℕ} (h : Poles.Room v D m) (i : Fin m) :
    Poles.point v D m i ≠ 0 := by
  have he : 1 ≤ Poles.cost D*m^2 :=
    Nat.mul_pos (by unfold Poles.cost;positivity) (Nat.pow_pos h.size)
  have hh := v.free Polynomial.X Polynomial.X_ne_zero (by
    rw [Polynomial.natDegree_X]; exact he.trans_lt h.enough)
  rw [Polynomial.aeval_X] at hh
  exact pow_ne_zero _ hh

variable {X : Type} {N : X → ℕ} {v : X → ℕ → ℕ} {n d : X → ℕ}

theorem pairs_program (R : ℕ) (hn : Small N v n) (hd : Small N v d)
    {x y : (i : X) → Word (n i)} (hx : Program N v (fun i => number (x i)))
    (hy : Program N v (fun i => number (y i))) :
    Program N v (fun i => number (pairs R (d i) (x i) (y i))) := by
  let T := fun i => menu (n i + 1) R
  let m := fun _ : X => pairCount
  have hm : Small N v m := .const _
  have H := Usable.select (hn.add (.const 1)) R
  have hs := Usable.select ((hn.add (.const 1)).ix m) R
  let P (i : X) := Poles.point (T i) 1 pairCount
  have hp := point_program hs 1 (hm.ix m) (i:=fun z => z.2) hm.index
  refine raw_program H hd hm (z:=fun i j =>
    embed (T i) (y i) + P i j * (embed (T i) (x i) + outside (T i) (n i))) hs ?_
  exact hs.add (hs.read (hy.ix m)) (hs.mul hp (hs.add
    (hs.read (hx.ix m)) (hs.read (hn.shift.ix m))))

end PolylogExtractors.Dense.Seed

end

/-! ## A surviving affine pole for a translated rival -/

section

namespace PolylogExtractors.Dense.Seed
open Binary Polynomial Finset Classical

variable {F I : Type} [Field F] [CharP F 2] {m L : ℕ}

theorem affine_count {P : Fin m → F} (hp : Poles.Sparse 1 L P)
    {a b δ : F} (ha : a ≠ 0) (hb : b ≠ 0) (hne : a ≠ b ∨ δ ≠ 0) :
    (univ.filter fun i => ∃ l, P i * a = δ + P l * b).card ≤ L := by
  let U := C δ + X * C a
  let W := C b
  have hu : U.natDegree ≤ 1 := (natDegree_add_le ..).trans (max_le (by simp)
    (natDegree_mul_le.trans (by simp)))
  have hc (z : F) : U ≠ C z * W := by
    intro e
    have e₀ := congrArg (eval (0:F)) e
    have e₁ := congrArg (eval (1:F)) e
    simp [U,W] at e₀ e₁
    exact ha (add_left_cancel (e₁.trans (e₀.symm.trans (add_zero _).symm)))
  have hn : U ≠ X * W := by
    intro e
    have e₀ := congrArg (eval (0:F)) e
    have e₁ := congrArg (eval (1:F)) e
    simp [U,W] at e₀ e₁
    rw [e₀,zero_add] at e₁
    exact hne.elim (· e₁) (· e₀)
  refine le_trans (card_le_card ?_) (hp U W hu (by simp [W]) (by simp [W,hb]) hc hn)
  intro i hi
  obtain ⟨l,hl⟩ := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _,l,by
    simp only [U,W,eval_add,eval_C,eval_mul,eval_X,hl,← add_assoc,CharTwo.add_self_eq_zero,
      zero_add]⟩

theorem affine_escape [Fintype I] {P : Fin m → F} (hp : Poles.Sparse 1 L P)
    {a : F} {b δ : I → F} (ha : a ≠ 0) (hb : ∀ j, b j ≠ 0)
    (hne : ∀ j, a ≠ b j ∨ δ j ≠ 0) (hm : Fintype.card I*L < m) :
    ∃ i, ∀ j l, P i*a ≠ δ j + P l*b j := by
  let S (j : I) := univ.filter fun i => ∃ l, P i*a = δ j + P l*b j
  have hs (j : I) : (S j).card ≤ L := affine_count hp ha (hb j) (hne j)
  have h : (univ.biUnion S).card < (univ : Finset (Fin m)).card := by
    refine lt_of_le_of_lt card_biUnion_le (lt_of_le_of_lt
      (sum_le_sum (s:=univ) fun j _ => hs j) ?_)
    simpa using hm
  obtain ⟨i,-,hi⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨i, fun j l e =>
    hi (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,l,e⟩⟩)⟩

end PolylogExtractors.Dense.Seed

end

/-! ## Two-point comparison for the pair reciprocal seed -/

section

namespace PolylogExtractors.Dense.Seed
open Binary RatTest Spectrum Polynomial Finset Classical Tables

variable {U Y I : Type} [Fintype U] [Fintype Y] [Fintype I] [DecidableEq I]
  {n h k d R G A : ℕ} {μ : U → ℝ} {η : Y → ℝ} {ok : U → Prop} [DecidablePred ok]

theorem pair_bias {a : U → Word n} {b : Y → Word n} {F : I → U → Word n}
    {Δ : I → Word n} (ha : Function.Injective a) (hb : Function.Injective b)
    (he : ∀ x, ok x → ∀ j, a x ≠ F j x ∨ Δ j ≠ 0) (hμ : Source μ h) (hη : Source η k)
    (hB : Budget n (menu (n+1) R).len h k A G) (hd : d ≤ n) (hi : Fintype.card I ≤ 1)
    (hr : Poles.Room (menu (n+1) R) 1 pairCount)
    (hs : (Fintype.card I+1)*pairCount*pairCount ≤ n^8) :
    Bias (fun x y => if ok x then μ x * η y else 0)
      (fun x y => pack (pairs R d (a x) (b y))
        (fun j => pairs R d (F j x) (b y + Δ j))) none (1/(2:ℝ)^A) := by
  let v := menu (n+1) R
  let P := Poles.point v 1 pairCount
  have hv : n < v.len := menu_large _ _
  have hj := embed_inj hv.le
  let α (w : Word n) := embed v w+outside v n
  let p (x : U) (i) := P i * α (a x)
  let q (x : U) (j : I) (l) := embed v (Δ j) + P l * α (F j x)
  have he' : Function.Injective α := fun _ _ e => hj (add_right_cancel e)
  have h₀ : embed v (0 : Word n) = 0 := by
    have e := embed_add v (0 : Word n) 0
    rw [add_zero] at e
    exact add_left_cancel (e.symm.trans (add_zero _).symm)
  have hx (i) : Function.Injective (fun x => p x i) :=
    fun _ _ e => ha (he' (mul_left_cancel₀ (point_nonzero hr i) e))
  have hp (x) : Function.Injective (p x) :=
    fun _ _ e => hr.inject (mul_right_cancel₀ (outside_ne hv (a x)) e)
  have hh : ∀ x, ok x → ∃ i, ∀ j l, p x i ≠ q x j l := by
    intro x h
    refine affine_escape hr.sparse (b:=fun j => α (F j x)) (δ:=fun j => embed v (Δ j))
      (outside_ne hv (a x)) (fun j => outside_ne hv _) ?_ ?_
    · intro j
      exact (he x h j).imp (fun hn e => hn (he' e)) (fun hn e => hn (hj (e.trans h₀.symm)))
    exact Nat.lt_succ_of_le ((Nat.mul_le_mul_right _ hi).trans_eq (one_mul _))
  have H := straight_bias (Nat.succ_pos _) hx hp hh (hj.comp hb) hμ hη hB (hd.trans hv.le) hs
  refine transfer H ?_
  intro x y _
  funext j
  cases j <;> simp only [pairs,paired,pack,p,q,v,P,α,embed_add,Function.comp_apply,add_assoc]

end PolylogExtractors.Dense.Seed

end

/-! ## Simultaneous translates of the singleton reciprocal seed -/

section

namespace PolylogExtractors.Dense.Seed
open Binary RatTest Spectrum Polynomial Finset Classical Tables

variable {U Y I : Type} [Fintype U] [Fintype Y] [Fintype I] [DecidableEq I]
  {n h k d R G A : ℕ} {μ : U → ℝ} {η : Y → ℝ} {ok : U → Prop} [DecidablePred ok]

theorem sum_bias {a : U → Word n} {b : Y → Word n} {F : I → U → Word n}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (he : ∀ x, ok x → ∀ j, a x ≠ F j x) (hμ : Source μ h) (hη : Source η k)
    (hB : Budget n (menu n R).len h k A G) (hd : d ≤ n) (hs : Fintype.card I+1 ≤ n^8) :
    Bias (fun x y => if ok x then μ x * η y else 0)
      (fun x y => pack (one R d (a x+b y)) (fun j => one R d (F j x+b y))) none
      (1/(2:ℝ)^A) := by
  let v := menu n R
  have hv := menu_large n R
  have hi := embed_inj hv
  let p (x : U) (_ : Fin 1) := embed v (a x)
  let q (x : U) (j : I) (_ : Fin 1) := embed v (F j x)
  have hh : ∀ x, ok x → ∃ i, ∀ j l, p x i ≠ q x j l := fun x hx =>
    ⟨0,fun j _ e => he x hx j (hi e)⟩
  have H := straight_bias le_rfl (fun _ => hi.comp ha) (fun _ _ _ _ => Subsingleton.elim ..)
    hh (hi.comp hb) hμ hη hB (hd.trans hv) (by simpa only [mul_one] using hs)
  refine transfer H ?_
  intro x y _
  funext j
  cases j <;> simp only [one,shifted,pack,q,v,embed_add,add_zero,Function.comp_apply,
    add_comm (embed _ (b _))]

end PolylogExtractors.Dense.Seed

end

/-! ## Bias for a translated rival, with the identical pair excluded -/

section

namespace PolylogExtractors.Dense.Hashing
open Finset Classical Binary RatTest Spectrum

variable {n h m k d j R G w : ℕ} {a : Word h → Word n} {b : Word m → Word n}
  {u : Word m → ℝ} {mode : Mode} {f : Changes h j} {δ : Fin j → Word n}

/-- Generate 2d raw bits from paired reciprocals or the reciprocal of the sum. -/
@[expose] def raw (R d : ℕ) : Mode → Word n → Word n → Word (d+d)
  | .pair, x,y => Seed.pairs R (d+d) x y
  | .sum, x,y => Seed.one R (d+d) (x+y)

/-- Required bias exponent for key width `d` and rank parameter `w`. -/
abbrev fee (d w : ℕ) := 44*d + 2*w

/-- Field size, entropy and pole bounds for both reciprocal seed tests. -/
structure Tests (n h k d R G w : ℕ) : Prop where
  one : Budget n (menu n R).len h k (fee d w) G
  pair : Budget n (menu (n+1) R).len h k (fee d w) G
  wide : d+d ≤ n
  room : Poles.Room (menu (n+1) R) 1 Seed.pairCount
  size : 2*Seed.pairCount*Seed.pairCount ≤ n^8

/-- Each change moves the embedded first input or translates the second nontrivially. -/
@[expose] def neq (a : Word h → Word n) (f : Changes h j) (δ : Fin j → Word n)
    (x : Word h) := ∀ i, a x ≠ a (f i x) ∨ δ i ≠ 0

theorem Tests.bias (c : Tests n h k d R G w)
    (ha : Function.Injective a) (hb : Function.Injective b) (hu : Source u k)
    (hj : j ≤ 1) (hf : mode = .sum → ∀ i x, f i x = x) (δ : Fin j → Word n) :
    Bias (fun x y => if neq a f δ x then flat univ x * u y else 0)
      (fun x y => Seed.pack (raw R d mode (a x) (b y))
        (fun i => raw R d mode (a (f i x)) (b y+δ i))) none (1/(2:ℝ)^(fee d w)) := by
  cases mode
  · exact Seed.pair_bias (F:=fun i x => a (f i x)) (Δ:=δ) ha hb (fun _ h => h) (full le_rfl)
      hu c.pair c.wide (by simpa using hj) c.room
      (by rw [Fintype.card_fin];exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.succ_le_succ hj))).trans c.size)
  have hi : Fintype.card (Fin j)+1 ≤ n^8 := by
    rw [Fintype.card_fin]
    exact (show j+1 ≤ 2*Seed.pairCount*Seed.pairCount by
      unfold Seed.pairCount Poles.limit;omega).trans c.size
  let F (i : Fin j) (x : Word h) := a (f i x)+δ i
  have he (x) (hx : neq a f δ x) (i) : a x ≠ F i x := by
    have ht := hx i
    rw [hf rfl i x] at ht
    unfold F
    rw [hf rfl i x]
    exact fun e => ht.resolve_left (not_not.mpr rfl) (add_left_cancel
      (e.symm.trans (add_zero _).symm))
  have H := Seed.sum_bias ha hb he (full le_rfl) hu c.one c.wide hi
  refine Seed.transfer H ?_
  intro x y _
  funext l
  cases l <;> simp only [raw,Seed.pack,F,add_assoc,add_comm (δ _) (b _)]

end PolylogExtractors.Dense.Hashing

end

/-! ## The signed quadratic saving at an integral count -/

section

namespace PolylogExtractors.Dense.Last
open Tilt Classical Real

variable {σ ξ b : ℝ}

theorem price (hσ : 0 ≤ σ) (hξ : 0 ≤ ξ) (hp : ξ*(64*(1+2*σ)) ≤ 1) (hb : |b| = 1)
    (a : ℝ) (z : ℕ) :
    4*σ*pos (a-z) ≤ σ^2 + ((z:ℝ)-a)^2 - 2*σ*(z-a) - ξ*b*poly a σ z := by
  have h : ξ*b*poly a σ z ≤ (|(z:ℝ)-a|-σ)^2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,hb,abs_of_nonneg hξ,mul_one]
    have H := abs_poly_le a σ z z hσ
    rw [Int.cast_natCast,sub_self,abs_zero,add_zero] at H
    refine (mul_le_mul_of_nonneg_left H hξ).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (sq_nonneg _) hp
  rcases le_total (z:ℝ) a with e|e
  · rw [abs_of_nonpos (sub_nonpos.mpr e)] at h
    rw [pos,max_eq_left (sub_nonneg.mpr e)]
    linarith only [h]
  rw [abs_of_nonneg (sub_nonneg.mpr e)] at h
  rw [pos,max_eq_right (sub_nonpos.mpr e)]
  linarith only [h]

/-- Coefficient of the first moment deviation z − q in the signed quadratic bound. -/
@[expose] def weight₁ (a σ ξ b : ℝ) := 1-2*a-2*σ - ξ*b*(1-2*a+linear a σ)
/-- Coefficient of the factorial deviation z(z − 1) − q². -/
@[expose] def weight₂ (ξ b : ℝ) := 1-ξ*b
/-- Coefficient of the sign after substituting the tilted mean into the quadratic bound. -/
@[expose] def signedPart (a σ τ ξ : ℝ) :=
  τ*a - 2*σ*(τ*a) - ξ*(a+(τ*a)^2+free a σ)

theorem expand (a σ z ξ b q : ℝ) :
    σ^2 + (z-a)^2 - 2*σ*(z-a) - ξ*b*poly a σ z =
      σ^2 + q + (q-a)^2 - 2*σ*(q-a)
      - ξ*b*(q+(q-a)^2+linear a σ*(q-a)+free a σ)
      + weight₁ a σ ξ b*(z-q) + weight₂ ξ b*(z*(z-1)-q^2) := by
  rw [poly_expand,weight₁,weight₂,linear,free]
  ring

end PolylogExtractors.Dense.Last

end

/-! ## Reduction to two bounded factorial tests -/

section

namespace PolylogExtractors.Dense.Last
open Tilt Classical Real

variable {a σ τ ξ b M : ℝ}

theorem evaluate (hb : |b| = 1) (a σ τ ξ : ℝ) :
    let q := (1+τ*b)*a
    σ^2 + q + (q-a)^2 - 2*σ*(q-a)
      - ξ*b*(q+(q-a)^2+linear a σ*(q-a)+free a σ) =
      σ^2+a+(τ*a)^2-ξ*τ*(1+linear a σ)*a+b*signedPart a σ τ ξ := by
  intro q
  have e : b^2 = 1 := by rw [← sq_abs,hb,one_pow]
  have t : q-a = τ*a*b := by unfold q; ring
  rw [t,mul_pow,e,mul_one]
  unfold q signedPart
  linear_combination -ξ*τ*a*(1+linear a σ)*e

theorem certificate (hσ : 0 ≤ σ) (hξ : 0 ≤ ξ) (hp : ξ*(64*(1+2*σ)) ≤ 1)
    (hb : |b| = 1) (hτ : 0 ≤ τ) (ha : 0 ≤ a) (ha' : a ≤ M) (z : ℕ) :
    let q := (1+τ*b)*a
    4*σ*pos (a-z) ≤ σ^2+a+(τ*M)^2-ξ*τ/2*a+b*signedPart a σ τ ξ
      + weight₁ a σ ξ b*(z-q) + weight₂ ξ b*((z:ℝ)*(z-1)-q^2) := by
  intro q
  refine (price hσ hξ hp hb a z).trans ?_
  rw [expand _ _ _ _ _ q,evaluate hb a σ τ ξ]
  have hl := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (linear_bounds a σ).1 (mul_nonneg hξ hτ)) ha
  have hu := pow_le_pow_left₀ (mul_nonneg hτ ha) (mul_le_mul_of_nonneg_left ha' hτ) 2
  unfold q
  linarith only [hl,hu]

end PolylogExtractors.Dense.Last

end

/-! # A common bound for the two coefficient tests -/

section

namespace PolylogExtractors.Dense.Last
open Tilt Classical Real

variable {a σ τ ξ b M : ℝ}

theorem weights (hσ : 0 ≤ σ) (hσ' : σ ≤ M) (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1)
    (hb : |b| = 1) (ha : 0 ≤ a) (ha' : a ≤ M) (hm : 1 ≤ M) :
    |weight₁ a σ ξ b| ≤ 16*M ∧ |weight₂ ξ b| ≤ 16*M := by
  have h : |ξ*b| ≤ 1 := by rw [abs_mul,hb,mul_one,abs_of_nonneg hξ];exact hξ'
  have e := abs_le.mp (linear_bounds a σ).2
  have t : |1-2*a+linear a σ| ≤ 5*M := abs_le.mpr ⟨by linarith, by linarith⟩
  have v : |ξ*b*(1-2*a+linear a σ)| ≤ 5*M := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h).trans t
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  obtain ⟨v₁,v₂⟩ := abs_le.mp v
  unfold weight₁ weight₂
  rw [abs_le,abs_le]
  constructor <;> constructor <;> linarith

variable {I J S : Type} [Fintype I] [Fintype J] {key : J → S}
    {f : I × J → ℝ} {e : ℝ}

/-- Absolute correlation at most `e` against bounded tests of the row and key. -/
@[expose] def Cost (key : J → S) (f : I × J → ℝ) (e : ℝ) : Prop :=
  ∀ Q : I → S → ℝ, (∀ i s, |Q i s| ≤ 1) →
    |avg (fun z : I × J => Q z.1 (key z.2) * f z)| ≤ e

theorem Cost.bound (h : Cost key f e) {B : ℝ} (hb : 0 < B)
    (Q : I → S → ℝ) (hQ : ∀ i s, |Q i s| ≤ B) :
    avg (fun z : I × J => Q z.1 (key z.2) * f z) ≤ B*e := by
  have l := (abs_le.mp (h (fun i s => Q i s / B) (fun i s => by
    rw [abs_div,abs_of_pos hb,div_le_iff₀ hb,one_mul]
    exact hQ _ _))).2
  simp only [div_mul_eq_mul_div,Avg.div] at l
  exact ((div_le_iff₀ hb).mp l).trans_eq (mul_comm e B)

end PolylogExtractors.Dense.Last

end

/-! ## Averaging the two tests over the uniform cell space -/

section

namespace PolylogExtractors.Dense.Last
open Tilt Classical Real

variable {I J S : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {key : J → S} {a : I → ℝ} {mark : S → ℝ} {z : I × J → ℕ}
    {e σ τ ξ M : ℝ}

/-- Bounds ensuring the tilt saving covers its quadratic cost and both test errors. -/
structure Parameters (σ τ ξ M e : ℝ) : Prop where
  large : 1 ≤ σ
  upper : σ ≤ M
  nonneg : 0 ≤ ξ
  small : ξ ≤ 1
  price : ξ*(64*(1+2*σ)) ≤ 1
  tilt : 0 ≤ τ
  margin : (τ*M)^2 + 32*M*e ≤ ξ*τ/2

/-- Target row mean scaled by one plus the signed key tilt. -/
@[expose] def goal (τ : ℝ) (mark : S → ℝ) (key : J → S) (a : I → ℝ) (x : I × J) :=
  (1+τ*mark (key x.2))*a x.1

theorem total (p : Parameters σ τ ξ M e) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ M)
    (hm : avg (fun x : I × J => a x.1) = σ^2)
    (hb : ∀ s, |mark s| = 1) (hz : avg (fun j => mark (key j)) = 0)
    (one : Cost key (fun x => (z x:ℝ) - goal τ mark key a x) e)
    (two : Cost key (fun x => (z x:ℝ)*(z x-1) - (goal τ mark key a x)^2) e) :
    4*σ * avg (fun x : I × J => pos (a x.1-z x)) ≤ 2*σ^2 := by
  have hσ := zero_le_one.trans p.large
  have hM := p.large.trans p.upper
  have hB : 0 < 16*M := by linarith
  have hh := Avg.mono fun x : I × J =>
    certificate hσ p.nonneg p.price (hb (key x.2)) p.tilt (ha x.1).1 (ha x.1).2 (z x)
  have hw i s := weights hσ p.upper p.nonneg p.small (hb s) (ha i).1 (ha i).2 hM
  have h₁ := one.bound hB (fun i s => weight₁ (a i) σ ξ (mark s)) (fun i s => (hw i s).1)
  have h₂ := two.bound hB (fun _ s => weight₂ ξ (mark s)) (fun i s => (hw i s).2)
  have h₃ : avg (fun x : I × J => mark (key x.2)*signedPart (a x.1) σ τ ξ) = 0 := by
    rw [Avg.product]
    simp only [Avg.mulc,hz,zero_mul,Avg.czero]
  dsimp only [goal] at h₁ h₂
  simp only [Avg.add,Avg.sub,Avg.cmul,Avg.const,hm,h₃] at hh
  have h₀ := le_mul_of_one_le_right (div_nonneg (mul_nonneg p.nonneg p.tilt) (by norm_num :
    (0:ℝ) ≤ 2)) (one_le_pow₀ p.large (n:=2))
  linarith only [h₀,p.margin,hh,h₁,h₂]

end PolylogExtractors.Dense.Last

end

/-! ## Rounding works at every integral loss, including odd losses -/

section

namespace PolylogExtractors.Dense.Last
open Tilt Classical Real

/-- Tilt magnitude 2^(-10B) supplied by the rare bit reset. -/
abbrev tau (B : ℕ) : ℝ := 1/2^(10*B)
/-- Weight 2^(-4B) of the signed quadratic correction. -/
abbrev xi (B : ℕ) : ℝ := 1/2^(4*B)
/-- Error allowance for each factorial moment test at scale `B`. -/
abbrev err (B : ℕ) : ℝ := 16*(1/2^(512*B))

theorem parameters {B r m : ℕ} (hB : 20 ≤ B) (hr : r ≤ m) (hm : m ≤ B) :
    Parameters (√((2:ℝ)^r)) (tau B) (xi B) (2^m) (err B) := by
  have h : (1:ℝ) ≤ 2^r := one_le_pow₀ one_le_two
  have h' : (1:ℝ) ≤ 2^m := one_le_pow₀ one_le_two
  have hs : √((2:ℝ)^r) ≤ 2^m := (Real.sqrt_le_iff.mpr ⟨by positivity,by
    exact le_trans (pow_le_pow_right₀ one_le_two hr) (le_self_pow₀ h' (by decide : 2 ≠ 0))⟩)
  unfold tau xi err
  refine ⟨by simpa using Real.sqrt_le_sqrt h,hs,by positivity,?_,?_,by positivity,?_⟩
  · exact (div_le_one (by positivity)).mpr (one_le_pow₀ one_le_two)
  · rw [one_div,inv_mul_le_iff₀ (by positivity),mul_one]
    refine le_trans ?_ (pow_le_pow_right₀ one_le_two (by omega : m+8 ≤ 4*B))
    rw [pow_add]
    linarith only [hs,h']
  have h₁ : (1/2^(10*B)*(2:ℝ)^m)^2 ≤ (1/2^(4*B))*(1/2^(10*B))/4 := by
    rw [mul_pow,div_pow,one_pow,← pow_mul,← pow_mul, mul_comm (1 / _),mul_one_div,
      one_div_mul_one_div]
    field_simp
    rw [show (4:ℝ) = 2^2 by norm_num]
    simp only [←pow_add]
    exact pow_le_pow_right₀ one_le_two (by omega)
  have h₂ : 32*(2:ℝ)^m*(16*(1/2^(512*B))) ≤ (1/2^(4*B))*(1/2^(10*B))/4 := by
    field_simp
    rw [show (32:ℝ)=2^5 by norm_num,show (16:ℝ)=2^4 by norm_num,show (4:ℝ)=2^2 by norm_num]
    simp only [←pow_add]
    exact pow_le_pow_right₀ one_le_two (by omega)
  linarith only [h₁,h₂]

end PolylogExtractors.Dense.Last

end

/-! ## The numerical name and its exact one-bit tilt -/

section

namespace PolylogExtractors.Dense.Hashing
open Finset Classical JointCells JointChanges.Plan Compression

variable {B d : ℕ}

/-- Clear the low bit of the first half when 2^(10B) divides the second. -/
@[expose] def draw (B : ℕ) (z : Word (d+d)) : Word d :=
  let p := Stagger.pieces d d z
  if number p.2 % 2^(10*B) = 0 then reset p.1 else p.1

/-- Relative weight 1 + 2^(-10B) for even keys and 1 − 2^(-10B) for odd keys. -/
abbrev rate (B : ℕ) (s : Word d) := 1 + Last.tau B * mark s
/-- Target mass of key `s` under the one-bit tilt. -/
abbrev prob (B : ℕ) (s : Word d) := rate B s / (2:ℝ)^d

theorem draw_append (B : ℕ) (x y : Word d) :
    draw B (Fin.append x y) = if number y % 2^(10*B) = 0 then reset x else x := by
  have e : Stagger.pieces d d (Fin.append x y) = (x,y) :=
    (Stagger.pieces d d).apply_symm_apply (x,y)
  simp only [draw,e]

theorem draw_avg (h : 1 ≤ d) (hd : 10*B ≤ d) (s : Word d) :
    (avg fun z => ind (draw B z = s)) = prob B s := by
  let g := fun y : Word d => if number y % 2^(10*B) = 0 then (1:ℝ) else 0
  have r (y : Word d) : (avg fun x => ind (draw B (Fin.append x y) = s)) =
      (1+g y*mark s)/2^d := by
    by_cases t : number y % 2^(10*B) = 0
    · simpa [ind,draw_append,t,g] using reset_prob h s
    simpa [ind,draw_append,t,g] using JointChanges.Plan.single s
  rw [key_avg,Avg.interchange]
  simp only [r,Avg.div,Avg.add,Avg.const,Avg.mulc,show avg g = 1/2^(10*B) from reset_rate hd]

theorem rate_abs (B : ℕ) (s : Word d) : |rate B s| ≤ 2 := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_one,abs_mul,mark_unit,mul_one,abs_of_nonneg (by unfold Last.tau;positivity)]
  have ht : Last.tau B ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  linarith

theorem prob_unit (B : ℕ) (h : 1 ≤ d) (s : Word d) : 0 ≤ prob B s ∧ prob B s ≤ 1 := by
  have ht : Last.tau B ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have e : |Last.tau B * mark s| ≤ 1 := by
    rw [abs_mul,mark_unit,mul_one,abs_of_nonneg (by unfold Last.tau;positivity)]
    exact ht
  have hh : (2:ℝ) ≤ 2^d := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
  unfold prob
  constructor
  · exact div_nonneg (show 0 ≤ 1+Last.tau B*mark s by linarith [(abs_le.mp e).1]) (by positivity)
  exact (div_le_one (by positivity)).mpr (((le_abs_self _).trans (rate_abs B s)).trans hh)

end PolylogExtractors.Dense.Hashing

end

/-! ## A fresh primary word with every competitor and one input kept -/

section

namespace PolylogExtractors.Dense.Seed
open Spectrum Finset Classical Tables

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I] {d : ℕ}
  {u : X → Y → Word d} {v : X → Y → I → Word d} {W : X → Y → ℝ} {ε : ℝ}

theorem compare (h : Bias W (fun x y => pack (u x y) (v x y)) none ε) (he : 0 ≤ ε)
    {T : Y → (I → Word d) → Word d → ℝ} (ht : ∀ y z, Weight (T y z)) :
    Rect (fun x y => W x y *
      (T y (v x y) (u x y) - avg (T y (v x y)))) (2^((Fintype.card I+1)*d)*ε) := by
  have hw (y : Y) : Weight (fun z : Option I → Word d => T y (z ∘ some) (z none)) :=
    fun z => ht y _ _
  have H := h.test he hw
  have e (z : Option I → Word d) (t : Word d) :
      Function.update z none t ∘ some = z ∘ some := by
    funext j
    simp
  simp only [e,Function.update_self,Fintype.card_option] at H
  exact H

theorem left (h : Bias W (fun x y => pack (u x y) (v x y)) none ε) (he : 0 ≤ ε)
    {T : X → (I → Word d) → Word d → ℝ} (ht : ∀ x z, Weight (T x z)) :
    Rect (fun x y => W x y *
      (T x (v x y) (u x y) - avg (T x (v x y)))) (2^((Fintype.card I+1)*d)*ε) := by
  intro a b ha hb
  rw [sum_comm]
  simpa only [mul_comm (b _) (a _)] using compare h.swap he ht b a hb ha

theorem loss {a b c r : ℕ} (h : b+c+r ≤ a) :
    (2:ℝ)^b*(2^c*(1/2^a)) ≤ 1/2^r := by
  rw [← mul_assoc,← pow_add]
  exact History.Schedule.scaled_fee h

end PolylogExtractors.Dense.Seed

end

/-! ## Replacing the name at a tilted address -/

section

namespace PolylogExtractors.Dense.Hashing
open Finset Classical JointCells JointCells.Frame

export PolylogExtractors.Ordered.Prescribed
  (pick remain rest_bdd delta mix start_tilt finish_tilt factor increment_tilt)

variable {X Y : Type} [Fintype X] [Fintype Y] {B j d : ℕ}
  {u : X → Y → Word (d+d)} {v : X → Y → Fin j → Word (d+d)} {W : X → Y → ℝ} {ε : ℝ}

theorem compare_draw (h : Spectrum.Bias W (fun x y => Seed.pack (u x y) (v x y)) none ε)
    (he : 0 ≤ ε) (s : Word d) (k : Fin (j+1)) (hd : 1 ≤ d) (hb : 10*B ≤ d) :
    Tables.Rect (fun x y => W x y * delta (prob B s) s k
      (draw B ∘ v x y) (draw B (u x y))) (2^((j+1)*(d+d))*ε) := by
  let T (_ : Y) (z : Fin j → Word (d+d)) (t : Word (d+d)) :=
    remain (prob B s) s k (draw B ∘ z) * Compression.ind (draw B t = s)
  have ht (y z) : Weight (T y z) := by
    intro b
    obtain ⟨a,c⟩ := rest_bdd _ (prob_unit B hd s) s k (draw B ∘ z)
    obtain ⟨e,f⟩ := Compression.unit (draw B b = s)
    unfold T
    rw [abs_of_nonneg (mul_nonneg a e)]
    exact (mul_le_of_le_one_left e c).trans f
  have H := Seed.compare h he ht
  have e (y z b) : T y z b - avg (T y z) =
      delta (prob B s) s k (draw B ∘ z) (draw B b) := by
    unfold T delta
    rw [Avg.cmul,draw_avg hd hb,mul_sub]
  simp only [e,Fintype.card_fin] at H
  exact H

theorem delta_unit (B : ℕ) (s : Word d) (k : Fin (j+1)) (hd : 1 ≤ d)
    (z : Fin j → Word d) (b : Word d) : |delta (prob B s) s k z b| ≤ 1 := by
  have hp := prob_unit B hd s
  have hi := Compression.unit (b = s)
  have hr := rest_bdd _ hp s k z
  rw [delta,abs_mul,abs_of_nonneg hr.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hr.2).trans (abs_le.mpr ⟨by linarith,by linarith⟩)

end PolylogExtractors.Dense.Hashing

end

/-! ## The observation cuts and the omitted diagonal -/

section

namespace PolylogExtractors.Dense.Hashing
open Finset Classical Binary RatTest Spectrum

variable {n h m k d j R G w B t u : ℕ} {a : Word h → Word n} {b : Word m → Word n}
  {η : Word m → ℝ} {mode : Mode} {f : Changes h j} {g : Changes m j}
  {A : Word m → Word h → Word u} {c : Word m → Word t}
  {L : Word m → ℝ} {V : Word h → ℝ}

/-- Event that the original or specified changed pair has observation `o`. -/
@[expose] def labels (A : Word m → Word h → Word u) (o : Word u) (f : Changes h j)
    (g : Changes m j) : Option (Fin j) → Word h → Word m → Prop
  | none, x,y => A y x = o
  | some i, x,y => A (g i y) (f i x) = o

theorem levels (ho : OnParts c (fun x y => A y x) w) (o : Word u) (f : Changes h j)
    (g : Changes m j) {s : Word t} {z : Fin j → Word t}
    (hs : ∀ y, η y ≠ 0 → c y = s) (hz : ∀ y, η y ≠ 0 → ∀ i, c (g i y) = z i) :
    ∀ i, Level (labels A o f g i) {y | η y ≠ 0} w := by
  rintro (_|i)
  · exact (ho s o).pull id id hs
  exact (ho (z i) o).pull (f i) (g i) (fun y hy => hz y hy i)

theorem label_iff (o : Word u) (f : Changes h j) (g : Changes m j)
    (x : Word h) (y : Word m) :
    (∀ i, labels A o f g i x y) ↔ A y x = o ∧ (∀ i, A (g i y) (f i x) = o) := by
  exact ⟨fun H => ⟨H none,fun i => H (some i)⟩,fun h i => by
    cases i; exact h.1; exact h.2 _⟩

theorem diagonal (ha : Function.Injective a) (hb : Function.Injective b) (f : Changes h j)
    (x : Word h) {y : Word m} {δ : Fin j → Word n}
    (he : ∀ i, b (g i y) = b y + δ i) :
    (∀ i, (g i y,f i x) ≠ (y,x)) ↔ neq a f δ x := by
  unfold neq
  apply forall_congr'
  intro i
  have e : g i y = y ↔ δ i = 0 := by
    rw [← hb.eq_iff,he]
    exact add_eq_left
  simp only [Prod.mk.injEq,e,ne_eq,ha.eq_iff,not_and_or,or_comm,eq_comm (a:=x)]

end PolylogExtractors.Dense.Hashing

end

/-! # The comparison with a fixed shift of the dense input -/

section

namespace PolylogExtractors.Dense.Hashing
open Finset Classical Binary RatTest Spectrum

variable {n h m k d j R G w B t u : ℕ} {a : Word h → Word n} {b : Word m → Word n}
  {η : Word m → ℝ} {mode : Mode} {f : Changes h j} {g : Changes m j}
  {A : Word m → Word h → Word u} {c : Word m → Word t}
  {L : Word m → ℝ} {V : Word h → ℝ}

/-- Weighted replacement when all observations equal `o` and every change moves the original
pair. -/
@[expose] def address (B : ℕ) (F : Word m → Word h → Word d) (A : Word m → Word h → Word u)
    (f : Changes h j) (g : Changes m j) (s : Word d) (o : Word u) (l : Fin (j+1))
    (L : Word m → ℝ) (V : Word h → ℝ) (x : Word h) (y : Word m) : ℝ :=
  if A y x = o ∧ (∀ i, A (g i y) (f i x) = o) ∧ (∀ i, (g i y,f i x) ≠ (y,x)) then
    L y * V x * delta (prob B s) s l (fun i => F (g i y) (f i x)) (F y x) else 0

theorem Tests.address (q : Tests n h k d R G w) (ha : Function.Injective a)
    (hb : Function.Injective b) (hη : Source η k) (hj : j ≤ 1)
    (hf : mode = .sum → ∀ i x, f i x = x)
    {F : Word m → Word h → Word d} (he : ∀ y x, F y x = draw B (raw R d mode (a x) (b y)))
    (hd : 1 ≤ d) (hB : 10*B ≤ d) (s : Word d) (o : Word u) (l : Fin (j+1))
    (hL : Weight L) (hV : Weight V)
    (hp : ∀ i, Level (labels A o f g i) {y | η y ≠ 0} w)
    {δ : Fin j → Word n} (hδ : ∀ y, η y ≠ 0 → ∀ i, b (g i y) = b y + δ i) :
    |∑ x, ∑ y, flat univ x * η y * address B F A f g s o l L V x y| ≤ 1/(2:ℝ)^(40*d) := by
  have H := (q.bias ha hb hη hj hf δ).factors (by positivity) hp (by
    intro x y hy
    have e : η y = 0 := by_contra fun a => hy a
    simp [e])
  have U := compare_draw H (by positivity) s l hd hB V L hV hL
  rw [Fintype.card_option,Fintype.card_fin] at U
  have h₀ : (j+1)*(d+d) + (j+1)*w + 40*d ≤ fee d w := by
    have e := Nat.mul_le_mul_right (d+d) (show j+1 ≤ 2 by omega)
    have z := Nat.mul_le_mul_right w (show j+1 ≤ 2 by omega)
    unfold fee
    omega
  refine le_trans (le_of_eq ?_) (U.trans (Seed.loss h₀))
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hy : η y = 0
  · simp [hy]
  simp only [Hashing.address,label_iff,diagonal ha hb f x (hδ y hy),he,hδ y hy,Function.comp_def]
  split_ifs <;> first | ring1 | tauto

end PolylogExtractors.Dense.Hashing

end

/-! ## Paying only for the shift and the two observation classes -/

section

namespace PolylogExtractors.Dense.Hashing
open Finset Classical Binary RatTest Spectrum

variable {n h m k d j R G w B t u : ℕ} {a : Word h → Word n} {b : Word m → Word n}
  {η : Word m → ℝ} {mode : Mode} {f : Changes h j} {g : Changes m j}
  {A : Word m → Word h → Word u} {c : Word m → Word t}
  {L : Word m → ℝ} {V : Word h → ℝ}

theorem Tests.partition (q : Tests n h k d R G w) (ha : Function.Injective a)
    (hb : Function.Injective b) (hj : j ≤ 1) (hf : mode = .sum → ∀ i x, f i x = x)
    {F : Word m → Word h → Word d} (he : ∀ y x, F y x = draw B (raw R d mode (a x) (b y)))
    (hd : 1 ≤ d) (hB : 10*B ≤ d) (s : Word d) (o : Word u) (l : Fin (j+1))
    (hL : Weight L) (hV : Weight V) (ho : OnParts c (fun x y => A y x) w)
    {D : Finset (Word n)} {r : ℕ} (hr : D.card ≤ 2^r)
    (hδ : ∀ y i, b (g i y)+b y ∈ D) (hp : 2*t+r+k+40*d ≤ m) :
    |avg fun x => avg (Hashing.address B F A f g s o l L V x)| ≤ 3*(1/(2:ℝ)^(40*d)) := by
  let I := Word t × (Fin j → Word t) × (Fin j → D)
  let δ (y : Word m) (i) : D := ⟨b (g i y)+b y,hδ y i⟩
  let cls (y) : I := (c y,(fun i => c (g i y)),δ y)
  have hi : Fintype.card I * 2^(k+40*d) ≤ 2^m := by
    simp only [I,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,ZMod.card]
    refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left hr j)))) ?_
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have a₁ := Nat.mul_le_mul_left t hj
    have a₂ := Nat.mul_le_mul_left r hj
    omega
  have hw : ∀ x, Weight (Hashing.address B F A f g s o l L V x) := by
    intro x y
    unfold Hashing.address
    split
    · rw [abs_mul,abs_mul]
      have hh := (mul_le_of_le_one_left (abs_nonneg _) (hL y)).trans (hV x)
      exact (mul_le_of_le_one_left (abs_nonneg _) hh).trans (delta_unit B s l hd _ _)
    simp
  have hnn : (0:ℝ) ≤ 1/2^(40*d) := by positivity
  refine le_trans (disclose cls _ hi hw hnn ?_) (by linarith)
  rintro ⟨i,z,v⟩ η hη hcls
  apply q.address ha hb hη hj hf he hd hB s o l hL hV
    (levels ho o f g (s:=i) (z:=z) (fun y hy => congrArg Prod.fst (hcls y hy))
      (fun y hy a => congrFun (congrArg (fun c : I => c.2.1) (hcls y hy)) a)) (δ:=fun j => v j)
  intro y hy a
  have eq : δ y a = v a := congrFun (congrArg (fun c : I => c.2.2) (hcls y hy)) a
  rw [←eq,show (δ y a).val = b (g a y)+b y from rfl,add_comm (b (g a y)),←add_assoc]
  simp [show b y + b y = 0 from funext fun _ => CharTwo.add_self_eq_zero _]

end PolylogExtractors.Dense.Hashing

end

/-! ## Splitting the two address tests in a tilted comparison -/

section

namespace PolylogExtractors.Dense.Hashing
open Finset Classical JointCells JointCells.Frame Ordered

variable {p : CellCase} {m : Mode} (q : Frame p m) {j : ℕ}

/-- One distinguished input, with addresses for every other member of the list. -/
@[expose] def ballot (B : ℕ) (A : Obs p) (w : p.Row m → ℝ) (s : q.Key) (o : Word p.u)
    (k : Fin (j+1)) (t : q.ListAt j) (v : Fin q.U) (z : Point p) : ℝ :=
  if A z.1 z.2 = o ∧
      (∀ i, A (q.entry s z t i).1 (q.entry s z t i).2 = o) ∧
      ∀ i, q.entry s z t i ≠ z then
    q.loadX s t v (q.right s z.2) z.1 * q.loadY s t v w o (q.left s z.1) z.2 *
      delta (prob B s) s k (q.β ∘ q.entry s z t) (q.β z)
  else 0

/-- Weighted replacement for distinct live addresses sharing the observation and avoiding the
original point. -/
@[expose] def totalAt (B : ℕ) (A : Obs p) (w : p.Row m → ℝ) (s : q.Key) (o : Word p.u)
    (k : Fin (j+1)) (t : q.ListAt j) (z : Point p) : ℝ :=
  if Function.Injective t ∧
      (∀ i, (slots q.U (q.fstAt s z)).live (t i).1) ∧
      (∀ i, (slots q.U (q.sndAt s z)).live (t i).2) ∧
      A z.1 z.2 = o ∧
      (∀ i, A (q.entry s z t i).1 (q.entry s z t i).2 = o) ∧
      ∀ i, q.entry s z t i ≠ z then
    w (p.tag m z.2,o) * delta (prob B s) s k (q.β ∘ q.entry s z t) (q.β z)
  else 0

theorem sum_ballot (B : ℕ) (A : Obs p) (w : p.Row m → ℝ) (s : q.Key) (o : Word p.u)
    (k : Fin (j+1)) (t : q.ListAt j) (z : Point p) :
    (∑ v, ballot q B A w s o k t v z) =
      if q.keep (q.owner s o z) then totalAt q B A w s o k t z else 0 := by
  have member := q.present s o z
  rw [q.base_owner,mem_product] at member
  have e : q.keep (q.owner s o z) ↔ (q.fstAt s z).card*(q.sndAt s z).card ≤ q.U := by
    rw [keep,q.base_owner,card_product]
  simp only [e,split_size _ _ q.U (card_pos.mpr ⟨_,member.1⟩) (card_pos.mpr ⟨_,member.2⟩)]
  refine sum_congr rfl fun v _ => ?_
  simp only [ballot,loadX,loadY,totalAt,fstAt,sndAt]
  exact JointCells.Frame.assign _ _ _ _ _ _ _ _ _ _

end PolylogExtractors.Dense.Hashing

end

/-! ## The change of one equation at its distinguished pair -/

section

namespace PolylogExtractors.Dense.Hashing
open Finset Classical JointCells JointCells.Frame Ordered

variable {p : CellCase} {m : Mode} (q : Frame p m) (B : ℕ) {j : ℕ}

/-- Sum replacement contributions with `z` distinguished among distinct points of a retained
cell. -/
@[expose] def changeAt (A : Obs p) (w : q.Key → p.Row m → ℝ) (k : Fin (j+1))
    (u : p.Trial m) (z : Point p) : ℝ :=
  if q.keep u then total (q.deck A u) fun v : Fin j → Point p =>
    if z ∈ q.deck A u ∧ ∀ i, v i ≠ z then
      w (q.index u.2) u.1 * delta (prob B (q.index u.2)) (q.index u.2) k (q.β ∘ v) (q.β z) else 0
  else 0

theorem change_off (A : Obs p) (w : q.Key → p.Row m → ℝ) (k : Fin (j+1))
    (u : p.Trial m) (z : Point p) (h : z ∉ q.base u) :
    changeAt q B A w k u z = 0 := by
  simp [changeAt,total,mem_deck,h]

theorem change_at (A : Obs p) (w : q.Key → p.Row m → ℝ) (s : q.Key) (o : Word p.u)
    (k : Fin (j+1)) (z : Point p) :
    changeAt q B A w k (q.owner s o z) z = ∑ t, ∑ v, ballot q B A (w s) s o k t v z := by
  simp only [sum_ballot]
  by_cases h : q.keep (q.owner s o z)
  · simp only [changeAt,h,↓reduceIte,index_owner]
    let a := slots q.U (q.fstAt s z)
    let b := slots q.U (q.sndAt s z)
    have cap : (q.fstAt s z).card ≤ q.U ∧ (q.sndAt s z).card ≤ q.U := by
      have hz := q.present s o z
      rw [q.base_owner,mem_product] at hz
      rw [keep,q.base_owner,card_product] at h
      exact safe _ _ ⟨_,hz.1⟩ ⟨_,hz.2⟩ h
    rw [(a.prod b).lists _ (fun u => A u.1 u.2 = o) (by
      intro x
      rw [mem_deck,base_owner,mem_product]
      simp only [fstAt,sndAt] at cap
      simp only [fstAt,sndAt,cap.1,cap.2,and_true,owner])]
    refine sum_congr rfl fun t _ => ?_
    have hz : z ∈ q.deck A (q.owner s o z) ↔ A z.1 z.2 = o := by
      rw [mem_deck,and_iff_right (q.present s o z)]
      rfl
    simp only [hz]
    simp only [Slots.prod,Function.comp_apply,forall_and,totalAt,entry,
      a,b,getX,getY,fstAt,sndAt,owner]
    apply JointCells.Frame.merge _ rfl
    tauto
  simp [changeAt,h]

end PolylogExtractors.Dense.Hashing

end

/-! ## Summing the changes at a fixed name, row and address -/

section

namespace PolylogExtractors.Dense.Hashing
open Finset Classical JointCells JointCells.Frame Ordered

variable {p : CellCase} {m : Mode} (q : Frame p m) (B : ℕ) {j : ℕ}

/-- Weighted factorial count on retained trials using actual hits before index `t` and tilted
means thereafter. -/
@[expose] def phaseAt (A : Obs p) (w : q.Key → p.Row m → ℝ)
    (n t : ℕ) (z : p.Trial m) : ℝ :=
  if q.keep z then w (q.index z.2) z.1 * mix (prob B (q.index z.2))
    (q.deck A z) (q.index z.2) q.β n t else 0

theorem phase_step (A : Obs p) (w : q.Key → p.Row m → ℝ)
    (k : Fin (j+1)) (z : p.Trial m) :
    phaseAt q B A w (j+1) (k.val+1) z - phaseAt q B A w (j+1) k.val z =
      ∑ v, changeAt q B A w k z v := by
  by_cases h : q.keep z
  · simp only [phaseAt,changeAt,h,↓reduceIte,← mul_sub,increment_tilt,mul_sum,total]
    refine sum_congr rfl fun v _ => sum_congr rfl fun t _ => ?_
    by_cases a : valid (q.deck A z) t <;> simp [a]
  simp [phaseAt,changeAt,h]

theorem phase_group (A : Obs p) (w : q.Key → p.Row m → ℝ) (k : Fin (j+1))
    (h : p.u+p.r ≤ p.small) :
    avg (phaseAt q B A w (j+1) (k.val+1)) - avg (phaseAt q B A w (j+1) k.val) =
      load p * ∑ s, ∑ i, ∑ t, ∑ v, avg (ballot q B A (w s) s i k t v) := by
  rw [← Avg.sub]
  simp_rw [← Avg.sum]
  apply scale_trials h
  simp_rw [phase_step]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [q.group z _ (fun u => change_off q B A w k u z)]
  simp only [change_at]

end PolylogExtractors.Dense.Hashing

end

/-! ## Trial hypotheses with a uniform numerical name -/

section

namespace PolylogExtractors.Dense.Hashing
open Finset Classical JointCells JointCells.Frame Ordered

/-- Input scale plus observation length and loss, setting the tilt precision. -/
abbrev base (p : CellCase) := JointCells.height p

variable {p : CellCase} {m : Mode} {q : Frame p m} {j : ℕ}

/-- Four-moment frame with sufficient key length and precision, uniform indices and fresh output. -/
structure Basis (q : Frame p m) : Prop where
  four : p.H = 4
  small : p.u+p.r ≤ p.small
  wide : 2*p.precision ≤ q.key.d
  strength : 10*p.H*q.key.d ≤ q.key.a
  uniform : ∀ f : q.Key → ℝ, avg (fun z => f (q.index z)) = avg f
  fresh : q.Fresh

theorem Basis.big (h : Basis q) : p.precision ≤ q.key.d :=
  (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans h.wide

theorem Basis.len (h : Basis q) : p.precision = 512 * base p := by
  rw [CellCase.precision,h.four,base,JointCells.height]

theorem Basis.reset (h : Basis q) : 10*base p ≤ q.key.d :=
  ((Nat.mul_le_mul_right _ (by decide : 10 ≤ 512)).trans_eq h.len.symm).trans h.big

theorem Basis.pos (h : Basis q) : 1 ≤ q.key.d := by
  have := h.reset
  unfold base JointCells.height scale at this
  omega

end PolylogExtractors.Dense.Hashing

end

/-! ## From each address list to a weighted comparison -/

section

namespace PolylogExtractors.Dense.Hashing
open Finset Classical JointCells JointCells.Frame Ordered

variable {p : CellCase} {m : Mode} {q : Frame p m} {j : ℕ} {A : Obs p}
  {ok : q.Key → Prop} {w : q.Key → p.Row m → ℝ}

/-- Bounds on exceptional keys and weighted tests with at most one changed argument. -/
structure Control (q : Frame p m) (ok : q.Key → Prop) (A : Obs p) : Prop
    extends Basis q where
  bad : (avg fun s => if ok s then (0:ℝ) else 1) ≤ 2*δ p
  lists : ∀ s, ok s → ∀ (j : ℕ), j ≤ 1 → ∀ v : p.Row m → ℝ, Weight v →
    ∀ i l (t : q.ListAt j) b, |avg (ballot q (base p) A v s i l t b)| ≤ 3*(1/(2:ℝ)^q.key.a)

theorem Control.increment (h : Control q ok A) (hw : ∀ s, Weight (w s))
    (cut : ∀ s, ¬ok s → ∀ x, w s x = 0) (k : Fin (j+1)) (v : j+1 ≤ 2) :
    |avg (phaseAt q (base p) A w (j+1) (k.val+1)) -
      avg (phaseAt q (base p) A w (j+1) k.val)| ≤ ε p ^ 2 := by
  rw [phase_group _ _ _ _ _ h.small]
  refine address_sum (q:=q) (j:=j) h.four.ge h.toBasis.big h.strength (by rw [h.four];omega)
    (fun s i t b => avg (ballot q (base p) A (w s) s i k t b)) ?_
  intro s i t b
  by_cases hs : ok s
  · exact h.lists s hs _ (by omega) _ (hw s) i k t b
  have hz (x) : ballot q (base p) A (w s) s i k t b x = 0 := by
    simp [ballot,loadY,cut s hs]
  simp only [show ballot q (base p) A (w s) s i k t b = _ from funext hz,Avg.czero,abs_zero]
  positivity

end PolylogExtractors.Dense.Hashing

end
