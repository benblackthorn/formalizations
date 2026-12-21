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

@[expose] def raw (R d : ℕ) : Mode → Word n → Word n → Word (d+d)
  | .pair, x,y => Seed.pairs R (d+d) x y
  | .sum, x,y => Seed.one R (d+d) (x+y)

abbrev fee (d w : ℕ) := 44*d + 2*w

structure Tests (n h k d R G w : ℕ) : Prop where
  one : Budget n (menu n R).len h k (fee d w) G
  pair : Budget n (menu (n+1) R).len h k (fee d w) G
  wide : d+d ≤ n
  room : Poles.Room (menu (n+1) R) 1 Seed.pairCount
  size : 2*Seed.pairCount*Seed.pairCount ≤ n^8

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

@[expose] def weight₁ (a σ ξ b : ℝ) := 1-2*a-2*σ - ξ*b*(1-2*a+linear a σ)
@[expose] def weight₂ (ξ b : ℝ) := 1-ξ*b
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
