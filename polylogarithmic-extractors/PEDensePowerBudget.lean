module

public import PEDenseTraceValue

public section
noncomputable section

/-! # A complete binary character sum with one simple pole -/

section

namespace PolylogExtractors.Dense.Weil
open Polynomial Finset

open Classical

variable {F : Type} [Field F] [Fintype F] [CharP F 2] {ν j : ℕ}
  {P W : F[X]} {x : F}

private theorem side (hQ : Fintype.card F = 2^ν) (hj : 1 ≤ j)
    (hP : P.natDegree ≤ j) (hW : W.natDegree ≤ j)
    (hx : rootMultiplicity x W = 1) (hne : eval x P ≠ 0)
    (c : F) (u : F → ℝ) (hu : Weight u)
    (hs : ∀ z, eval z W ≠ 0 → tr ν (eval z P / eval z W) ≠ c → u z ≤ -1) :
    ∑ z, u z ≤ 86*(root ν:ℝ)*j := by
  let S (z : F) := eval z W ≠ 0 ∧ tr ν (eval z P / eval z W) = c
  let E (z : F) := eval z W = 0
  have hw : W ≠ 0 := (rootMultiplicity_pos'.mp (by rw [hx]; decide)).1
  have he : (univ.filter E).card ≤ j := by
    refine le_trans (card_le_degree_of_subset_roots (p := W) ?_) hW
    intro z hz
    exact (mem_roots hw).mpr (mem_filter.mp hz).2
  have ht := fiber_bound hQ hj hP hW hx hne c (univ.filter S) (fun _ hz => (mem_filter.mp hz).2)
  have h (z : F) : u z ≤ 2 * ((if S z then 1 else 0) + (if E z then 1 else 0)) - 1 := by
    have hz := (le_abs_self _).trans (hu z)
    by_cases e : E z
    · rw [ite_eq_left e]; split <;> linarith
    rw [ite_eq_right e]
    split
    · linarith
    · rename_i a
      have hd := hs z e (fun H => a ⟨e,H⟩)
      linarith
  refine (sum_le_sum fun z _ => h z).trans ?_
  rw [sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_boole, sum_boole, sum_const,
    card_univ, hQ, nsmul_eq_mul, mul_one, sub_le_iff_le_add]
  have hb : j ≤ root ν*j := Nat.le_mul_of_pos_left _ (by unfold root; positivity)
  rw [Nat.mul_assoc 84] at ht
  exact_mod_cast (by rw [Nat.mul_assoc 86]; omega :
    2*((univ.filter S).card+(univ.filter E).card) ≤ 86*root ν*j + 2^ν)

/-- The value of the test at a pole may be any real number of magnitude at most one. -/
theorem character_sum (hQ : Fintype.card F = 2^ν) (hj : 1 ≤ j)
    (hP : P.natDegree ≤ j) (hW : W.natDegree ≤ j)
    (hx : rootMultiplicity x W = 1) (hne : eval x P ≠ 0)
    (u : F → ℝ) (hu : Weight u)
    (hs : ∀ z, eval z W ≠ 0 → u z = sign (tr ν (eval z P / eval z W) = 0)) :
    |∑ z, u z| ≤ 86*(root ν:ℝ)*j := by
  refine abs_le.mpr ⟨?_, side hQ hj hP hW hx hne 0 u hu ?_⟩
  · have h := side hQ hj hP hW hx hne 1 (fun z => -u z)
      (fun z => by rw [abs_neg]; exact hu z) (fun z hz ht => by
        rw [hs z hz, sign, ite_eq_left ((tr_binary hQ _).resolve_right ht)])
    rwa [sum_neg_distrib, neg_le] at h
  · intro z hz ht
    rw [hs z hz, sign, ite_eq_right ht]

end PolylogExtractors.Dense.Weil

end

/-! ## Rational tests with an explicit denominator -/

section

namespace PolylogExtractors.Dense.RatTest
open Polynomial Finset Classical

namespace Term

variable {F I : Type} [Field F] {x : F} {a : Term F} {d : ℕ}

@[expose] def Simple (a : Term F) (x : F) :=
  rootMultiplicity x a.den = 1 ∧ eval x a.num ≠ 0
theorem Simple.zero (h : a.Simple x) : eval x a.den = 0 :=
  (rootMultiplicity_pos'.mp (by rw [h.1]; decide)).2

@[expose] def bulk [Fintype I] [DecidableEq I] (f : I → Term F) : Term F where
  num := ∑ i, (f i).num * (∏ j ∈ univ.erase i, (f j).den)
  den := ∏ i, (f i).den
  nz := prod_ne_zero_iff.mpr fun i _ => (f i).nz

private theorem den_deg {f : I → Term F} (hd : ∀ i, (f i).Deg d) (S : Finset I) :
    (∏ i ∈ S, (f i).den).natDegree ≤ S.card*d := by
  refine (natDegree_prod_le _ _).trans ?_
  exact (sum_le_sum fun i (_ : i ∈ S) => (hd i).2).trans (by simp)

variable [Fintype I] [DecidableEq I] {f : I → Term F}

theorem bulk_deg (hd : ∀ i, (f i).Deg d) : (bulk f).Deg (Fintype.card I*d) := by
  constructor
  · refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    refine natDegree_mul_le.trans ((Nat.add_le_add (hd i).1 (den_deg hd (univ.erase i))).trans ?_)
    rw [Nat.add_comm, ← Nat.succ_mul,Nat.succ_eq_add_one,card_erase_add_one (mem_univ i),card_univ]
  · simpa only [bulk,card_univ] using den_deg hd univ

theorem regular : (bulk f).Regular x ↔ ∀ i, (f i).Regular x := by
  simp only [Regular,bulk,eval_prod,prod_ne_zero_iff,mem_univ,forall_const]

theorem value (h : (bulk f).Regular x) : (bulk f).val x = ∑ i, (f i).val x := by
  refine (div_eq_iff h).mpr ?_
  rw [sum_mul]
  change eval x (∑ i, (f i).num * (∏ j ∈ univ.erase i, (f j).den)) = _
  rw [eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul]
  change _ = (f i).val x * eval x (∏ j, (f j).den)
  rw [← mul_prod_erase _ _ (mem_univ i),eval_mul,← mul_assoc,val,div_mul_cancel₀ _ (regular.mp h i)]

end Term

end PolylogExtractors.Dense.RatTest

end

/-! ## An isolated simple pole survives summation -/

section

namespace PolylogExtractors.Dense.RatTest
open Polynomial Finset Classical

variable {F I : Type} [Field F] [Fintype I] [DecidableEq I] {x : F}
  {f : I → Term F} {i : I}

theorem Term.simple (hs : (f i).Simple x) (hr : ∀ j, j ≠ i → (f j).Regular x) :
    (bulk f).Simple x := by
  have e : eval x (∏ j ∈ univ.erase i, (f j).den) ≠ 0 := by
    rw [eval_prod]
    exact prod_ne_zero_iff.mpr fun j hj => hr j (mem_erase.mp hj).1
  constructor
  · have nz := (bulk f).nz
    change (∏ j, (f j).den) ≠ 0 at nz
    change rootMultiplicity x (∏ j, (f j).den) = 1
    rw [← mul_prod_erase _ _ (mem_univ i)] at nz ⊢
    rw [rootMultiplicity_mul nz,hs.1,rootMultiplicity_eq_zero e,Nat.add_zero]
  · simp only [bulk,eval_finsetSum,eval_mul]
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · exact mul_ne_zero hs.2 e
    intro j _ hj
    rw [eval_prod, prod_eq_zero (mem_erase.mpr ⟨hj.symm, mem_univ _⟩) hs.zero, mul_zero]

variable [Fintype F] [CharP F 2] {ν : ℕ}

@[expose] def χ (ν : ℕ) (x : F) := sign (Weil.tr ν x = 0)

theorem chi_add (hQ : Fintype.card F = 2^ν) (x y : F) : χ ν (x+y) = χ ν x * χ ν y := by
  unfold χ
  rw [Weil.tr_add]
  rcases Weil.tr_binary hQ x with h|h <;> rcases Weil.tr_binary hQ y with e|e <;>
    simp [sign,h,e,CharTwo.add_self_eq_zero]

omit [Fintype I] in
theorem chi_sum (hQ : Fintype.card F = 2^ν) (u : I → F) (s : Finset I) :
    χ ν (∑ i ∈ s, u i) = ∏ i ∈ s, χ ν (u i) := by
  induction s using Finset.induction_on with
  | empty => simp [χ,sign,Weil.tr_zero]
  | insert i s hi ih => rw [sum_insert hi,prod_insert hi,chi_add hQ,ih]

end PolylogExtractors.Dense.RatTest

end

/-! ## Trace duality for a binary prefix -/

section

namespace PolylogExtractors.Dense.RatTest
open Polynomial Finset Classical

variable {F : Type} [Field F] [Fintype F] [CharP F 2] {ν m : ℕ}

def scalar (ν : ℕ) (x : F) : ZMod 2 := if Weil.tr ν x = 0 then 0 else 1

omit [Fintype F] [CharP F 2] in
theorem scalar_zero (ν : ℕ) (x : F) : scalar ν x = 0 ↔ Weil.tr ν x = 0 := by
  unfold scalar
  split <;> simp_all

theorem scalar_add (hQ : Fintype.card F = 2^ν) (x y : F) :
    scalar ν (x+y) = scalar ν x + scalar ν y := by
  unfold scalar
  rw [Weil.tr_add]
  rcases Weil.tr_binary hQ x with h|h <;> rcases Weil.tr_binary hQ y with e|e <;>
    simp [h,e,CharTwo.add_self_eq_zero]

variable [Algebra (ZMod 2) F]

theorem multiplier (hQ : Fintype.card F = 2^ν) (σ : F ≃ₗ[ZMod 2] Word ν)
    (h : m ≤ ν) (a : Word m) :
    ∃ c : F, (a ≠ 0 → c ≠ 0) ∧ ∀ y : F, phase a (window m 0 (σ y)) = χ ν (c*y) := by
  let τ := (AddMonoidHom.mk' (scalar (F:=F) ν) (scalar_add hQ)).toZModLinearMap 2
  have ht : τ ≠ 0 := by
    obtain ⟨x,hx⟩ := Weil.tr_nonzero hQ
    intro he
    exact hx ((scalar_zero ν x).mp (LinearMap.congr_fun he x))
  let e := Amplify.Chord.identify (fun x y : F => τ (x*y))
    (fun x y => congrArg τ (mul_comm x y))
    (fun x y z => by rw [mul_add, map_add])
    (fun _ hz => Amplify.Chord.separates ht hz)
  let L : F →ₗ[ZMod 2] Word m := (AddMonoidHom.mk'
    (fun x => window m 0 (σ x)) (by intro x y; rw [map_add, Window.add])).toZModLinearMap 2
  let c := e.symm ((Flat.linear a).comp L)
  have he : e c = (Flat.linear a).comp L := e.apply_symm_apply _
  refine ⟨c, ?_, fun y => ?_⟩
  · intro ha hc
    apply ha
    have H : Flat.linear a = 0 := by
      apply LinearMap.ext
      intro x
      obtain ⟨z,rfl⟩ := Window.onto h x
      obtain ⟨y,rfl⟩ := σ.surjective z
      change ((Flat.linear a).comp L) y = 0
      rw [← he, hc, map_zero]
      rfl
    rw [← Flat.coords_linear a, H]
    rfl
  · rw [Fourier.swap,χ,← scalar_zero]
    change sign (((Flat.linear a).comp L) y = 0) = sign (e c y = 0)
    rw [he]

end PolylogExtractors.Dense.RatTest

end

/-! ## Multiplying a rational reciprocal by a trace coefficient -/

section

namespace PolylogExtractors.Dense.RatTest
open Polynomial Finset Classical

namespace Term
variable {F : Type} [Field F] {c z : F} {a : Term F} {D : ℕ}

@[expose] def zero (F : Type) [Field F] : Term F := ⟨0,1,one_ne_zero⟩
@[expose] def reciprocal (c : F) (a : Term F) : Term F :=
  if h : a.num = 0 then zero F else ⟨C c*a.den,a.num,h⟩

theorem reciprocal_deg (c : F) (ha : a.Deg D) : (reciprocal c a).Deg D := by
  rw [reciprocal]
  split
  · simp [zero,Deg]
  exact ⟨(natDegree_C_mul_le ..).trans ha.2,ha.1⟩

theorem reciprocal_regular (c : F) (h : eval z a.num ≠ 0) :
    (reciprocal c a).Regular z := by
  have hn : a.num ≠ 0 := fun e => h (by rw [e,eval_zero])
  rw [reciprocal,dite_eq_right hn]
  exact h

theorem reciprocal_zero (c : F) (h : a.num = 0) (z : F) :
    (reciprocal c a).Regular z := by
  simp [reciprocal,h,zero,Regular]

theorem reciprocal_val (c : F) (a : Term F) (z : F) :
    (reciprocal c a).val z = c*(a.val z)⁻¹ := by
  unfold reciprocal
  split
  · rename_i h
    simp [zero,val,h]
  · simp only [val,eval_mul,eval_C,inv_div,mul_div_assoc]

@[expose] def plus (a : Term F) (c : F) : Term F :=
  ⟨a.num+C c*a.den,a.den,a.nz⟩

theorem plus_deg (ha : a.Deg D) (c : F) : (a.plus c).Deg D :=
  ⟨natDegree_add_le .. |>.trans (max_le ha.1 ((natDegree_C_mul_le ..).trans ha.2)),ha.2⟩

theorem plus_val (h : a.Regular z) (c : F) : (a.plus c).val z = a.val z + c := by
  rw [plus,val,eval_add,eval_mul,eval_C,add_div,mul_div_cancel_right₀ _ h];rfl

@[expose] def linear (c : F) : Term F := ⟨X-C c,1,one_ne_zero⟩

theorem linear_deg (hd : 1 ≤ D) (c : F) : (linear c).Deg D := by simp [linear,Deg,hd]

theorem linear_simple (z : F) (hc : c ≠ 0) : (reciprocal c (linear z)).Simple z := by
  rw [reciprocal,dite_eq_right (show (linear z).num ≠ 0 from X_sub_C_ne_zero z)]
  exact ⟨rootMultiplicity_X_sub_C_self,by simpa [linear] using hc⟩

theorem linear_regular (c : F) {y z : F} (hy : z ≠ y) :
    (reciprocal c (linear y)).Regular z :=
  reciprocal_regular _ (by simp [linear,hy,sub_ne_zero])

theorem linear_val [CharP F 2] (y z : F) : (linear y).val z = z + y := by
  simp [val,linear,CharTwo.sub_eq_add]

end Term

end PolylogExtractors.Dense.RatTest

end

/-! ## Bit losses in the two contributions to the moment -/

section

namespace PolylogExtractors.Dense.RatTest
open Polynomial Finset Classical

variable {n ν h k a G p t : ℕ}

/-- The reciprocal of G is a lower bound for the excess 2k/n − ν/n. -/
structure Budget (n ν h k a G : ℕ) : Prop where
  pos : 1 ≤ G
  field : ν ≤ 2*n
  gap : G*ν + n ≤ 2*G*k
  cap : h ≤ n
  room : 256*G*(scale n + a) ≤ h

namespace Budget

theorem large (b : Budget n ν h k a G) : 256*(scale n + a) ≤ h :=
  (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ b.pos)).trans b.room

theorem hpos (b : Budget n ν h k a G) : 1 ≤ h := by
  have := b.large
  unfold scale at this
  omega

theorem choose (b : Budget n ν h k a G) :
    ∃ t p : ℕ, 1 ≤ t ∧ p = t+t ∧ p ≤ 34*n ∧ h*p ≤ 34*n ∧ 16*n ≤ h*t := by
  let t := 16*n/h + 1
  have hi : h*t ≤ 17*n := by
    unfold t
    rw [Nat.mul_add,mul_one]
    have := Nat.mul_div_le (16*n) h
    have := b.cap
    omega
  have hlo : 16*n < h*t := (Nat.div_lt_iff_lt_mul b.hpos).mp
    (Nat.lt_succ_self _) |>.trans_eq (mul_comm _ _)
  refine ⟨t,t+t, Nat.succ_pos _,rfl,?_,?_,hlo.le⟩
  · have ht := Nat.le_mul_of_pos_left t b.hpos
    omega
  rw [mul_add]
  omega

theorem first (b : Budget n ν h k a G) (hp : h*p ≤ 34*n) :
    ν/2 + 10*scale n + (a*p+1) ≤ k := by
  let m := 10*scale n + (a*p+1)
  have hx : h*m ≤ n*(34*(scale n+a)) := by
    have e : 1 ≤ scale n := by unfold scale; omega
    unfold m
    nlinarith [b.cap, Nat.mul_le_mul_left a hp, Nat.mul_le_mul_right (scale n) b.cap,
      Nat.mul_le_mul_left n e]
  have hu : 2*G*m ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ b.hpos
    calc
      h*(2*G*m) = 2*G*(h*m) := by ring
      _ ≤ 2*G*(n*(34*(scale n+a))) := Nat.mul_le_mul_left _ hx
      _ = n*(68*G*(scale n+a)) := by ring
      _ ≤ n*h := Nat.mul_le_mul_left _ (le_trans (by gcongr; norm_num) b.room)
      _ = h*n := mul_comm ..
  have hg : ν+2*m ≤ 2*k := by
    apply Nat.le_of_mul_le_mul_left _ b.pos
    nlinarith [b.gap]
  unfold m at hg
  omega

theorem second (b : Budget n ν h k a G) (he : p=t+t) (ht : 16*n ≤ h*t) :
    ν + (p+1) + 10*scale n*t + (a*p+1) ≤ k + h*t := by
  have hb : 10*scale n+2*a+2 ≤ h/2 := by
    have := b.large
    unfold scale at this ⊢
    omega
  have hc : 2*(10*scale n+2*a+2)*t ≤ h*t := Nat.mul_le_mul_right _ (by omega)
  have h1 := b.hpos
  have hn := b.cap
  subst p
  nlinarith [b.field]

end Budget

end PolylogExtractors.Dense.RatTest

end
