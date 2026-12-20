module

public import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.CharP.Algebra
import NativeCorrelation
public import FactorStatement
import Mathlib.Tactic.LinearCombination

public section

namespace Census.TernaryFactor

open Finset
open scoped BigOperators QuadraticAlgebra

/-- Cyclic coefficient rows over the field of three elements. -/
abbrev RingRow (n : ℕ) := AddMonoidAlgebra F (ZMod n)
variable {n : ℕ} [NeZero n]

private noncomputable def pack (f : ZMod n → F) : RingRow n := ∑ j, AddMonoidAlgebra.single j (f j)

private theorem packed (f : ZMod n → F) (j : ZMod n) : (pack f).coeff j = f j := by
  simp [pack, AddMonoidAlgebra.coeff_sum, Finsupp.single_apply, Finsupp.finsetSum_apply]

private theorem cubic (c : F) (d : ℕ) : c^(3^d) = c := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ,pow_mul,ih,ZMod.pow_card]

private theorem packed_frobenius (f : ZMod n → F) (d : ℕ) :
    (pack f)^(3^d) = ∑ j, AddMonoidAlgebra.single ((3:ZMod n)^d*j) (f j) := by
  unfold pack
  let _ : CharP (RingRow n) 3 := charP_of_injective_ringHom (algebraMap F (RingRow n)).injective 3
  calc
    _ = ∑ j, (AddMonoidAlgebra.single j (f j) : RingRow n)^(3^d) :=
      map_sum (iterateFrobenius (RingRow n) 3 d) _ _
    _ = _ := by
      apply sum_congr rfl
      intro j _
      rw [AddMonoidAlgebra.single_pow,cubic,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

private theorem power_neg (f : ZMod n → F) (d : ℕ) (h : (3 : ZMod n)^d = -1) :
    (pack f)^(3^d) = pack (fun j => f (-j)) := by
  rw [packed_frobenius,h]
  unfold pack
  rw [← Equiv.sum_comp (Equiv.neg (ZMod n)) (fun j => AddMonoidAlgebra.single j (f (-j)))]
  simp

private theorem power_id (f : ZMod n → F) (d : ℕ) (h : (3 : ZMod n)^d = 1) :
    (pack f)^(3^d) = pack f := by rw [packed_frobenius,h]; simp [pack]

private theorem product (f g : ZMod n → F) (j : ZMod n) :
    ((pack f)*(pack g)).coeff j = ∑ i, f i * g (j-i) := by
  rw [AddMonoidAlgebra.coeff_mul_apply_left,Finsupp.sum_fintype]
  · simp [packed, sub_eq_add_neg,add_comm]
  · simp

private theorem after_constant_power (f : ZMod n → F) (c : F) (e r : ℕ) (he : e ≤ r)
    (prod : (pack f)^e = pack (fun _ => c)) (back : (pack f)^r = pack f) :
    ∀ j, f j = f 0 := by
  let u := (pack f)^(r-e)
  have out : pack f = (pack (fun _ => c)) * u := by
    calc
      _ = (pack f)^r := back.symm
      _ = (pack f)^e * u :=
        (congrArg (fun k : ℕ => (pack f)^k) (Nat.add_sub_of_le he).symm).trans (pow_add _ _ _)
      _ = _ := by rw [prod]
  intro j
  calc
    f j = (pack f).coeff j := (packed _ _).symm
    _ = (pack f).coeff 0 := by
      rw [out,AddMonoidAlgebra.coeff_mul_apply_right,AddMonoidAlgebra.coeff_mul_apply_right]
      simp only [packed]
    _ = _ := packed _ _

private theorem flat_reflection (f : ZMod n → F) (c : F) (hn : (n:F) = -1)
    (flat : ∀ j, ∑ i, f i * f (i-j) = c) (a : ZMod n) (refl : ∀ i, f (a-i) = f i) :
    ∀ j, f j = f 0 := by
  have prime : Nat.Coprime 3 n := Nat.prime_three.coprime_iff_not_dvd.mpr fun h =>
    (by decide : (-1:F) ≠ 0) (hn.symm.trans ((ZMod.natCast_eq_zero_iff n 3).mpr h))
  have per : (3:ZMod n)^(Nat.totient n) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient prime)
  have big : 2 ≤ 3^(Nat.totient n) := by
    obtain ⟨e,he⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.totient_pos.mpr (NeZero.pos n)).ne'
    rw [he,pow_succ]
    have pos : 0 < 3^e := Nat.pow_pos (by decide)
    omega
  apply after_constant_power f c 2 _ big _ (power_id f _ per)
  apply AddMonoidAlgebra.ext
  ext j
  rw [pow_two,product,packed,← flat (j-a)]
  apply sum_congr rfl
  intro i _
  have eq : j-i = a-(i-(j-a)) := by abel
  rw [eq,refl]

/-- Constant cyclic autocorrelation in characteristic three forces constant coefficients
when some power of three acts on the clock by reversal. -/
theorem constant_of_flat (f : ZMod n → F) (d : ℕ) (hd : 0 < d) (h : ((3 : ZMod n)^d) = -1)
    (c : F) (flat : ∀ j, ∑ i, f i * f (i-j) = c) : ∀ j, f j = f 0 := by
  let Q := 3^d
  have Qbig : 2 ≤ Q := by
    obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
    dsimp [Q]
    rw [pow_succ]
    have pos : 0 < 3^e := Nat.pow_pos (by decide)
    omega
  have prod : (pack f)^(Q+1) = pack (fun _ => c) := by
    apply AddMonoidAlgebra.ext
    ext j
    rw [pow_succ, mul_comm, power_neg f d h,product,packed]
    simpa only [neg_sub] using flat j
  have back : (pack f)^(Q*Q) = pack f := by
    rw [pow_mul,power_neg f d h,power_neg _ d h]
    simp
  exact after_constant_power f c _ _ (by nlinarith) prod back

private def reduction : IntegralEisenstein →+* F where
  toFun := residue
  map_one' := by simp [residue]
  map_zero' := by simp [residue]
  map_add' x y := by simp [residue]; ring
  map_mul' x y := by
    rcases x with ⟨a,b⟩
    rcases y with ⟨c,d⟩
    simp [residue]
    have t : (3:F) = 0 := by decide
    linear_combination -(b:F)*(d:F)*t

private theorem reduction_star (x : IntegralEisenstein) : reduction (star x) = reduction x := by
  rcases x with ⟨a,b⟩
  change residue _ = residue _
  simp [residue,QuadraticAlgebra.star_mk]
  have t : (3:F) = 0 := by decide
  linear_combination -(b:F)*t

private theorem reduction_letter (e : ZMod 3) : reduction (integralLetter e) = 1 := by
  unfold reduction integralLetter
  split_ifs <;> decide

private theorem positive_norm {z : IntegralEisenstein} (hz : residue z ≠ 0) : 1 ≤ z.norm := by
  rcases z with ⟨a,b⟩
  by_contra! h
  simp [QuadraticAlgebra.norm_def] at h
  have ha : a = 0 := by
    by_contra nonzero
    have pos := sq_pos_of_ne_zero nonzero
    nlinarith [sq_nonneg (a-2*b)]
  have hb : b = 0 := by subst a; simpa using (show b^2=0 by nlinarith [sq_nonneg b])
  subst a; subst b
  exact hz (by norm_num [residue])

private theorem positive_letter (z : IntegralEisenstein) (hn : z.norm = 1) (hz : residue z = 1) :
    ∃ e : ZMod 3, z = integralLetter e := by
  rcases z with ⟨a,b⟩
  simp [QuadraticAlgebra.norm_def] at hn
  have ha : -1 ≤ a ∧ a ≤ 1 := by
    constructor <;> by_contra! h <;>
      nlinarith [sq_nonneg (a-2*b),sq_nonneg (a+2),sq_nonneg (a-2)]
  have hb : -1 ≤ b ∧ b ≤ 1 := by
    constructor <;> by_contra! h <;> nlinarith [sq_nonneg (b-2*a),sq_nonneg (b+2),sq_nonneg (b-2)]
  rcases ha with ⟨ha₁,ha₂⟩
  rcases hb with ⟨hb₁,hb₂⟩
  interval_cases a <;> interval_cases b <;>
    first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩ |
      (exfalso; revert hn hz; decide +kernel)

private theorem norms (a : Word n) (x : ZMod n → IntegralEisenstein) (h : Factor a x)
    (hx : ∀ j, residue (x j) ≠ 0) : ∀ j, (x j).norm = 1 := by
  have total := h 0
  simp [integralLag_zero, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star] at total
  have e : (∑ j, (x j).norm) = (n:ℤ) := by
    have eE : (n:IntegralEisenstein) + ((∑ j, (x j).norm : ℤ):IntegralEisenstein) =
        2*(n:IntegralEisenstein) := by
      push_cast
      exact total
    have ie : (n:ℤ) + (∑ j, (x j).norm) = 2*(n:ℤ) := by exact_mod_cast eE
    omega
  have all : (∑ j, ((x j).norm-1)) = 0 := by
    rw [sum_sub_distrib,e]
    simp
  intro j
  have nonneg (i : ZMod n) : 0 ≤ (x i).norm - 1 := sub_nonneg.mpr (positive_norm (hx i))
  have := (sum_eq_zero_iff_of_nonneg (fun i _ => nonneg i)).mp all j (mem_univ _)
  omega

end Census.TernaryFactor

namespace Census.IntegralMates

/-- An integral complement whose coefficients are all 1 modulo 1 − ω is a mate. -/
theorem uniformResidue {n : ℕ} [NeZero n] (a : Word n) (x : ZMod n → IntegralEisenstein)
    (h : TernaryFactor.Factor a x) (r : ∀ j, TernaryFactor.residue (x j) = 1) :
    ∃ b : Word n, Pair a b ∧ ∀ j, x j = integralLetter (b j) := by
  have nrm := TernaryFactor.norms a x h (fun j => by rw [r]; decide)
  choose b hb using fun j => TernaryFactor.positive_letter (x j) (nrm j) (r j)
  refine ⟨b,(TernaryMate.native_iff a b).mp ?_, hb⟩
  intro s hs
  have g := h s
  simp only [hs,ite_false,hb] at g
  exact g

end Census.IntegralMates

namespace Census.TernaryFactor

open Finset
open scoped BigOperators QuadraticAlgebra

variable {n : ℕ} [NeZero n]

private theorem neg_factor (a : Word n) (x : ZMod n → IntegralEisenstein) (h : Factor a x) :
    Factor a (fun j => -x j) := by
  intro s
  simpa using h s

private theorem flat_residue (a : Word n) (x : ZMod n → IntegralEisenstein)
    (h : Factor a x) (hn : (n:F) = -1) :
    ∀ s, ∑ j, reduction (x j) * reduction (x (j-s)) = 2 := by
  intro s
  have target : reduction (if -s=0 then 2*(n:IntegralEisenstein) else -2) = 1 := by
    split_ifs
    · rw [map_mul,map_ofNat,map_natCast,hn]
      decide
    · rw [map_neg,map_ofNat]
      decide
  have g := congrArg reduction (h (-s))
  rw [target] at g
  simp only [map_add,integralLag,map_sum,map_mul,reduction_star,reduction_letter,mul_one,
    sum_const,card_univ,ZMod.card,nsmul_eq_mul,hn,← sub_eq_add_neg] at g
  linear_combination g

private theorem from_flat (a : Word n) (x : ZMod n → IntegralEisenstein)
    (hx : Factor a x) (hn : (n:F) = -1)
    (same : ∀ j, reduction (x j) = reduction (x 0)) : Physical a x := by
  have flat := flat_residue a x hx hn
  have ne : reduction (x 0) ≠ 0 := by
    intro zero
    have eq := flat 0
    have zz (j : ZMod n) : reduction (x j) = 0 := (same j).trans zero
    exact (by decide : (0:F) ≠ 2) (by simpa only [zz,zero_mul,sum_const_zero] using eq)
  have unit : reduction (x 0) = 1 ∨ reduction (x 0) = -1 :=
    (by decide : ∀ r : F, r ≠ 0 → r = 1 ∨ r = -1) _ ne
  rcases unit with pos | neg
  · obtain ⟨b,p,w⟩ := IntegralMates.uniformResidue a x hx (fun j => (same j).trans pos)
    exact ⟨b,p,Or.inl w⟩
  · have rez (j : ZMod n) : residue (-x j) = 1 := by
      change reduction (-x j) = 1
      rw [map_neg,same,neg,neg_neg]
    obtain ⟨b,p,w⟩ := IntegralMates.uniformResidue a _ (neg_factor a x hx) rez
    exact ⟨b,p,Or.inr (fun j => neg_eq_iff_eq_neg.mp (w j))⟩

private theorem intrinsic (d : ℕ) (hn : (n:F) = -1) (hd : 0 < d)
    (hp : (3 : ZMod n)^d = -1) (a : Word n) (x : ZMod n → IntegralEisenstein)
    (hx : Factor a x) : Physical a x :=
  from_flat a x hx hn (constant_of_flat _ d hd hp 2 (flat_residue a x hx hn))

private theorem reflected (hn : (n:F) = -1) (a : Word n)
    (x : ZMod n → IntegralEisenstein) (hx : Factor a x)
    (center : ZMod n) (hr : ∀ j, residue (x (center-j)) = residue (x j)) : Physical a x :=
  from_flat a x hx hn (flat_reflection _ 2 hn (flat_residue a x hx hn) center hr)

/-- An integral complement whose coefficients all have residue one is a ternary mate. At a
length n ≡ 2 (mod 3), an integral complement is a ternary mate up to a common sign when its
residues are invariant under a reflection, or when 3^d ≡ −1 (mod n) for some d > 0. At length
50 a word has a ternary mate exactly when it has an integral complement. -/
theorem factorReconstruction : FactorReconstruction := by
  refine ⟨fun _ _ => IntegralMates.uniformResidue, fun _ _ => reflected, fun _ _ => intrinsic, ?_⟩
  intro a
  constructor
  · rintro ⟨b,h⟩
    exact ⟨fun j => integralLetter (b j), pair_integralLag h⟩
  · rintro ⟨x,h⟩
    obtain ⟨b,p,_⟩ := intrinsic 10 (by decide) (by decide) (by decide) a x h
    exact ⟨b,p⟩

end Census.TernaryFactor
