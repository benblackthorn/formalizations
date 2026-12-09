module

public import NativeCorrelation
public import ScalarTimeStatement

public section

namespace Census.TimeNorm

open Finset
open scoped BigOperators QuadraticAlgebra

variable {n : ℕ} [NeZero n]

private theorem comm (f g : Series n) : conv f g = conv g f := by
  funext r
  unfold conv
  rw [← Equiv.sum_comp (Equiv.subLeft r) (fun j => g j * f (r-j))]
  simp [mul_comm]

private theorem assoc (f g h : Series n) : conv (conv f g) h = conv f (conv g h) := by
  funext r
  unfold conv
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← Equiv.sum_comp (Equiv.addLeft j) (fun k => f j * g (k-j) * h (r-k))]
  apply sum_congr rfl
  intro k _
  change f j * g (j+k-j) * h (r-(j+k)) = _
  rw [add_sub_cancel_left]
  rw [show r-(j+k) = r-j-k by abel, mul_assoc]

private theorem rev_conv (f g : Series n) : rev (conv f g) = conv (rev f) (rev g) := by
  funext r
  unfold rev conv
  rw [← Equiv.sum_comp (Equiv.neg (ZMod n)) (fun j => f j * g (-r-j))]
  apply sum_congr rfl
  intro j _
  change f (-j) * g (-r- -j) = _
  rw [show -r- -j = -(r-j) by abel]

private theorem cj_conv (f g : Series n) : cj (conv f g) = conv (cj f) (cj g) := by
  funext r
  simp [cj,conv,star_mul,mul_comm]

omit [NeZero n] in
private theorem rev_rev (f : Series n) : rev (rev f) = f := by funext i; simp [rev]
omit [NeZero n] in
private theorem cj_cj (f : Series n) : cj (cj f) = f := by funext i; simp [cj]

private theorem conv_sum (f g : Series n) : ∑ r, conv f g r = (∑ r, f r) * ∑ r, g r := by
  unfold conv
  rw [sum_comm, sum_mul]
  apply sum_congr rfl
  intro j _
  rw [← mul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.subRight j) g

private theorem rev_sum (f : Series n) : ∑ r, rev f r = ∑ r, f r :=
  Equiv.sum_comp (Equiv.neg (ZMod n)) f

private theorem cj_sum (f : Series n) : ∑ r, cj f r = star (∑ r, f r) := by simp [cj]

private theorem factor (u : Series n) :
    conv (conv u (cj u)) (rev (conv u (cj u))) = conv (corr u) (rev (corr u)) := by
  unfold corr
  rw [rev_conv,rev_conv,rev_rev]
  calc
    _ = conv u (conv (cj u) (conv (rev u) (rev (cj u)))) := assoc _ _ _
    _ = conv u (conv (rev (cj u)) (conv (rev u) (cj u))) := by
      rw [comm (cj u) (conv (rev u) (rev (cj u))), comm (rev u) (rev (cj u)),
        assoc]
    _ = _ := (assoc _ _ _).symm

private theorem scalar_integral (u : Series n) (r : ZMod n) :
    ((conv u (cj u) r).re : E) = conv u (cj u) r := by
  have h : cj (conv u (cj u)) = conv u (cj u) := by rw [cj_conv,cj_cj,comm]
  have hi := congrArg QuadraticAlgebra.im (congrFun h r)
  change (star (conv u (cj u) r)).im = _ at hi
  rcases hv : conv u (cj u) r with ⟨x,y⟩
  rw [hv] at hi
  simp [QuadraticAlgebra.star_mk] at hi
  have hy : y = 0 := by omega
  subst y
  ext <;> simp

private def mass (m : ℤ) : E := ⟨-2*m,-m⟩
private def lam : E := ⟨1,-1⟩

omit [NeZero n] in
private theorem letters (w : Word n) (i : ZMod n) :
    integralLetter (w i) = 1+lam*reduced w i := by
  unfold integralLetter reduced
  split_ifs <;> ext <;> norm_num [lam]

private theorem reduced_sum {m : ℤ} (hn : (n:ℤ) = 3*m-1) (w : Word n)
    (hw : ∑ j, integralLetter (w j) = -1) :
    ∑ j, reduced w j = mass m := by
  simp_rw [letters w] at hw
  rw [sum_add_distrib, ← mul_sum] at hw
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one] at hw
  generalize (∑ j, reduced w j) = z at hw ⊢
  rcases z with ⟨x,y⟩
  have h₁ := congrArg QuadraticAlgebra.re hw
  have h₂ := congrArg QuadraticAlgebra.im hw
  norm_num [lam] at h₁ h₂
  ext <;> simp [mass] <;> omega

private theorem corr_native {m : ℤ} (hn : (n:ℤ) = 3*m-1) (w : Word n)
    (hw : ∑ j, integralLetter (w j) = -1) (s : ZMod n) :
    integralLag w (-s) = 3*corr (reduced w) s - ((n:E)+2) := by
  let u := reduced w
  have massu : ∑ j, u j = mass m := reduced_sum hn w hw
  have sm : (∑ j, star (u (j-s))) = star (mass m) := by
    change (∑ j, cj u (j-s)) = _
    exact (Equiv.sum_comp (Equiv.subRight s) (cj u)).trans ((cj_sum u).trans (congrArg star massu))
  have normlam : lam * star lam = 3 := by ext <;> norm_num [lam,QuadraticAlgebra.star_mk]
  have lin : (n:E)+lam*mass m+star lam*star (mass m) = -((n:E)+2) := by
    ext <;> norm_num [lam,mass,QuadraticAlgebra.star_mk] <;> omega
  have term (j : ZMod n) : integralLetter (w j) * star (integralLetter (w (j+ -s))) =
      1+lam*u j+star lam*star (u (j-s))+3*(u j*star (u (j-s))) := by
    rw [letters,letters,star_add,star_one,star_mul,← sub_eq_add_neg]
    change (1+lam*u j)*(1+star (u (j-s))*star lam) = _
    rw [← normlam]
    ring
  have cf : corr u s = ∑ j, u j * star (u (j-s)) := by
    unfold corr conv rev cj
    simp only [neg_sub]
  unfold integralLag
  simp_rw [term]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,massu,sm]
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one]
  rw [lin, ← cf]
  ring

private theorem complement {m : ℤ} (hn : (n:ℤ) = 3*m-1) (a b : Word n)
    (ha : ∑ j, integralLetter (a j) = -1)
    (hb : ∑ j, integralLetter (b j) = -1) (hp : Pair a b) (s : ZMod n) :
    corr (reduced b) s - 2*(m:E) = residualSeries m a s := by
  have native : integralLag a (-s)+integralLag b (-s) = if s=0 then 2*(n:E) else -2 := by
    by_cases hs : s = 0
    · subst s
      have unit (j : ZMod 3) : integralLetter j * star (integralLetter j) = 1 := by
        unfold integralLetter
        split_ifs <;> ext <;> norm_num [QuadraticAlgebra.star_mk]
      simp [integralLag,unit]
      ring
    · simp only [hs,ite_false]
      exact (TernaryMate.native_iff a b).mpr hp (-s) (neg_ne_zero.mpr hs)
  rw [corr_native hn a ha,corr_native hn b hb] at native
  unfold residualSeries
  by_cases hs : s=0 <;> simp only [hs,ite_true,ite_false] at native ⊢ <;>
    (have h₁ := congrArg QuadraticAlgebra.re native
     have h₂ := congrArg QuadraticAlgebra.im native
     apply QuadraticAlgebra.ext <;> norm_num at h₁ h₂ ⊢ <;> omega)

private theorem centered (f : Series n) (c : E) (r : ZMod n) :
    conv (fun i => f i-c) (rev (fun i => f i-c)) r =
    conv f (rev f) r - 2*c*(∑ i, f i) + (n:E)*c*c := by
  unfold conv rev
  simp only [neg_sub]
  have each (i : ZMod n) : (f i-c)*(f (i-r)-c) =
      f i*f (i-r)-c*f i-c*f (i-r)+c*c := by ring
  simp_rw [each]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum]
  have shifted : (∑ i, f (i-r)) = ∑ i, f i := Equiv.sum_comp (Equiv.subRight r) f
  rw [shifted]
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  ring

private theorem self_norm {m : ℤ} (hn : (n:ℤ) = 3*m-1) (b : Word n)
    (hb : ∑ j, integralLetter (b j) = -1) :
    MatchesProfile m b (fun i => corr (reduced b) i - 2*(m:E)) := by
  let u := reduced b
  let v := conv u (cj u)
  have vm : ∑ i, v i = 3*(m:E)^2 := by
    change ∑ i, conv (reduced b) (cj (reduced b)) i = _
    rw [conv_sum,cj_sum,reduced_sum hn b hb]
    ext <;> norm_num [mass,QuadraticAlgebra.star_mk,pow_two] <;> ring
  have fm : ∑ i, corr u i = 3*(m:E)^2 := by
    unfold corr
    rw [conv_sum,rev_sum,cj_sum,reduced_sum hn b hb]
    ext <;> norm_num [mass,QuadraticAlgebra.star_mk,pow_two] <;> ring
  have yi (i : ZMod n) : (scalarRow m b i : E) = v i-(m:E) := by
    unfold scalarRow
    push_cast
    rw [scalar_integral]
  constructor
  · have e : ((∑ i, scalarRow m b i : ℤ) : E) = (m:E) := by
      push_cast
      simp_rw [yi]
      rw [sum_sub_distrib, vm]
      simp [nsmul_eq_mul]
      have e : (n:E) = 3*(m:E)-1 := by exact_mod_cast hn
      rw [e]; ring
    exact_mod_cast e
  · intro r
    have eq : (↑(∑ i, scalarRow m b i * scalarRow m b (i-r)) : E) =
        conv (fun i => v i-(m:E)) (rev (fun i => v i-(m:E))) r := by
      push_cast
      simp_rw [yi]
      simp [conv,rev]
    rw [eq,centered,centered,vm,fm,show conv v (rev v) = _ from factor u]
    have e : (n:E) = 3*(m:E)-1 := by exact_mod_cast hn
    rw [e]; ring

/-- A word supplies its own integer norm. Its mate prescribes the same profile. -/
theorem scalarTimeNorm : ScalarTimeIdentity := by
  intro n inst m hn
  refine ⟨self_norm hn, ?_⟩
  intro a b ha hb hp
  rw [show residualSeries m a = fun i => corr (reduced b) i-2*(m:E) from
    funext (fun i => (complement hn a b ha hb hp i).symm)]
  exact self_norm hn b hb


private theorem corr_product (f g : Series n) : corr (conv f g) = conv (corr f) (corr g) := by
  unfold corr
  rw [cj_conv,rev_conv,assoc,assoc]
  congr 1
  rw [← assoc, comm g (rev (cj f)),assoc]

private theorem energy_lag (f : Series n) : corr f 0 = (energy f : E) := by
  unfold corr conv rev cj energy
  push_cast
  apply sum_congr rfl
  intro j _
  simp only [zero_sub,neg_neg]
  exact (QuadraticAlgebra.algebraMap_norm_eq_mul_star _).symm

private theorem energy_nonnegative (f : Series n) : 0 ≤ energy f := by
  apply sum_nonneg
  intro i _
  rcases f i with ⟨a,b⟩
  simp [QuadraticAlgebra.norm_def]
  nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg (a-b)]

/-- A zero-sum convolution probe bounds the energy of each individual word of a pair. -/
theorem probeBound (a b : Word n) (v : Series n) (hv : ∑ j, v j = 0) (hp : Pair a b) :
    energy (conv (lettersOf a) v) ≤ 2*(n+1 : ℤ)*energy v := by
  have masszero : ∑ s, corr v (-s) = 0 := by
    change ∑ s, rev (corr v) s = 0
    rw [rev_sum]
    unfold corr
    rw [conv_sum,hv,zero_mul]
  have native (s : ZMod n) : corr (lettersOf a) s + corr (lettersOf b) s =
      (if s=0 then 2*((n:E)+1) else 0) - 2 := by
    have id (w : Word n) : corr (lettersOf w) s = integralLag w (-s) := by
      simp only [corr,conv,lettersOf,rev,cj,integralLag,neg_sub]
      simp only [sub_eq_add_neg]
    rw [id,id]
    by_cases h : s=0
    · subst s
      have unit (j : ZMod 3) : integralLetter j * star (integralLetter j) = 1 := by
        unfold integralLetter
        split_ifs <;> ext <;> norm_num [QuadraticAlgebra.star_mk]
      simp [integralLag,unit]
      ring
    · simp only [h,ite_false,zero_sub]
      exact (TernaryMate.native_iff a b).mpr hp (-s) (neg_ne_zero.mpr h)
  have pooled : (energy (conv (lettersOf a) v) : E) + (energy (conv (lettersOf b) v) : E) =
      2*((n:E)+1)*energy v := by
    rw [← energy_lag,← energy_lag,corr_product,corr_product]
    simp only [conv,zero_sub,← sum_add_distrib,← add_mul,native]
    simp_rw [sub_mul,ite_mul,zero_mul]
    rw [sum_sub_distrib, ← mul_sum,masszero,mul_zero,sub_zero]
    simp [energy_lag]
  have sum_int : energy (conv (lettersOf a) v) + energy (conv (lettersOf b) v) =
      2*((n:ℤ)+1)*energy v := by exact_mod_cast pooled
  have := energy_nonnegative (conv (lettersOf b) v)
  omega

end Census.TimeNorm
