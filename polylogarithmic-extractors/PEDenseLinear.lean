module

public import PEDenseClean

public section
noncomputable section

/-! # Moving the rational collision equation to a pole index -/

section

namespace PolylogExtractors.Dense.RatTest
open Polynomial Finset Classical

namespace Term

variable {F : Type} [Field F] [CharP F 2] {k : Term F} {D m L : ℕ} {x : F}

private theorem twice (p : F[X]) (x : F) : (p.comp (X+C x)).comp (X+C x) = p := by
  rw [comp_assoc, add_comp,X_comp,C_comp,add_assoc,← map_add,CharTwo.add_self_eq_zero,
    map_zero,add_zero,comp_X]

omit [CharP F 2] in
private theorem size (p : F[X]) (x : F) :
    (p.comp (X+C x)).natDegree ≤ p.natDegree := by
  rw [natDegree_comp,natDegree_X_add_C,mul_one]

theorem hits_bound {P : Fin m → F} (hs : Poles.Sparse D L P)
    (hd : k.Deg D) (hc : k.Clean) (hx : k.Differs x) : (k.hits x P).card ≤ L := by
  by_cases h : ∃ z, k.num = C z * k.den
  · obtain ⟨z,hz⟩ := h
    rw [constant_hits P x hc hz,card_empty]
    exact Nat.zero_le _
  let U := k.num.comp (X+C x)
  let W := k.den.comp (X+C x)
  have hw : W ≠ 0 := fun e => k.nz (by rw [← twice k.den x,show k.den.comp
    (X+C x) = 0 from e,zero_comp])
  have hu : ∀ z, U ≠ C z*W := by
    intro z hz
    apply h
    refine ⟨z,?_⟩
    have e := congrArg (fun p : F[X] => p.comp (X+C x)) hz
    simpa only [U,W,twice,C_mul_comp] using e
  have he : U ≠ X*W := by
    intro e
    apply hx
    have he' := congrArg (fun p : F[X] => p.comp (X+C x)) e
    simpa only [U,W,twice,mul_comp,X_comp] using he'
  refine le_trans (card_le_card ?_) (hs U W ((size ..).trans hd.1)
    ((size ..).trans hd.2) hw hu he)
  intro i hi
  obtain ⟨j,_,e⟩ := (mem_filter.mp hi).2
  refine mem_filter.mpr ⟨mem_univ _,j,?_⟩
  simp only [plus,eval_add,eval_mul,eval_C] at e
  simp only [U,W,eval_comp,eval_add,eval_X,eval_C,add_comm (P i) x]
  exact add_right_cancel (e.trans (CharTwo.add_self_eq_zero _).symm)

omit [CharP F 2] in
theorem Differs.few {Y : Type} {ι : Y → F} (hι : Function.Injective ι)
    (hd : k.Deg D) (hx : k.Differs x) {S : Finset Y}
    (he : ∀ y ∈ S, k.Regular (ι y) ∧ k.val (ι y) = x+ι y) : S.card ≤ D+1 := by
  rw [← card_image_of_injective _ hι]
  refine le_trans (card_le_degree_of_subset_roots (p:=k.num-(X+C x)*k.den) ?_)
    (natDegree_sub_le .. |>.trans (max_le (hd.1.trans (Nat.le_succ _))
      (natDegree_mul_le.trans ?_)))
  · intro u hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (show u ∈ S.image ι from hu)
    obtain ⟨h₁,h₂⟩ := he y hy
    rw [mem_roots (sub_ne_zero.mpr hx),IsRoot.def,eval_sub,eval_mul,eval_add,eval_X,eval_C,
      sub_eq_zero,add_comm]
    exact (div_eq_iff h₁).mp h₂
  rw [natDegree_X_add_C,add_comm]
  exact Nat.add_le_add_right hd.2 _

end Term

end PolylogExtractors.Dense.RatTest

end

/-! ## Selecting a pole outside every rival list -/

section

namespace PolylogExtractors.Dense.Seed
open Binary RatTest Spectrum Polynomial Finset Classical Tables

variable {v : View} {U I : Type} [Fintype I] {m D L : ℕ}
  {p : U → Fin m → v.F} {r : U → Tests v I m} {a : U → ℝ}

@[expose] def trial (p : U → Fin m → v.F) (r : U → Tests v I m)
    (x : U) : Tests v (Option I) m
  | none, k => Term.linear (p x k)
  | some j, k => r x j k

theorem avoid (hD : 1 ≤ D) (hm : Fintype.card I * L < m)
    (hr : ∀ x j i, (r x j i).Deg D) (hx : ∀ i, Function.Injective (fun x => p x i))
    (hp : ∀ x, Function.Injective (p x))
    (hh : ∀ x, a x ≠ 0 → ∀ j, (univ.filter fun i => ∃ k, (r x j k).num ≠ 0 ∧
      eval (p x i) (r x j k).num = 0).card ≤ L) :
    Survival (trial p r) p D none a := by
  refine ⟨hD,by omega,?_,fun _ _ => rfl,hx,hp,?_⟩
  · rintro x (_|j) i
    · exact Term.linear_deg hD _
    · exact hr _ _ _
  intro x ha
  let S (j : I) := univ.filter fun i => ∃ k, (r x j k).num ≠ 0 ∧
    eval (p x i) (r x j k).num = 0
  have small : (univ.biUnion S).card < (univ : Finset (Fin m)).card := by
    refine lt_of_le_of_lt (card_biUnion_le.trans (sum_le_sum fun j _ => hh x ha j)) ?_
    simpa using hm
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card small
  refine ⟨i,?_⟩
  rintro (_|j) hj k
  · exact (hj rfl).elim
  change (r x j k).num = 0 ∨ _
  exact or_iff_not_imp_left.mpr fun h₁ h₂ =>
    hi (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,k,h₁,h₂⟩⟩)

theorem sparse {P : Fin m → v.F} (hD : 1 ≤ D) (hm : Fintype.card I * L < m)
    (hP : Function.Injective P) (hs : Poles.Sparse D L P)
    {e : U → v.F} (he : Function.Injective e) {k : U → I → Term v.F}
    (hk : ∀ x j, (k x j).Deg D) (hc : ∀ x j, (k x j).Clean)
    (hd : ∀ x, a x ≠ 0 → ∀ j, (k x j).Differs (e x)) :
    Survival (trial (fun x i => e x+P i) (fun x j i => (k x j).plus (P i)))
      (fun x i => e x+P i) D none a := by
  refine avoid hD hm (fun x j i => Term.plus_deg (hk x j) _)
    (fun i _ _ h => he (add_right_cancel h)) (fun x _ _ h => hP (add_left_cancel h)) ?_
  exact fun x hx j => Term.hits_bound hs (hk x j) (hc x j) (hd x hx j)

end PolylogExtractors.Dense.Seed

end

/-! ## Localizing separate products to an observation class -/

section

namespace PolylogExtractors.Dense.Spectrum
open Finset Classical Tables

variable {X Y I J : Type} [Fintype X] [Fintype Y]
  {d w : ℕ} {P : I → X → Y → Prop} {S : Set Y}
  {W : X → Y → ℝ} {ε : ℝ}

theorem filter_set (h : ∀ i, Level (P i) S w) (s : Finset I)
    (hs : ∀ x y, y ∉ S → W x y = 0) (H : Rect W ε) (he : 0 ≤ ε) :
    Rect (fun x y => if ∀ i ∈ s, P i x y then W x y else 0) (2^(s.card*w)*ε) := by
  induction s using Finset.induction_on with
  | empty => simpa using H
  | insert i s hi ih =>
    have g := (h i).rect (W:=fun x y => if ∀ k ∈ s, P k x y then W x y else 0)
      (fun x y hy => by simp [hs x y hy]) ih (by positivity)
    have e : (fun x y => if ∀ k ∈ insert i s, P k x y then W x y else (0:ℝ)) =
        (fun x y => if P i x y then (if ∀ k ∈ s, P k x y then W x y else 0) else 0) := by
      funext x y
      by_cases hp : P i x y <;> simp [hp]
    rw [e,card_insert_of_notMem hi,add_mul,one_mul,pow_add,mul_comm _ (2^w),mul_assoc]
    exact g

variable [Fintype I] [Fintype J] {j : J} {Z : X → Y → Vec J d} {ε' : ℝ}

omit [Fintype I] in
theorem Bias.mono (H : Bias W Z j ε) (he : ε ≤ ε') : Bias W Z j ε' :=
  fun ξ hξ u v hu hv => (H ξ hξ u v hu hv).trans he

theorem Bias.factors (H : Bias W Z j ε) (he : 0 ≤ ε)
    (h : ∀ i, Level (P i) S w) (hs : ∀ x y, y ∉ S → W x y = 0) :
    Bias (fun x y => if ∀ i, P i x y then W x y else 0) Z j (2^(Fintype.card I*w)*ε) := by
  intro ξ hξ
  have g := filter_set h univ (W:=fun x y => W x y * ψ ξ (Z x y))
    (fun x y hy => by simp [hs x y hy]) (H ξ hξ) he
  simpa [ite_mul] using g

omit [Fintype I] in
theorem Bias.near (H : Bias W Z j ε) {W' : X → Y → ℝ}
    (h : ∑ x, ∑ y, |W' x y - W x y| ≤ ε') : Bias W' Z j (ε+ε') := by
  intro ξ hξ u v hu hv
  let E (x : X) (y : Y) := u x*v y*ψ ξ (Z x y)*(W' x y-W x y)
  have e (x y) : u x*v y*(W' x y*ψ ξ (Z x y)) =
      u x*v y*(W x y*ψ ξ (Z x y)) + E x y := by unfold E;ring
  simp only [e,sum_add_distrib]
  refine (abs_add_le _ _).trans (add_le_add (H ξ hξ u v hu hv) ?_)
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ h)
  refine sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  unfold E
  rw [abs_mul,abs_mul,abs_phase,mul_one,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _)
    ((mul_le_of_le_one_left (abs_nonneg _) (hu x)).trans (hv y))

end PolylogExtractors.Dense.Spectrum

end

/-! ## The distinctness gate costs only the roots of nonidentities -/

section

namespace PolylogExtractors.Dense.Seed
open Binary RatTest Spectrum Polynomial Finset Classical Tables

variable {v : View} {U Y I : Type} [Fintype I] [Fintype U] [Fintype Y]
  {D h k : ℕ} {e : U → v.F} {ι : Y → v.F} {f : U → Y → I → v.F}
  {K : U → I → Term v.F} {μ : U → ℝ} {η : Y → ℝ}

@[expose] def active (e : U → v.F) (K : U → I → Term v.F) (x : U) : ℝ :=
  if ∀ j, (K x j).Differs (e x) then 1 else 0

@[expose] def gate (e : U → v.F) (ι : Y → v.F) (f : U → Y → I → v.F) (x : U) (y : Y) :=
  ∀ j, f x y j ≠ e x + ι y

structure Chart (D : ℕ) (K : U → I → Term v.F) (f : U → Y → I → v.F)
    (ι : Y → v.F) (η : Y → ℝ) : Prop where
  degree : ∀ x j, (K x j).Deg D
  clean : ∀ x j, (K x j).Clean
  law : ∀ x j y, η y ≠ 0 → (K x j).Regular (ι y) ∧ (K x j).val (ι y) = f x y j

omit [Fintype U] [Fintype Y] [Fintype I] in
theorem Chart.live (H : Chart D K f ι η) {x : U} {y : Y} (hy : η y ≠ 0)
    (hg : gate e ι f x y) : ∀ j, (K x j).Differs (e x) := by
  intro j h
  apply hg j
  obtain ⟨hz,hv⟩ := H.law x j y hy
  rw [← hv,Term.val,h,eval_mul,eval_add,eval_X,eval_C,mul_div_cancel_right₀ _ hz,add_comm]

omit [Fintype U] in
theorem Chart.failures (H : Chart D K f ι η) (hi : Function.Injective ι)
    {x : U} (ha : ∀ j, (K x j).Differs (e x)) :
    (univ.filter fun y => η y ≠ 0 ∧ ¬gate e ι f x y).card ≤ Fintype.card I*(D+1) := by
  let A (i : I) := univ.filter fun y => η y ≠ 0 ∧ f x y i = e x + ι y
  have hA (i) : (A i).card ≤ D+1 := by
    refine (ha i).few hi (H.degree x i) ?_
    intro y hy
    obtain ⟨h,h'⟩ := (mem_filter.mp hy).2
    obtain ⟨a,b⟩ := H.law x i y h
    exact ⟨a,b.trans h'⟩
  refine le_trans (card_le_card (t:=univ.biUnion A) ?_) (card_biUnion_le.trans ?_)
  · intro y hy
    obtain ⟨h,h'⟩ := (mem_filter.mp hy).2
    unfold gate at h'
    push Not at h'
    obtain ⟨i,e'⟩ := h'
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,h,e'⟩⟩
  exact (sum_le_sum fun i (_ : i ∈ (univ:Finset I)) => hA i).trans (by simp)

end PolylogExtractors.Dense.Seed

end

/-! ## The cost of dropping the coincidence tests -/

section

namespace PolylogExtractors.Dense.Seed
open Binary RatTest Spectrum Polynomial Finset Classical Tables

variable {v : View} {U Y I : Type} [Fintype I] [Fintype U] [Fintype Y]
  {D h k : ℕ} {e : U → v.F} {ι : Y → v.F} {f : U → Y → I → v.F}
  {K : U → I → Term v.F} {μ : U → ℝ} {η : Y → ℝ}

theorem Chart.cost (H : Chart D K f ι η) (hi : Function.Injective ι)
    (hμ : Source μ h) (hη : Source η k) :
    ∑ x, ∑ y, |(if gate e ι f x y then μ x * η y else 0) - μ x * η y * active e K x| ≤
      (Fintype.card I:ℝ) * ((D:ℝ)+1) / 2^k := by
  let r := (Fintype.card I:ℝ)*((D:ℝ)+1) / 2^k
  have he : (∑ x, μ x*r) = r := by rw [← sum_mul,hμ.2.1,one_mul]
  refine le_trans ?_ he.le
  refine sum_le_sum fun x _ => ?_
  by_cases hx : ∀ j, (K x j).Differs (e x)
  · let S := univ.filter fun y => η y ≠ 0 ∧ ¬ gate e ι f x y
    refine le_trans (b:=∑ _ ∈ S, μ x * (1/2^k)) ?_ ?_
    · unfold S
      rw [sum_filter]
      refine sum_le_sum fun y _ => ?_
      rw [active,ite_eq_left hx,mul_one]
      by_cases hg : gate e ι f x y
      · simp [hg]
      by_cases hy : η y = 0
      · simp [hy]
      rw [ite_eq_right hg,ite_eq_left (show η y ≠ 0 ∧ ¬gate e ι f x y from ⟨hy,
        hg⟩),zero_sub,abs_neg,
        abs_of_nonneg (mul_nonneg (hμ.1 x) (hη.1 y))]
      exact mul_le_mul_of_nonneg_left (hη.2.2 y) (hμ.1 x)
    rw [sum_const,nsmul_eq_mul,mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hμ.1 x)
    unfold r
    rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (by exact_mod_cast H.failures hi hx) (by positivity)
  have hr : 0 ≤ r := by unfold r; positivity
  refine le_trans (le_of_eq (sum_eq_zero fun y _ => ?_)) (mul_nonneg (hμ.1 x) hr)
  rw [active,ite_eq_right hx,mul_zero,sub_zero]
  by_cases hy : η y = 0
  · simp [hy]
  simp [show ¬gate e ι f x y from fun hg => hx (H.live hy hg)]

end PolylogExtractors.Dense.Seed

end

/-! ## The high moment bound on a rational part -/

section

namespace PolylogExtractors.Dense.Seed
open Binary RatTest Spectrum Polynomial Finset Classical Tables

variable {v : View} {U Y I : Type} [Fintype I] [Fintype U] [Fintype Y]
  {D h k : ℕ} {e : U → v.F} {ι : Y → v.F} {f : U → Y → I → v.F}
  {K : U → I → Term v.F} {μ : U → ℝ} {η : Y → ℝ}
variable {d n G A m L : ℕ}

@[expose] def pack {I : Type} (u : Word d) (w : I → Word d) : Vec (Option I) d
  | none => u
  | some j => w j

@[expose] def readout (d : ℕ) (P : Fin m → v.F) (z : v.F) :=
  raw v d (fun i => z+P i)

@[expose] def record (d : ℕ) (P : Fin m → v.F) (e : U → v.F) (ι : Y → v.F)
    (f : U → Y → I → v.F) (x : U) (y : Y) :=
  pack (readout d P (e x+ι y)) (fun j => readout d P (f x y j))

omit [Fintype U] [Fintype I] [Fintype Y] in
theorem Chart.agree (H : Chart D K f ι η) (P : Fin m → v.F) (x : U) (y : Y) (hy : η y ≠ 0) :
    values d (trial (fun x i => e x+P i) (fun x j i => (K x j).plus (P i)) x) (ι y) =
      record d P e ι f x y := by
  funext j
  cases j with
  | none =>
    simp only [record,pack,readout,values,trial,Term.linear_val,add_left_comm,add_assoc]
  | some j =>
    obtain ⟨hr,he⟩ := H.law x j y hy
    simp only [record,pack,readout,values,trial,Term.plus_val hr,he]

theorem Chart.rational [DecidableEq I] (H : Chart D K f ι η) (hi : Function.Injective ι)
    (hx : Function.Injective e) (hμ : Source μ h) (hη : Source η k)
    {P : Fin m → v.F} (hP : Function.Injective P) (hS : Poles.Sparse D L P)
    (hD : 1 ≤ D) (hm : Fintype.card I * L < m)
    (hB : Budget n v.len h k A G) (hd : d ≤ v.len)
    (hs : (Fintype.card I+1)*m*D*m ≤ n^8) :
    Bias (fun x y => if gate e ι f x y then μ x*η y else 0)
      (record d P e ι f) none (1/(2:ℝ)^A + Fintype.card I*((D:ℝ)+1)/2^k) := by
  have ha : Weight (active e K) := fun _ => by unfold active;split <;> simp
  have h0 : ∀ x, active e K x ≠ 0 → ∀ j, (K x j).Differs (e x) := by
    intro x hx'
    by_contra hn
    exact hx' (by rw [active,ite_eq_right hn])
  have q := sparse hD hm hP hS hx H.degree H.clean h0
  refine Bias.near ?_ (H.cost hi hμ hη)
  refine transfer (q.bias hi hμ hη ha hB hd (by rwa [Fintype.card_option])) ?_
  intro x y hxy
  exact H.agree P x y (fun hz => hxy (by rw [hz,mul_zero,zero_mul]))

end PolylogExtractors.Dense.Seed

end

/-! ## Complete tests whose input lines have distinct intercepts -/

section

namespace PolylogExtractors.Dense.Seed
open Binary RatTest Spectrum Polynomial Finset Classical Tables

variable {v : View} {U Y I : Type} [Fintype I] [Fintype U] [Fintype Y] [DecidableEq I]
  {h₀ k n G A m d : ℕ} {ι : Y → v.F} {p : U → Fin m → v.F} {q : U → I → Fin m → v.F}
  {μ : U → ℝ} {η : Y → ℝ} {ok : U → Prop} [DecidablePred ok]

@[expose] def straight (p : U → Fin m → v.F) (q : U → I → Fin m → v.F)
    (x : U) : Tests v (Option I) m :=
  trial p (fun u j i => Term.linear (q u j i)) x

omit [Fintype U] [Fintype I] [DecidableEq I] in
private theorem straight_survival (hm : 1 ≤ m)
    (hx : ∀ i, Function.Injective (fun x => p x i)) (hp : ∀ x, Function.Injective (p x))
    (h : ∀ x, ok x → ∃ i, ∀ j l, p x i ≠ q x j l) :
    Survival (straight p q) p 1 none (fun x => if ok x then 1 else 0) := by
  refine ⟨le_rfl, hm,?_,fun _ _ => rfl,hx,hp,?_⟩
  · rintro x (_|j) i <;> exact Term.linear_deg le_rfl _
  intro x h'
  obtain ⟨i,hi⟩ := h x (by_contra fun he => h' (ite_eq_right he))
  refine ⟨i,?_⟩
  rintro (_|j) hj l
  · exact (hj rfl).elim
  right
  change eval (p x i) (X-C (q x j l)) ≠ 0
  rw [eval_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr (hi j l)

theorem straight_bias (hm : 1 ≤ m)
    (hx : ∀ i, Function.Injective (fun x => p x i)) (hp : ∀ x, Function.Injective (p x))
    (h : ∀ x, ok x → ∃ i, ∀ j l, p x i ≠ q x j l) (hi : Function.Injective ι)
    (hμ : Source μ h₀) (hη : Source η k)
    (hB : Budget n v.len h₀ k A G) (hd : d ≤ v.len) (hs : (Fintype.card I+1)*m*m ≤ n^8) :
    Bias (fun x y => if ok x then μ x * η y else 0)
      (fun x y => pack (raw v d (fun i => ι y+p x i))
        (fun j => raw v d (fun i => ι y+q x j i))) none (1/(2:ℝ)^A) := by
  have hs' : Fintype.card (Option I)*m*1*m ≤ n^8 := by rwa [Fintype.card_option,mul_one]
  have hl := (straight_survival hm hx hp h).bias hi hμ hη (fun x => by dsimp only; split <;> simp)
    hB hd hs'
  have hw : (fun x y => if ok x then μ x * η y else (0:ℝ)) =
      (fun x y => μ x * η y * if ok x then (1:ℝ) else 0) := by
    funext x y; split <;> simp
  rw [hw]
  refine transfer hl ?_
  intro x y _
  funext j
  cases j <;> simp only [values,straight,trial,pack,Term.linear_val]

end PolylogExtractors.Dense.Seed

end
