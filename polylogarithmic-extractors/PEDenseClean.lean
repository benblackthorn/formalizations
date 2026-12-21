module

public import PEDenseIsolated

public section
noncomputable section

/-! # The moment estimate for weighted rational tests -/

section

namespace PolylogExtractors.Dense.RatTest
open Polynomial Finset Classical

variable {F X Y : Type} [Field F] [Fintype F] [CharP F 2] [Fintype X] [Fintype Y]
  {ν d p t h k s : ℕ} {μ : X → ℝ} {η : Y → ℝ} {ι : Y → F}
  {a : X → ℝ} {b : Y → ℝ} {u : X → F → ℝ} {K : X → Term F} {pole : X → F}

def candidates (a : X → ℝ) (K : X → Term F) (pole : X → F) (y : X) : Finset X :=
  univ.filter fun x => a x ≠ 0 ∧ ¬ (K y).Regular (pole x)

omit [CharP F 2] in
theorem candidates_card (hm : Model ν d a u K pole)
    (hp : ∀ z, (univ.filter fun x => a x ≠ 0 ∧ pole x = z).card ≤ s) (y : X) :
    (candidates a K pole y).card ≤ d*s := by
  let R := univ.filter fun z => ¬ (K y).Regular z
  have hr : R.card ≤ d := by
    refine le_trans (card_le_degree_of_subset_roots (p := (K y).den) ?_) (hm.degree y).2
    exact fun z hz => (mem_roots (K y).nz).mpr (not_not.mp (mem_filter.mp hz).2)
  let C := fun z => univ.filter fun x => a x ≠ 0 ∧ pole x = z
  have sub : candidates a K pole y ⊆ R.biUnion C := by
    intro x hx
    obtain ⟨ha,hz⟩ := (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨pole x, mem_filter.mpr ⟨mem_univ _,hz⟩,
      mem_filter.mpr ⟨mem_univ _,ha,rfl⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum fun z (_ : z ∈ R) => hp z).trans ?_
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ hr

theorem tests (hQ : Fintype.card F = 2^ν) (hi : Function.Injective ι)
    (hμ : Source μ h) (hη : Source η k) (ha : Weight a) (hb : Weight b)
    (hu : ∀ x, Weight (u x)) (hm : Model ν d a u K pole)
    (hS : ∀ z, (univ.filter fun x => a x ≠ 0 ∧ pole x = z).card ≤ s)
    (hp : p = t + t) (hd : 1 ≤ p*d) (hc : p*((d*s:ℕ):ℝ)/2^h ≤ 1) :
    |∑ x, ∑ y, μ x * η y * (a x * u x (ι y) * b y)|^p ≤
      (1/(2:ℝ)^k)*(86*(Weil.root ν:ℝ)*(p*d) +
        2^ν * (2^(p+1)*(p*((d*s:ℕ):ℝ)/2^h)^t)) := by
  have e : (Fintype.card F : ℝ) = 2^ν := by exact_mod_cast hQ
  rw [← e]
  refine Moment.comparison hμ hη hi hb (M := fun x y => a x * u x y) ?_ hp
    (candidates_card hm hS) hc (by positivity) (good hQ hd ha hu hm ?_)
  · intro x y
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ha x)).trans (hu x y)
  · intro x y hax hn
    by_contra he
    exact hn (mem_filter.mpr ⟨mem_univ _,hax,he⟩)

end PolylogExtractors.Dense.RatTest

end

/-! ## Taking the absolute moment root -/

section

namespace PolylogExtractors.Dense.RatTest
open Finset

namespace Budget
variable {n ν h k a G p d s t : ℕ}

theorem poly (hp : p ≤ 34*n) (hd : d ≤ n^8) : 86*(p:(ℝ))*d ≤ 2^(10*scale n) := by
  have hs : 86*34 ≤ 2^scale n :=
    le_trans (by decide : 86*34 ≤ 2^20) (Nat.pow_le_pow_right (by decide) (by unfold scale;omega))
  have hn : n ≤ 2^scale n := (show n ≤ 2*n by omega).trans
    ((Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right
      (by decide) (by unfold scale;omega)))
  have hx : 86*p*d ≤ 2^(10*scale n) := by
    calc
      _ ≤ 86*(34*n)*n^8 := by gcongr
      _ = 86*34*n^9 := by ring
      _ ≤ 2^scale n*(2^scale n)^9 := by gcongr
      _ = 2^(10*scale n) := by rw [← pow_mul, ← pow_add];congr 1;omega
  exact_mod_cast hx

theorem poly' (hp : p ≤ 34*n) (hd : d*s ≤ n^8) :
    p*((d*s:ℕ):ℝ) ≤ 2^(10*scale n) :=
  le_trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 86))
    (by positivity)) (poly hp hd)

theorem small (b : Budget n ν h k a G) (hp : p ≤ 34*n) (hd : d*s ≤ n^8) :
    p*((d*s:ℕ):ℝ)/2^h ≤ 1 := by
  rw [div_le_iff₀ (by positivity),one_mul]
  exact (poly' hp hd).trans (pow_le_pow_right₀ (by norm_num) (by have := b.large; omega))

theorem take_root {r A B : ℝ} (hp : 1 ≤ p)
    (ha : A * 2^(a*p+1) ≤ 2^k) (hb : B * 2^(a*p+1) ≤ 2^k)
    (hm : r^p ≤ (1/(2:ℝ)^k)*(A+B)) : r ≤ 1/(2:ℝ)^a := by
  apply le_of_pow_le_pow_left₀ (Nat.ne_of_gt hp) (by positivity)
  rw [div_pow,one_pow,← pow_mul]
  refine hm.trans ?_
  rw [one_div, inv_mul_le_iff₀ (by positivity),mul_one_div,le_div_iff₀ (by positivity)]
  rw [pow_succ] at ha hb
  linarith

theorem second_term (b : Budget n ν h k a G) (hp : p ≤ 34*n) (hd : d*s ≤ n^8)
    (he : p=t+t) (ht : 16*n ≤ h*t) :
    (2:ℝ)^ν * (2^(p+1)*(p*((d*s:ℕ):ℝ)/2^h)^t) * 2^(a*p+1) ≤ 2^k := by
  have hm : (p*((d*s:ℕ):ℝ))^t ≤ 2^(10*scale n*t) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (poly' hp hd) _
  rw [div_pow, ← mul_div_assoc,← mul_div_assoc,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hm (by positivity)) (by positivity)) (by positivity)) ?_
  rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by have := b.second he ht; omega)

end Budget

end PolylogExtractors.Dense.RatTest

end

/-! ## One dense input, polynomially many poles -/

section

namespace PolylogExtractors.Dense.RatTest
open Polynomial Finset Classical

variable {F X Y : Type} [Field F] [Fintype F] [CharP F 2] [Fintype X] [Fintype Y]
  {n ν d h k s A G : ℕ} {μ : X → ℝ} {η : Y → ℝ} {ι : Y → F}
  {a : X → ℝ} {b : Y → ℝ} {u : X → F → ℝ} {K : X → Term F} {pole : X → F}

theorem weighted (hQ : Fintype.card F = 2^ν) (hi : Function.Injective ι)
    (hμ : Source μ h) (hη : Source η k) (ha : Weight a) (hb : Weight b)
    (hu : ∀ x, Weight (u x)) (hm : Model ν d a u K pole)
    (hS : ∀ z, (univ.filter fun x => a x ≠ 0 ∧ pole x = z).card ≤ s)
    (hB : Budget n ν h k A G) (hd : 1 ≤ d) (hs : 1 ≤ s) (hsd : d*s ≤ n^8) :
    |∑ x, ∑ y, μ x * η y * (a x * u x (ι y) * b y)| ≤ 1/(2:ℝ)^A := by
  obtain ⟨t,p,ht,he,hp,hp',ht'⟩ := hB.choose
  have hpp : 1 ≤ p := by omega
  refine Budget.take_root hpp ?_ (hB.second_term hp hsd he ht')
    (tests hQ hi hμ hη ha hb hu hm hS he (Nat.mul_pos hpp hd) (hB.small hp hsd))
  have hm' := Budget.poly hp ((Nat.le_mul_of_pos_right _ hs).trans hsd)
  rw [Weil.root,Nat.cast_pow,Nat.cast_ofNat, mul_comm 86, mul_assoc (2^_), ← mul_assoc 86]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm' (by positivity))
    (by positivity)).trans ?_
  rw [← pow_add, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (hB.first hp')

end PolylogExtractors.Dense.RatTest

end

/-! ## A product of projected signs as a single trace -/

section

namespace PolylogExtractors.Dense.Seed
open Binary RatTest Polynomial Finset Classical

variable {v : View} {J : Type} [Fintype J] [DecidableEq J] {d m D : ℕ}

/-- All the reciprocal denominators, evaluated at a single common field argument. -/
abbrev Tests (v : View) (J : Type) (m : ℕ) := J → Fin m → Term v.F

@[expose] def values (d : ℕ) (T : Tests v J m) (z : v.F) (j : J) :=
  raw v d (fun i => (T j i).val z)

@[expose] def combine (c : J → v.F) (T : Tests v J m) : Term v.F :=
  Term.bulk (fun k : J × Fin m => Term.reciprocal (c k.1) (T k.1 k.2))

theorem combine_deg {T : Tests v J m} (c : J → v.F) (h : ∀ j i, (T j i).Deg D) :
    (combine c T).Deg (Fintype.card J*m*D) := by
  simpa only [combine,Fintype.card_prod, Fintype.card_fin] using
    Term.bulk_deg (f:=fun k : J × Fin m => Term.reciprocal (c k.1) (T k.1 k.2))
      (fun k => Term.reciprocal_deg _ (h _ _))

theorem combine_phase {c : J → v.F} {ξ : J → Word d} {T : Tests v J m}
    (hc : ∀ j z, phase (ξ j) (window d 0 (v.coord z)) = χ v.len (c j*z))
    {z : v.F} (hz : (combine c T).Regular z) :
    ∏ j, phase (ξ j) (values d T z j) = χ v.len ((combine c T).val z) := by
  unfold combine at hz ⊢
  rw [Term.value hz,Fintype.sum_prod_type,chi_sum v.card]
  refine prod_congr rfl fun j _ => ?_
  unfold values raw
  rw [hc,mul_sum]
  simp only [Term.reciprocal_val]

omit [DecidableEq J] in
theorem joint_weight (ξ : J → Word d) (T : Tests v J m) :
    Weight (fun z => ∏ j, phase (ξ j) (values d T z j)) := by
  intro z
  rw [abs_prod]
  simp [Fourier.abs_phase]

end PolylogExtractors.Dense.Seed

end

/-! ## Keeping one pole after all competing evaluations -/

section

namespace PolylogExtractors.Dense.Seed
open Binary RatTest Polynomial Finset Classical

variable {v : View} {U J : Type} [Fintype J] [DecidableEq J] {m D : ℕ}
  {j₀ : J} {T : U → Tests v J m} {p : U → Fin m → v.F} {a : U → ℝ}

/-- A surviving primary pole and an injective decoding at each fixed index. -/
structure Survival (T : U → Tests v J m) (p : U → Fin m → v.F)
    (D : ℕ) (j₀ : J) (a : U → ℝ) : Prop where
  pos : 1 ≤ D
  size : 1 ≤ m
  degree : ∀ x j i, (T x j i).Deg D
  own : ∀ x i, T x j₀ i = Term.linear (p x i)
  decode : ∀ i, Function.Injective (fun x => p x i)
  distinct : ∀ x, Function.Injective (p x)
  survives : ∀ x, a x ≠ 0 → ∃ i, ∀ j, j ≠ j₀ → ∀ k,
    (T x j k).num = 0 ∨ eval (p x i) (T x j k).num ≠ 0

theorem Survival.exists_simple (H : Survival T p D j₀ a)
    {c : J → v.F} (hc : c j₀ ≠ 0) (x : U) :
    ∃ i, a x ≠ 0 → (combine c (T x)).Simple (p x i) := by
  by_cases ha : a x = 0
  · exact ⟨⟨0,H.size⟩,fun hn => absurd ha hn⟩
  obtain ⟨i,hi⟩ := H.survives x ha
  refine ⟨i,fun _ => ?_⟩
  unfold combine
  refine Term.simple (i:=(j₀,i)) ?_ ?_
  · rw [H.own]
    exact Term.linear_simple _ hc
  rintro ⟨j,k⟩ hj
  change (Term.reciprocal (c j) (T x j k)).Regular (p x i)
  by_cases e : j = j₀
  · subst j
    rw [H.own]
    exact Term.linear_regular _ ((H.distinct x).ne (fun h => hj (by rw [h])))
  exact (hi j e k).elim (fun h => Term.reciprocal_zero _ h _) (Term.reciprocal_regular _)

variable [Fintype U]

omit [Fintype J] [DecidableEq J] in
theorem Survival.fiber_size (H : Survival T p D j₀ a) (i : U → Fin m) (z : v.F) :
    (univ.filter fun x => a x ≠ 0 ∧ p x (i x) = z).card ≤ m := by
  rw [← Fintype.card_fin m, ← card_univ]
  refine card_le_card_of_injOn i (fun _ _ => mem_univ _) ?_
  intro x hx y hy e
  apply H.decode (i x)
  exact (mem_filter.mp hx).2.2.trans (by rw [e];exact (mem_filter.mp hy).2.2.symm)

end PolylogExtractors.Dense.Seed

end

/-! ## Exponential decay for the full product of parity tests -/

section

namespace PolylogExtractors.Dense.Seed
open Binary RatTest Polynomial Finset Classical

variable {v : View} {U Y J : Type} [Fintype J] [DecidableEq J] [Fintype U] [Fintype Y]
  {m D d n h k A G : ℕ} {j₀ : J} {T : U → Tests v J m} {p : U → Fin m → v.F}
  {μ : U → ℝ} {η : Y → ℝ} {ι : Y → v.F} {a : U → ℝ} {b : Y → ℝ}

omit [Fintype U] [Fintype Y] [Fintype J] [DecidableEq J] in
theorem coeff (v : View) (hd : d ≤ v.len) (ξ : J → Word d) (hξ : ξ j₀ ≠ 0) :
    ∃ c : J → v.F, c j₀ ≠ 0 ∧ ∀ j z, phase (ξ j) (window d 0 (v.coord z)) = χ v.len (c j*z) := by
  choose c hc law using fun j => multiplier (F:=v.F) v.card v.coord hd (ξ j)
  exact ⟨c,hc j₀ hξ,law⟩

theorem Survival.weighted (H : Survival T p D j₀ a) (hi : Function.Injective ι)
    (hμ : Source μ h) (hη : Source η k) (ha : Weight a) (hb : Weight b)
    (hB : Budget n v.len h k A G) (hd : d ≤ v.len) (hs : Fintype.card J*m*D*m ≤ n^8)
    (ξ : J → Word d) (hξ : ξ j₀ ≠ 0) :
    |∑ x, ∑ y, μ x * η y * (a x * (∏ j, phase (ξ j) (values d (T x) (ι y) j)) * b y)| ≤
      1/(2:ℝ)^A := by
  obtain ⟨c,hc,law⟩ := coeff v hd ξ hξ
  choose i hsimp using H.exists_simple (c:=c) hc
  let u (x : U) (z : v.F) := ∏ j, phase (ξ j) (values d (T x) z j)
  have hm : Model v.len (Fintype.card J*m*D) a u (fun x => combine c (T x))
      (fun x => p x (i x)) :=
    ⟨fun x => combine_deg c (H.degree x),hsimp,
      fun x _ _ hz => combine_phase (T:=T x) (c:=c) (ξ:=ξ) law hz⟩
  have hJ : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨j₀⟩
  exact RatTest.weighted (F:=v.F) (s:=m) (d:=Fintype.card J*m*D) (u:=u)
    (K:=fun x => combine c (T x)) (pole:=fun x => p x (i x)) v.card hi hμ hη ha hb
      (fun x => joint_weight ξ (T x))
    hm (H.fiber_size i) hB (Nat.mul_pos (Nat.mul_pos hJ H.size) H.pos) H.size hs

end PolylogExtractors.Dense.Seed

end

/-! ## Arbitrary separate weights and retained inputs -/

section

namespace PolylogExtractors.Dense.Seed
open Binary RatTest Spectrum Polynomial Finset Classical Tables

variable {v : View} {U Y J : Type} [Fintype J] [DecidableEq J] [Fintype U] [Fintype Y]
  {m D d n h k A G : ℕ} {j₀ : J} {T : U → Tests v J m} {p : U → Fin m → v.F}
  {μ : U → ℝ} {η : Y → ℝ} {ι : Y → v.F} {a : U → ℝ}

omit [Fintype U] [Fintype J] [DecidableEq J] in
theorem Survival.restrict (H : Survival T p D j₀ a)
    {b : U → ℝ} (hb : ∀ x, b x ≠ 0 → a x ≠ 0) : Survival T p D j₀ b :=
  ⟨H.pos,H.size,H.degree,H.own,H.decode,H.distinct,fun x hx => H.survives x (hb x hx)⟩

theorem Survival.bias (H : Survival T p D j₀ a) (hi : Function.Injective ι)
    (hμ : Source μ h) (hη : Source η k) (ha : Weight a)
    (hB : Budget n v.len h k A G) (hd : d ≤ v.len) (hs : Fintype.card J*m*D*m ≤ n^8) :
    Bias (fun x y => μ x*η y*a x) (fun x y => values d (T x) (ι y)) j₀ (1/(2:ℝ)^A) := by
  intro ξ hn u b hu hb
  have h' := H.restrict (b:=fun x => a x * u x) (fun _ h' => left_ne_zero_of_mul h')
  have e := h'.weighted hi hμ hη (Amplify.weight_mul ha hu) hb hB hd hs ξ hn
  refine le_trans (le_of_eq ?_) e
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  unfold ψ
  ring

omit [DecidableEq J] in
theorem transfer {Z Z' : U → Y → Vec J d} {W : U → Y → ℝ} {ε : ℝ}
    (H : Bias W Z j₀ ε) (h : ∀ x y, W x y ≠ 0 → Z x y = Z' x y) :
    Bias W Z' j₀ ε := by
  intro ξ hn
  have e : (fun x y => W x y * ψ ξ (Z' x y)) = (fun x y => W x y * ψ ξ (Z x y)) := by
    funext x y
    by_cases hw : W x y = 0
    · simp [hw]
    rw [h x y hw]
  rw [e]
  exact H ξ hn

end PolylogExtractors.Dense.Seed

end

/-! ## Removing spurious poles from constant maps -/

section

namespace PolylogExtractors.Dense.RatTest
open Polynomial Finset Classical

namespace Term
variable {F : Type} [Field F] {k : Term F} {D : ℕ}

@[expose] def Clean (k : Term F) := ∀ z, k.num = C z * k.den → k.den = 1
@[expose] def clean (k : Term F) : Term F :=
  if e : ∃ z, k.num = C z*k.den then ⟨C e.choose,1,one_ne_zero⟩ else k

theorem cleaned (k : Term F) : k.clean.Clean := by
  simp only [clean]
  split
  · exact fun _ _ => rfl
  · rename_i he
    exact fun z h => (he ⟨z,h⟩).elim

theorem clean_deg (hd : k.Deg D) : k.clean.Deg D := by
  rw [clean]
  split
  · simp [Deg]
  · exact hd

theorem clean_regular {z : F} (hz : k.Regular z) : k.clean.Regular z := by
  rw [clean]
  split
  · simp [Regular]
  · exact hz

theorem clean_val {z : F} (hz : k.Regular z) : k.clean.val z = k.val z := by
  rw [clean]
  split
  · rename_i he
    let y := he.choose
    have ey : k.num = C y*k.den := he.choose_spec
    change eval z (C y)/eval z 1 = eval z k.num/eval z k.den
    rw [ey,eval_mul,eval_one,div_one,mul_div_cancel_right₀ _ hz]
  rfl

theorem Clean.plus (h : k.Clean) (c : F) : (k.plus c).Clean := by
  intro z hz
  refine h (z-c) ?_
  change k.num+C c*k.den=C z*k.den at hz
  rw [map_sub,sub_mul,eq_sub_iff_add_eq]
  exact hz

@[expose] def Differs (k : Term F) (x : F) := k.num ≠ (X+C x)*k.den

@[expose] def hits {m : ℕ} (k : Term F) (x : F) (P : Fin m → F) : Finset (Fin m) :=
  univ.filter fun i => ∃ j,
    (k.plus (P j)).num ≠ 0 ∧ eval (x+P i) (k.plus (P j)).num = 0

theorem constant_hits {m : ℕ} {z : F} (P : Fin m → F) (x : F)
    (h : k.Clean) (hc : k.num = C z*k.den) : k.hits x P = ∅ := by
  refine eq_empty_of_forall_notMem fun i hi => ?_
  obtain ⟨j,hj,he⟩ := (mem_filter.mp hi).2
  have e : (k.plus (P j)).num = C (z+P j) := by
    simp only [Term.plus,hc,h z hc,mul_one,map_add]
  rw [e,eval_C] at he
  exact hj (by rw [e,he,map_zero])

end Term

end PolylogExtractors.Dense.RatTest

end
