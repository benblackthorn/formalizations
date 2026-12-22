module

public import PEExercisePeriodic
import PEInputSizes
import PEProofs

public section
noncomputable section

/-! # Two different directions of large rank on the periodic space and a kernel -/

section

namespace PolylogExtractors.Exercise.Directions
open Module PolylogExtractors.Directions

local notation "𝔽" => ZMod 2
variable {n k r m : ℕ}

/-- The restriction to `V` is nonzero and attains at least 90% of output dimension. -/
@[expose] def Driven (V : Submodule 𝔽 (Word n)) (L : Lin n m) : Prop :=
  9*m ≤ 10 * finrank 𝔽 (V.map L) ∧ ∃ x ∈ V, L x ≠ 0

theorem driven (V : Submodule 𝔽 (Word n)) (L : Lin n m) (hm : 1 ≤ m)
    (h : 9*m ≤ 10 * finrank 𝔽 (V.map L)) : Driven V L := by
  refine ⟨h,?_⟩
  by_contra! b
  have e : V.map L = ⊥ := by
    refine le_bot_iff.mp ?_
    rintro _ ⟨x,hx,rfl⟩
    exact b x hx
  rw [e,finrank_bot] at h
  omega

/-- A map has high rank on periodic inputs and a map at another index has high rank on the first
map’s kernel. -/
@[expose] def Active (hk : 1 ≤ k) (P : Fin r → Lin n m) : Prop :=
  ∃ i j, i ≠ j ∧ Driven (periodic 𝔽 n hk) (P i) ∧ Driven (LinearMap.ker (P i)) (P j)

theorem active (hk : 1 ≤ k) (hn : n = 4*k) (hm : 1 ≤ m)
    {P : Fin r → Lin n m} (h : DirectionList k P) : Active hk P := by
  let V : Submodule 𝔽 (Word n) := periodic 𝔽 n hk
  have e : finrank 𝔽 V = k := periodic_size _ hk (by omega)
  obtain ⟨i,a⟩ := h V (by omega)
  have b := Submodule.finrank_map_le (P i) V
  have c := (P i).finrank_range_add_finrank_ker
  have d := (LinearMap.range (P i)).finrank_le
  rw [show finrank 𝔽 (Word n) = n by simp only [Word,finrank_fin_fun]] at c
  rw [show finrank 𝔽 (Word m) = m by simp only [Word,finrank_fin_fun]] at d
  obtain ⟨j,t⟩ := h (LinearMap.ker (P i)) (by omega)
  have u := driven _ _ hm t
  refine ⟨i,j,?_,driven V _ hm a,u⟩
  obtain ⟨x,hx,ne⟩ := u.2
  rintro rfl
  exact ne (LinearMap.mem_ker.mp hx)

end PolylogExtractors.Exercise.Directions

end

/-! ## The extended family has three distinct nonzero maps, one a genuine sum -/

section

namespace PolylogExtractors.Exercise.Directions
open Module PolylogExtractors.Directions

local notation "𝔽" => ZMod 2
variable {n k r m : ℕ}

/-- The list contains distinct `A`, `B` and `A + B`, with `A` of high rank on periodic inputs and
the others on `ker A`. -/
@[expose] def Triple (hk : 1 ≤ k) (M : Fin r → Lin n m) : Prop :=
  ∃ a b c, M a ≠ M b ∧ M a ≠ M c ∧ M b ≠ M c ∧ M c = M a + M b ∧
    Driven (periodic 𝔽 n hk) (M a) ∧ Driven (LinearMap.ker (M a)) (M b) ∧
      Driven (LinearMap.ker (M a)) (M c)

theorem again (L P : Lin n m) (e : Driven (LinearMap.ker L) P) :
    Driven (LinearMap.ker L) (L + P) := by
  have b : (LinearMap.ker L).map (L+P) = (LinearMap.ker L).map P := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,by rw [LinearMap.add_apply, LinearMap.mem_ker.mp hx, zero_add]⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,by rw [LinearMap.add_apply, LinearMap.mem_ker.mp hx, zero_add]⟩
  obtain ⟨x,hx,w⟩ := e.2
  exact ⟨b.symm ▸ e.1,x,hx,by rwa [LinearMap.add_apply, LinearMap.mem_ker.mp hx, zero_add]⟩

theorem triple (hk : 1 ≤ k) (hn : n = 4*k) (hm : 1 ≤ m)
    {M : Fin r → Lin n m} (h : CoversPairs k M) : Triple hk M := by
  obtain ⟨t,P,g,base,pairs⟩ := h
  obtain ⟨i,j,ne,d,e⟩ := active hk hn hm g
  obtain ⟨a,ha⟩ := base i
  obtain ⟨b,hb⟩ := base j
  obtain ⟨c,hc⟩ : ∃ c, M c = P i + P j := by
    rcases ne.lt_or_gt with v|v
    · exact pairs i j v
    · rw [add_comm]
      exact pairs j i v
  refine ⟨a,b,c,?_⟩
  rw [ha,hb,hc]
  obtain ⟨x,_,hx⟩ := d.2
  obtain ⟨y,hy,t⟩ := e.2
  refine ⟨?_,?_,?_,rfl,d,e,again _ _ e⟩
  · intro u
    exact t (by rw [← u,LinearMap.mem_ker.mp hy])
  · intro u
    have b := DFunLike.congr_fun u y
    rw [LinearMap.add_apply, LinearMap.mem_ker.mp hy,zero_add] at b
    exact t b.symm
  · intro u
    have b := DFunLike.congr_fun u x
    rw [LinearMap.add_apply] at b
    exact hx (add_right_cancel (b.symm.trans (zero_add _).symm))

end PolylogExtractors.Exercise.Directions

end

/-! ## An unbounded family preserving the common row programs -/

section

namespace PolylogExtractors.Exercise.Directions
open Module PolylogExtractors.Directions

/-- Predicates on lists of linear maps with a specified positive period. -/
abbrev Checks := ∀ {n k r m : ℕ}, 1 ≤ k → (Fin r → Lin n m) → Prop

/-- Uniformly computed bounded lists pass the test at arbitrarily large periods and output
widths. -/
@[expose] def Supplied (D : Checks) : Prop :=
  ∃ A C : ℕ, 1 ≤ A ∧ 1 ≤ C ∧ ∃ m r : DirectionCase A → ℕ,
    Program (fun i : DirectionCase A => i.n) listArgs m ∧
    Program (fun i : DirectionCase A => i.n) listArgs r ∧
    ∃ P : (i : DirectionCase A) → Fin (r i) → Lin i.n (m i), Computed P ∧
    ∀ N : ℕ, ∃ i : DirectionCase A,
      i.n = 4*i.k ∧ N+1 ≤ i.k ∧ N+1 ≤ m i ∧ (∃ j : ℕ, m i = 4 * 3^j) ∧
      1 ≤ r i ∧ r i ≤ 8^C ∧ D i.hk (P i)

theorem family {A C : ℕ} {m r : DirectionCase A → ℕ}
    (sizes : ∀ i, (∃ j : ℕ, m i = 4 * 3^j) ∧ i.n * i.k^C ≤ m i * (2*i.n)^C ∧
      1 ≤ r i ∧ r i * i.k^C ≤ (2*i.n)^C)
    {P : (i : DirectionCase A) → Fin (r i) → Lin i.n (m i)}
    {D : Checks} (good : ∀ i : DirectionCase A, i.n = 4*i.k → 1 ≤ m i → D i.hk (P i))
    (N : ℕ) :
    ∃ i : DirectionCase A,
      i.n = 4*i.k ∧ N+1 ≤ i.k ∧ N+1 ≤ m i ∧ (∃ j : ℕ, m i = 4 * 3^j) ∧
      1 ≤ r i ∧ r i ≤ 8^C ∧ D i.hk (P i) := by
  obtain ⟨i,t,u,v⟩ := ratio A C N
  obtain ⟨a,b,c,d⟩ := sizes i
  have e := v _ b
  have h : 2*i.n = 8*i.k := by omega
  rw [h, mul_pow] at d
  exact ⟨i,t,u,e,a,c,Nat.le_of_mul_le_mul_right d (Nat.pow_pos i.hk),good i t (by omega)⟩

end PolylogExtractors.Exercise.Directions

end

/-! ## A base list and its distinct-index sums on admissible inputs -/

section

namespace PolylogExtractors.Exercise.Directions
open Module PolylogExtractors.Directions

theorem directions_applied : Supplied (@Active) := by
  obtain ⟨A,C,a,c,m,r,h,b,d,P,g,u⟩ := Verified.directions.1
  exact ⟨A,C,a,c,m,r,b,d,P,u,family (P := P) (D := @Active) h
    (fun i n w => active i.hk n w (g i))⟩

theorem pairs_applied : Supplied (@Triple) := by
  obtain ⟨A,C,a,c,m,r,h,b,d,P,g,u⟩ :=
    Verified.directions.2
  exact ⟨A,C,a,c,m,r,b,d,P,u,family (P := P) (D := @Triple) h
    (fun i n w => triple i.hk n w (g i))⟩

end PolylogExtractors.Exercise.Directions

end

/-! ## One uniform grid program expands noncoordinate subspaces over all fields -/

section

namespace PolylogExtractors.Exercise.Directions
open Module

open Grid

theorem grid_applied :
    ∃ d : ℕ, 1 ≤ d ∧ (∃ P : (w : ℕ) → Fin d → Grid.Pattern w,
      Program (fun x : Grid.Query d => x.1)
        (fun x => registers [x.1,x.2.1.val,x.2.2.1.val,x.2.2.2.val])
        (fun x => (P x.1 x.2.1 x.2.2.1 x.2.2.2).toNat) ∧
      ∀ N : ℕ, let k := 100000*(N+1)
               let n := 2*k+1
               (∀ i, Partial (P n i)) ∧ (∃ i, ∀ x y, P n i x y = decide (x = y)) ∧
               ∀ (K : Type) [Field K],
                 let W := periodic K n (k := k) (by unfold k; omega)
                 let V := ⨆ i, W.map (act K (P n i))
                 finrank K W = k ∧ k + (N+1) ≤ finrank K V) := by
  obtain ⟨d,a,P,c,g⟩ := Verified.expansion
  refine ⟨d,a,P,c,?_⟩
  intro N k n
  obtain ⟨p,b,u⟩ := g n (Nat.succ_pos _)
  refine ⟨p,b,?_⟩
  intro K _ W V
  have s : finrank K W = k := periodic_size K _ (show k ≤ n by unfold n; omega)
  have t : min (finrank K W) (n-finrank K W) ≤ 100000 * (finrank K V-finrank K W) := u K W
  refine ⟨s,?_⟩
  rw [s, min_eq_left (show k ≤ n-k by unfold n; omega)] at t
  unfold k at t ⊢
  omega

end PolylogExtractors.Exercise.Directions

end

/-! ## Admissible reads with both seed lengths at most one tenth of the entropy -/

section

namespace PolylogExtractors.Exercise
open Classical Finset

/-- V is chosen at least as large as the logarithmic input scale. -/
@[expose] def ReadRoom (C : ℕ) (p : Hash) :=
  scale p.n ≤ p.u ∧ p.k + 3 ≤ p.n ∧ 16*p.u ≤ p.k ∧
  10*(2^150 * p.u) ≤ p.k ∧ 10*(C*p.u * readRatio p.u p.k) ≤ p.k

theorem read_room (C N : ℕ) :
    ∃ p : Hash, ReadRoom C p ∧ N < p.k/10 ∧ N < p.u := by
  let D := 10*2^150+10*C+10*N+32
  obtain ⟨n,k,_,_,g,q⟩ := Examples.sizes 3 D 3
  let V := scale n + D
  have a : V^3 ≤ k := q
  have b : 10*2^150 ≤ V := by unfold V D;omega
  have c : 10*C ≤ V := by unfold V D;omega
  have d : 10*N+32 ≤ V := by unfold V D;omega
  have u : V^2 ≤ k := (Nat.pow_le_pow_right (by omega : 0 < V) (by decide : 2 ≤ 3)).trans a
  have v : V ≤ k := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans u
  have t : readRatio V k ≤ V := by
    have e : max 1 ((k+V-1)/V) ≤ 2*n :=
      max_le (by omega) ((Nat.div_le_self _ _).trans (by omega))
    have l := Nat.clog_mono_right 2 e
    refine (Nat.add_le_add_left l 1).trans ?_
    unfold V scale
    omega
  let p : Hash := ⟨n,k,V,by omega,by omega,by omega⟩
  refine ⟨p,⟨Nat.le_add_right _ _,g,?_,?_,?_⟩,by change N < k/10;omega,by change N < V;omega⟩
  · exact (Nat.mul_le_mul_right V (by omega : 16 ≤ V)).trans (by rwa [sq] at u)
  · change 10*(2^150*V) ≤ k
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right V b).trans (by rwa [sq] at u)
  change 10*(C*V*readRatio V k) ≤ k
  rw [← mul_assoc,← mul_assoc]
  exact (Nat.mul_le_mul (Nat.mul_le_mul_right _ c) t).trans (by simpa [pow_succ] using a)

end PolylogExtractors.Exercise

end

/-! ## Two actual linear reads at one source and precision -/

section

namespace PolylogExtractors.Exercise
open Classical Finset

/-- Law of a uniform `k`-bit word padded or truncated to length `n`. -/
abbrev padded (n k : ℕ) : Word n → ℝ := marginalLaw (fair k) (window n 0)

theorem padded_source {k n : ℕ} (b : k ≤ n) : Source (padded n k) k :=
  Ordered.image_source _ (Compression.pad b) le_rfl

/-- A strong extractor using at most `cap ≤ k/10` seed bits passes the padded-source test. -/
@[expose] def ReadTest (p : Hash) (m cap : ℕ) :=
  ∃ (s : ℕ) (E : Word s → Word p.n → Word m),
    s ≤ cap ∧ 10*cap ≤ p.k ∧ Strong E p.k p.u ∧
    distance (fair s) (padded p.n p.k) (fun _ _ => 1) (fun r _ => r) E ≤ 1/(2:ℝ)^p.u

/-- Both reads on a proper coordinate subspace. Neither seed consumes a
positive fraction larger than one tenth of the available entropy. -/
theorem reads_applied :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ N : ℕ, ∃ p : Hash,
      ReadRoom C p ∧ N < p.u ∧ N < p.k/10 ∧ 0 < p.k - 8*p.u ∧
      Source (padded p.n p.k) p.k ∧
      ReadTest p (p.k/10) (2^150*p.u) ∧
      ReadTest p (p.k-8*p.u) (C*p.u*readRatio p.u p.k) := by
  obtain ⟨C,hc,⟨s,t,_,E,h,_⟩,⟨l,m,_,G,u,_⟩⟩ := Verified.reads
  refine ⟨C,hc,?_⟩
  intro N
  obtain ⟨p,b,hj,hv⟩ := read_room C N
  obtain ⟨a,z,g,q,r⟩ := b
  have w := padded_source p.hk
  let i := h ⟨(p,p.k/10),a,show max (10*(p.k/10)) (p.k/10+4*p.u) ≤ p.k by omega⟩
  let j := u ⟨p,a,show 8*p.u ≤ p.k by omega⟩
  exact ⟨p,⟨a,z,g,q,r⟩,hv,hj,by omega,w,
    ⟨_,_,t _,q,i,i.2 _ w⟩,⟨_,_,m _,r,j,j.2 _ w⟩⟩

end PolylogExtractors.Exercise

end

/-! ## A uniform full label and a first label violating the spread condition -/

section

namespace PolylogExtractors.Exercise
open Classical Finset

theorem all_spread (n : ℕ) : Spread (fair n) id 1 := by
  intro H w
  rw [Real.rpow_one]
  have e := Equiv.sum_comp (Equiv.subRight w)
    (fun x => if x ∈ H then (1:ℝ)/2^n else 0)
  change (∑ x : Word n, if x-w ∈ H then (1:ℝ)/2^n else 0) ≤ _
  refine le_trans (le_of_eq e) ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have g : (univ.filter (fun x : Word n => x ∈ H)).card = Nat.card H := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [g,mul_one_div]

theorem no_spread {n k : ℕ} (h : k < n) : ¬ Spread (padded n k) id 1 := by
  intro c
  let x := window n 0 (0 : Word k)
  have a := c ⊥ x
  have b : padded n k x = 1/(2:ℝ)^k := by
    simp only [padded,marginalLaw,x,(Compression.pad h.le).eq_iff,sum_ite_eq',
      mem_univ,↓reduceIte,fair]
  have u : padded n k x ≤ 1/(2:ℝ)^n := by
    simpa [sub_eq_zero] using a
  rw [b] at u
  exact (one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) h)).not_ge u

end PolylogExtractors.Exercise

end

/-! ## A two-factor observation and a rival that sometimes agrees -/

section

namespace PolylogExtractors.Exercise
open Classical Finset

section

variable {n : ℕ}

/-- Assign sign one to zero and minus one to every other word. -/
abbrev label (x : Word n) : ℝ := sign (x = 0)

theorem single_factor (n : ℕ) : LevelTest (fun (x _ : Word n) => label x) 1 4 := by
  let A := Matrix.vecMulVec (fun x : Word n => (label x : ℂ)) (fun _ : Word n => (1:ℂ))
  refine ⟨?_,Unit,inferInstance,fun _ => 1,fun _ => A,fun _ => zero_le_one,by simp,
    fun _ => (Matrix.rank_vecMulVec_le _ _).trans (by decide),?_⟩
  · intro x _
    by_cases h : x = 0 <;> simp [label,sign,h]
  intro x _
  simp [A,Matrix.vecMulVec]

/-- Positive sign when both inputs agree on being zero, negative otherwise. -/
abbrev signedTest (x y : Word n) := label x * label y
/-- A single substitution sending every word to zero. -/
abbrev rival (n : ℕ) : Changes n 1 := fun _ _ => 0

theorem two_factors (n : ℕ) : ProductTest (signedTest (n:=n)) 1 4 2 := by
  let g (i : Fin 2) (x y : Word n) := if i = 0 then label x else label y
  refine ⟨2,le_rfl,g,?_,fun x y => ?_⟩
  · intro i
    refine ⟨4,le_rfl,le_rfl,?_⟩
    by_cases e : i = 0
    · simpa only [g,e,↓reduceIte] using single_factor n
    simpa only [g,e,↓reduceIte] using (single_factor n).flip
  simp [Fin.prod_univ_two,g,signedTest]

/-- Suppress the signed test when the original sum equals the zero substitute. -/
abbrev screened (x y : Word n) :=
  signedTest x y * Compression.ind (distinct (rival n) (rival n) x y)

/-- Logarithmic rank coefficient combining the signed test and the distinctness indicator. -/
abbrev precision := 2 * (196*(1+1) + 16)

theorem combine {m : ℕ} (h : Lift.Profile (signedTest (n:=m)) 8 (196*(1+1)))
    (g : Lift.Profile (fun x y => Compression.ind (distinct (rival m) (rival m) x y)) 8 16) :
    Lift.Profile (screened (n:=m)) 8 precision := h.mul g (by decide)

end

theorem factors_applied :
    0 = screened (0 : Word 1) 0 ∧ screened (0 : Word 1) 1 = -1 ∧
    EntryRank (signedTest (n:=4096)) (2^(196*(1+1)*8)) (1/(2:ℝ)^8) ∧
    Lift.Profile (screened (n:=4096)) 8 precision := by
  refine ⟨?_,?_,?_⟩
  · simp [screened,Compression.ind,distinct,changed,rival]
  · have a : (1 : Word 1) ≠ 0 :=
      fun h => one_ne_zero (α:=ZMod 2) (congrFun h 0)
    simp [screened,Compression.ind,distinct,changed,rival,signedTest,label,sign,a,a.symm]
  obtain ⟨a,b⟩ := Verified.product (two_factors 4096) (by decide) (le_refl 8)
  exact ⟨a,combine b (Verified.distinct (by decide : 1+1 ≤ 8) (rival 4096) (rival 4096))⟩

end PolylogExtractors.Exercise

end
