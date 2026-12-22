module

public import PEJointChangesWidths

public section
noncomputable section

/-! # Requests for the short seed and the long linear read -/

namespace PolylogExtractors.Disclosure

theorem ambient_bounds (mode : Mode) (n : ℕ) :
    n ≤ ambient mode n ∧ ambient mode n ≤ n + n := by
  cases mode <;> simp [ambient]

end PolylogExtractors.Disclosure

section

open Classical Finset
namespace PolylogExtractors.JointChanges

open Plan JointCells

variable {A : ℕ} {kit : Kit A} {p : Plan}

/-- Plan inequalities and sufficient resources for both the joint seed and long hash. -/
@[expose] def Fits (kit : Kit A) (p : Plan) : Prop :=
  p.Setup ∧ sufficient A p.n (p.m/4) p.ρ (kit.J * p.need.price) ∧
    kit.C*(p.u+3)*readRatio (p.u+3) (p.m-3*p.u) ≤ p.d

namespace Fits

theorem dim (h : Fits kit p) : 1 ≤ p.n ∧ p.k ≤ p.n := by
  have m : p.v.n ≤ p.n := (Disclosure.ambient_bounds p.mode p.v.n).1
  exact ⟨h.1.dim.trans m,h.1.cap.trans m⟩

/-- Admissible joint seed request certified by the plan's entropy inequality. -/
@[expose] def request (h : Fits kit p) : JointCases A kit.J :=
  ⟨p.need,h.dim.1,by
    have := h.1.sizes
    change 1 ≤ p.a₀
    exact Nat.one_le_iff_ne_zero.mpr (by unfold a₀; have z : 0 < p.e := (by omega); positivity),
    by have := h.1.sizes; change 1 ≤ p.e; omega,
    by have := h.1.valid_m; have := h.dim; change p.m/4 ≤ p.n; omega,h.2.1⟩

/-- Long hash request with entropy m−3u and error exponent u+3. -/
@[expose] def long (h : Fits kit p) : LongRequest :=
  ⟨⟨p.n,p.m-3*p.u,p.u+3,h.dim.1,by have := h.dim; have := h.1.valid_m; omega,by omega⟩,
    by change scale p.n ≤ p.u+3; unfold Plan.u Plan.B; omega,
    by
      have := h.1.ordered
      have := h.1.width
      change 8*(p.u+3) ≤ p.m-3*p.u
      have := h.1.sizes
      omega⟩

/-- Prefix of the long hash filling the output bits after the parsed seed. -/
@[expose] def prefixHash (h : Fits kit p) (a : Bool) (s : Word p.d) (x : Word p.n) :
    Word (p.m+a.toNat-p.d) := window _ 0 (kit.late.padded h.long p.d s x)

theorem prefix_strong (h : Fits kit p) (a : Bool) :
    Strong (h.prefixHash a) (p.m-3*p.u) (p.u+3) := by
  have j := kit.late.padded_law (i := h.long) (d := p.d) h.2.2
  refine ⟨fun s x y => ?_,Readout.prefix_sound j.2 ?_⟩
  · exact (congrArg (window (p.m+a.toNat-p.d) 0) (j.1 s x y)).trans (Window.add _ _ _ _)
  change p.m+a.toNat-p.d ≤ p.m-3*p.u-8*(p.u+3)
  have := h.1.width
  have := Bool.toNat_le a
  have u := p.basic
  unfold Plan.u at *
  omega

end Fits

end PolylogExtractors.JointChanges

end

/-! ## Retaining observation levels after separate substitutions -/

section

open Classical Finset
namespace PolylogExtractors.JointChanges.Compare

variable (p : Seed) {G : Word p.n → Word p.d} {I : Type} [Fintype I]
    {μ ν : Word p.n → ℝ}

/-- Conjunction of at most R+1 predicates admitting level tests at the permitted precisions. -/
@[expose] def Gate (B : Word p.n → Word p.n → Prop) : Prop :=
  ∃ j : ℕ, j ≤ p.R+1 ∧ ∃ C : Fin j → Word p.n → Word p.n → Prop,
    (∀ i, ∃ z, 4 ≤ z ∧ z ≤ scale p.n+p.a+p.d ∧
      LevelTest (fun x y => sign (C i x y)) p.ρ z) ∧
    ∀ x y, B x y ↔ ∀ i, C i x y

theorem single {z : ℕ} (B : Word p.n → Word p.n → Prop)
    (l : 4 ≤ z) (r : z ≤ scale p.n+p.a+p.d)
    (h : LevelTest (fun x y => sign (B x y)) p.ρ z) : Gate p B :=
  ⟨1,by omega,fun _ => B,fun _ => ⟨z,l,r,h⟩,fun _ _ => by simp⟩

open Tables

theorem test (h : p.joint G) (a : Source μ p.k) (b : Source ν p.k)
    (c : Fintype.card I ≤ p.R) (f g : I → Word p.n → Word p.n)
    {T : Word p.n → (I → Word p.d) → Word p.d → ℝ}
    (t : ∀ y w, Weight (T y w)) (B : Word p.n → Word p.n → Prop)
    [∀ x y, Decidable (B x y)] (rank : Gate p B) :
    Rect (fun x y => if B x y then μ x * ν y * changeView p G f g T x y else 0)
      (2*(1/2^p.a)) := by
  intro u v l r
  let e := Fintype.equivFin I
  let F := fun i => f (e.symm i)
  let H := fun i => g (e.symm i)
  let V := fun z : Word p.n × (Fin (Fintype.card I) → Word p.d) =>
    fun w => v z.1 * T z.1 (fun i => z.2 (e i)) w
  have tv (z w) : |V z w| ≤ 1 := by
    rw [show V z w = _ from rfl,abs_mul]
    exact (mul_le_mul (r _) (t _ _ _) (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
  have estimate (W : Word p.n → Word p.n → ℝ) (test : ProductTest W p.ρ
    (scale p.n+p.a+p.d) (p.R+1)) :
      |∑ x, ∑ y, u x * v y * (W x y * (μ x * ν y * changeView p G f g T x y))| ≤
        2*(1/2^p.a) := by
    have m := (Replace.signed _ _ _ _ _ (T := V) tv).trans
      (mul_le_mul_of_nonneg_left (h μ ν a b _ c F H W u test l).1 (show (0:ℝ) ≤ 2 by norm_num))
    refine (le_of_eq ?_).trans m
    congr 1
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have z : distinct F H x y ↔ ∀ i, f i x + g i y ≠ x+y := by
      constructor
      · exact fun j i => by simpa [changed,F,H] using j (e i)
      · exact fun j i => j _
    simp only [changeView, V, other, changed, F, H, Equiv.symm_apply_apply, Avg.cmul]
    change _ = μ x * ν y * ((if distinct F H x y then W x y else 0)*u x) * _
    rw [z]
    split <;> ring
  obtain ⟨j,card,C,tC,eq⟩ := rank
  apply le_trans _ (JointCells.conjunction C
    (fun x y => u x * v y * (μ x * ν y * changeView p G f g T x y))
    card tC (fun W w => by simpa only [mul_left_comm] using estimate W w))
  apply le_of_eq
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hB : B x y <;> simp [hB,← eq]

end PolylogExtractors.JointChanges.Compare

end

/-! ## Unnormalized comparison on a graph with several observation levels -/

section

open Classical Finset
namespace PolylogExtractors.JointChanges.Compare

open Tables
variable {A X Y I : Type} {n m k d : ℕ}

variable [Nonempty A] [Fintype I] {J U : Type} [Fintype U] [DecidableEq U]

/-- Use the full fibers for the entropy bound. Once a representative `σ` is chosen
    for each fiber, test the event `C` on that representative and the recovered row.
    Only the inequalities cost a factor of two each. -/
theorem graph (p : Seed) {G : Word p.n → Word p.d}
    (h : p.joint G) (Y : Word m → Word p.n) (hy : Function.Injective Y) (ycap : p.k ≤ m)
    (S : Finset A) (π : A → Word p.n) {B : ℝ} (b0 : 0 ≤ B)
    (b : ∀ x, ((S.filter (fun a => π a = x)).card:ℝ) ≤ B)
    (c : Fintype.card I ≤ p.R) (f : I → A → Word p.n) (g : I → Word m → Word p.n)
    (L : A → U) (R : Word m → U) (D : Finset J)
    (l : J → A → Word p.n) (r : J → Word m → Word p.n)
    (T : Word m → (I → Word p.d) → Word p.d → ℝ) (t : ∀ y w, Weight (T y w))
    (C : A → Word m → Prop) [∀ a y, Decidable (C a y)]
    (rank : ∀ (σ : Word p.n → A) (Z : Word p.n → Word m),
      Gate p (fun x y => C (σ x) (Z y)))
    (F : A → Word m → ℝ) (u : ∀ a ∈ S, ∀ y, |F a y| ≤ 1)
    (v : ∀ a ∈ S, ∀ y, F a y =
      if C a y ∧ L a = R y ∧ (∀ j ∈ D, l j a ≠ r j y) ∧
          ∀ i, f i a + g i y ≠ π a + Y y then
        let w := T y (fun i => G (f i a + g i y))
        w (G (π a + Y y)) - avg w
      else 0) :
    |∑ a ∈ S, avg (F a)| ≤ 2^p.k*B + S.card*(2^D.card*(2*(1/2^p.a))) := by
  refine bound (k := p.k) S π b0 (by positivity) (fun a => avg (F a)) b
    (fun a ha => (Avg.abs_le _).trans (Avg.le (u a ha))) ?_
  intro μ hm σ hs
  let Z := Function.invFun Y
  have zy : ∀ y, Z (Y y) = y := Function.leftInverse_invFun hy
  let P := fun i x => f i (σ x)
  let Q := fun i y => g i (Z y)
  let V := fun y => T (Z y)
  let ν := marginalLaw (fair m) Y
  have d := (Compare.test p h hm (Ordered.image_source _ hy ycap) c P Q (T := V)
    (fun _ => t _) (fun x y => C (σ x) (Z y)) (rank σ Z)).eq (L ∘ σ) (R ∘ Z)
  have a := (d.avoid D (fun j => l j ∘ σ) (fun j => r j ∘ Z)).plain
  refine (le_of_eq ?_).trans a
  congr 1
  apply sum_congr rfl
  intro x _
  let W := fun y => if C (σ x) (Z y) ∧ L (σ x) = R (Z y) ∧ (∀ j ∈ D, l j (σ x) ≠ r j (Z y))
    then changeView p G P Q V x y else 0
  trans ∑ y, μ x * (ν y * W y)
  · rw [← mul_sum,Ordered.uniform_pull]
    by_cases e : μ x = 0
    · rw [e,zero_mul,zero_mul]
    obtain ⟨f',x'⟩ := hs x e
    congr 1
    apply Avg.cong
    intro y
    rw [v _ f' y,x']
    simp only [W,changeView,P,Q,V,zy,ite_and]
  apply sum_congr rfl
  intro y _
  simp only [Function.comp_apply,W,ν]
  by_cases i : C (σ x) (Z y) <;> by_cases j : L (σ x) = R (Z y) <;>
    simp [i,j,mul_ite,mul_assoc]

end PolylogExtractors.JointChanges.Compare

end

section

open Classical Finset
namespace PolylogExtractors.JointChanges

/-- Each parsed seed uses d bits regardless of its value. -/
abbrev Plan.width (p : Plan) (_s : p.Code) := p.d

end PolylogExtractors.JointChanges

end

/-! ## Uniform precision for lists of up to n changes -/

section

open Classical Finset
namespace PolylogExtractors.JointChanges.Plan.Setup

variable {v : Plan}

theorem count (h : v.Setup) : (v.t:ℝ)+1 ≤ 2^v.B := by
  have m := h.many.trans (show v.n ≤ 2*v.n by omega)
  exact_mod_cast m.trans ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) (show Nat.clog 2 (2*v.n) ≤ v.B by unfold B scale; omega)))

theorem roundoff (h : v.Setup) : v.δ * ((v.t:ℝ)+1) * 10^30 ≤ v.eps^2 := by
  have j := v.basic
  have u := v.precision
  apply le_trans (b := v.δ * 2^v.B * 2^100)
  · exact mul_le_mul (mul_le_mul_of_nonneg_left h.count u.le) (by norm_num)
      (by norm_num) (by positivity)
  change 1/2^v.u * 2^v.B * 2^100 ≤ (1/(2:ℝ)^v.b)^2
  field_simp
  simp only [← pow_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by unfold Plan.u; omega)

theorem small (h : v.Setup) : v.δ * ((v.t:ℝ)+1) ≤ 1/10^30 := by
  have a := h.roundoff.trans (pow_le_one₀ v.eps_pos.le v.eps_le_one)
  exact (le_div_iff₀ (by norm_num)).mpr a

theorem smaller (h : v.Setup) : v.δ ≤ 1/10^30 :=
  (le_mul_of_one_le_right v.precision.le (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans h.small

theorem deep (h : v.Setup) : (v.t:ℝ) / 2^v.m ≤ v.δ := by
  have i := h.sizes
  have j := v.basic
  have t := (le_add_of_nonneg_right zero_le_one).trans h.count
  rw [δ,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply le_trans (mul_le_mul_of_nonneg_right t (by positivity))
  rw [← pow_add]
  have := h.width
  unfold Plan.u at *
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem increment_pos (h : v.Setup) : 0 < v.increment := by
  have p : (0:ℝ) < v.t := by exact_mod_cast h.changes
  exact div_pos (by linarith [h.eps_bound]) p

theorem increment_mul (h : v.Setup) : v.increment * v.t = 1-v.eps := by
  have p : (0:ℝ) < v.t := by exact_mod_cast h.changes
  exact div_mul_cancel₀ _ p.ne'

theorem preferred_half (h : v.Setup) : 1/2 ≤ v.preferred := by
  unfold preferred ListCase.preferred
  linarith [h.eps_bound,h.increment_pos]

end PolylogExtractors.JointChanges.Plan.Setup

end

/-! # The sizes of the two allowed alphabets -/

section

open Classical Finset
namespace PolylogExtractors.JointChanges.Plan

variable {v : Plan}

theorem share_keep (v : Plan) : (v.keep:ℝ) = v.share true * 2^v.d := by
  simp only [share,ite_true,div_mul_cancel₀ _ (by positivity : (2:ℝ)^v.d ≠ 0)]

namespace Setup

theorem kept_half (h : v.Setup) : 2^v.d + 2 ≤ 2*v.keep := by
  have b := h.accuracy
  have d := h.ordered.2.1
  have p := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show v.d-v.b+1 ≤ v.d by omega)
  rw [pow_succ] at p
  have r := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 1 ≤ v.d by omega)
  have g (D E j : ℕ) (a : E*2 ≤ D) (b : 2 ≤ D) :
      D+2 ≤ 2*(D-(E-(j+1))) := by omega
  exact g _ _ _ p r

theorem keep_bounds (h : v.Setup) : 0 < v.keep ∧ v.keep ≤ 2^v.d := by
  have k := h.kept_half
  have r : 2 ≤ 2*v.keep := (Nat.le_add_left _ _).trans k
  exact ⟨by omega,Nat.sub_le _ _⟩

theorem half_keep (h : v.Setup) : 1/2 + 1/2^v.d ≤ v.share true := by
  have k : (2:ℝ)^v.d + 2 ≤ 2*(v.keep:ℝ) := by exact_mod_cast h.kept_half
  rw [v.share_keep] at k
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (2:ℝ)^v.d)).mp
  rw [add_mul,div_mul_cancel₀ _ (by positivity)]
  linarith

theorem share_bounds (h : v.Setup) (a : Bool) : 1/2 ≤ v.share a ∧ v.share a ≤ 1 := by
  cases a
  · norm_num [share]
  refine ⟨le_trans (le_add_of_nonneg_right (by positivity)) h.half_keep,?_⟩
  simp only [share,ite_true,div_le_one (by positivity : 0 < (2:ℝ)^v.d)]
  exact_mod_cast h.keep_bounds.2
theorem extra_short (h : v.Setup) (y : Word v.e) (x : Word v.d) :
    v.parse true y = x ↔ number y % v.keep = number x := by
  have f := (Nat.mod_lt (number y) h.keep_bounds.1).trans_le h.keep_bounds.2
  change ListCase.unpack v.d (number y % v.keep) = x ↔ _
  rw [ListCase.unpack_iff,Nat.mod_eq_of_lt f]

end Setup

end PolylogExtractors.JointChanges.Plan

end

/-! ## Resetting the low bit of a uniform name -/

section

open Classical Finset
namespace PolylogExtractors.JointChanges.Plan

variable {d : ℕ}

open ListCase

theorem mark_unit (s : Word d) : |mark s| = 1 := by
  unfold mark
  split <;> norm_num

theorem reset_value (s : Word d) : number (reset s) = number s - number s % 2 := by
  rw [reset,unpack_value,Nat.mod_eq_of_lt ((Nat.sub_le _ _).trans_lt (Place.number_bound s))]

theorem single (s : Word d) :
    (avg fun x => if x = s then (1:ℝ) else 0) = 1/2^d := by
  simp [avg]

theorem reset_prob (n : 1 ≤ d) (s : Word d) :
    (avg fun x => if reset x = s then (1:ℝ) else 0) = (1+mark s)/2^d := by
  by_cases a : number s % 2 = 0
  · have bd : 2^d % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega))
    have lt := Place.number_bound s
    let y := unpack d (number s+1)
    have u : number y = number s+1 :=
      (unpack_value _ _).trans (Nat.mod_eq_of_lt (by omega))
    have e (x : Word d) : (if reset x = s then (1:ℝ) else 0) =
        (if x = s then 1 else 0)+(if x = y then 1 else 0) := by
      simp only [← Place.inj.eq_iff,reset_value,u]
      split_ifs <;> norm_num <;> omega
    simp only [e,Avg.add,single,mark,a,ite_true,add_div]
  have e (x : Word d) : reset x ≠ s := by
    rw [ne_eq,← Place.inj.eq_iff,reset_value]
    omega
  simp [e,mark,a,Avg.czero]

theorem reset_rate {j : ℕ} (hj : j ≤ d) :
    (avg fun x : Word d => if number x % 2^j = 0 then (1:ℝ) else 0) = 1/2^j := by
  rw [avg,sum_boole,TV.card_real]
  change ((residues d (2^j) 0).card:ℝ) / 2^d = _
  rw [residue_bits (by positivity) hj,Nat.cast_pow,Nat.cast_ofNat,
    div_eq_div_iff (by positivity) (by positivity),← pow_add,Nat.sub_add_cancel hj,one_mul]

end PolylogExtractors.JointChanges.Plan

end

/-! ## Exact probability under the tilted parser -/

section

open Classical Finset
namespace PolylogExtractors.JointChanges.Plan

variable {v : Plan}

open ListCase

theorem ordinary (x y : Word v.d) : v.parse false (Fin.append x y) =
    if v.exactLength ∧ number y % 2^(10*v.B) = 0 then reset x else x := by
  have e : unpack v.d (number (Fin.append x y)) = x := by
    rw [unpack_iff,Strip.concat,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (Place.number_bound x)]
  change (if v.exactLength ∧ number (Fin.append x y) / 2^v.d % 2^(10*v.B) = 0
      then reset (unpack v.d (number (Fin.append x y))) else
      unpack v.d (number (Fin.append x y))) = _
  rw [e,Strip.concat,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (Place.number_bound x),zero_add]

theorem Setup.ordinary_prob (h : v.Setup) (s : Word v.d) :
    (avg fun z => if v.parse false z = s then (1:ℝ) else 0) =
      (1+v.τ false*mark s)/2^v.d := by
  have a := h.ordered
  let f := fun z => if v.parse false z = s then (1:ℝ) else 0
  have e := Avg.reindex (Fin.appendEquiv v.d v.d) f
  rw [Avg.product,Avg.interchange] at e
  change avg f = _
  refine e.symm.trans ?_
  change (avg fun y => avg fun x => if v.parse false (Fin.append x y) = s then (1:ℝ) else 0) = _
  by_cases b : v.exactLength
  · let g := fun y : Word v.d => if number y % 2^(10*v.B) = 0 then (1:ℝ) else 0
    have r (y : Word v.d) :
        (avg fun x => if v.parse false (Fin.append x y) = s then (1:ℝ) else 0) =
        (1+g y*mark s)/2^v.d := by
      by_cases t : number y % 2^(10*v.B) = 0
      · simpa only [ordinary,b,true_and,t,ite_true,g,one_mul] using
          (reset_prob (show 1 ≤ v.d by omega) s)
      simp only [ordinary,b,true_and,ite_eq_right t,g,zero_mul,add_zero,single]
    simp only [r,Avg.div,Avg.add,Avg.const,Avg.mulc,τ,b,and_self,ite_true]
    rw [show avg g = 1/2^(10*v.B) from reset_rate (by omega)]
  simp [ordinary,b,single,Avg.const,τ]

end PolylogExtractors.JointChanges.Plan

end

/-! ## Every allowed seed name occurs -/

section

open Classical Finset
namespace PolylogExtractors.JointChanges.Plan

variable {v : Plan}

open ListCase

theorem mark_avg {d : ℕ} (h : 1 ≤ d) : avg (mark (d := d)) = 0 := by
  have g (s : Word d) : mark s = 2*(if number s % 2^1 = 0 then (1:ℝ) else 0) - 1 := by
    rw [mark,pow_one]
    split <;> norm_num
  simp only [show mark (d := d) = _ from funext g,Avg.sub,Avg.cmul,Avg.const,reset_rate h]
  norm_num

theorem Setup.mem (h : v.Setup) (a : Bool) (s : Word v.d) :
    s ∈ Set.range (v.parse a) ↔ number s < v.slots a := by
  have u := h.ordered
  cases a
  · refine iff_of_true ?_ (Place.number_bound s)
    let y := unpack v.d 1
    refine ⟨Fin.append s y,?_⟩
    have g : 1 < 2^(10*v.B) := one_lt_pow₀ (by decide) (by have := v.basic; omega)
    have l : 1 < 2^v.d := one_lt_pow₀ (by decide) (by omega)
    rw [ordinary,show number y = 1 from (unpack_value _ _).trans (Nat.mod_eq_of_lt l),
      Nat.mod_eq_of_lt g,ite_eq_right (by omega)]
  constructor
  · rintro ⟨y,rfl⟩
    exact ((h.extra_short _ _).mp rfl).symm.trans_lt (Nat.mod_lt _ h.keep_bounds.1)
  intro l
  change number s < v.keep at l
  refine ⟨unpack v.e (number s),(h.extra_short _ _).mpr ?_⟩
  have f := (Place.number_bound s).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) u.2.2.1)
  rw [unpack_value,Nat.mod_eq_of_lt f,Nat.mod_eq_of_lt l]

end PolylogExtractors.JointChanges.Plan

end

/-! ## Encoding an allowed name and the trailing hash -/

section

open Classical Finset
namespace PolylogExtractors.JointChanges.Plan

open ListCase
variable {p : Plan} {a : Bool} {l : ℕ}

/-- Put the seed in the low `d` bits and the hash above it, truncating to `l` bits. -/
@[expose] def pack (s : Word p.d) (w : Word (l-p.d)) : Word l :=
  unpack l (number s + 2^p.d*number w)

theorem packed (g : p.d ≤ l) (s : Word p.d) (w : Word (l-p.d)) :
    number (pack (p := p) (l := l) s w) = number s + 2^p.d*number w := by
  rw [pack,unpack_value]
  apply Nat.mod_eq_of_lt
  have a : number w + 1 ≤ 2^(l-p.d) := Place.number_bound _
  have b := Nat.mul_le_mul_left (2^p.d) a
  rw [Nat.mul_succ,← pow_add,Nat.add_sub_of_le g] at b
  have := Place.number_bound s
  omega

theorem low_bits (g : p.d ≤ l) (s : Word p.d) (w : Word (l-p.d)) :
    number (pack (p := p) (l := l) s w) % 2^p.d = number s := by
  rw [packed g,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (Place.number_bound s)]

theorem Setup.allowed (h : p.Setup) (g : p.d ≤ l) (a : Bool) (x : Word l) :
    p.legal a (number x) ↔
      ∃ s ∈ Set.range (p.parse a), ∃ w, pack (p := p) s w = x := by
  constructor
  · intro t
    let s := unpack p.d (number x)
    let w := unpack (l-p.d) (number x / 2^p.d)
    have b : number x / 2^p.d < 2^(l-p.d) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_add,Nat.sub_add_cancel g]
      exact Place.number_bound _
    refine ⟨s,(h.mem _ s).mpr ?_,w,Place.inj ?_⟩
    · rw [show number s = _ from unpack_value p.d (number x)]
      exact t
    rw [packed g]
    unfold s w
    rw [unpack_value,unpack_value,Nat.mod_eq_of_lt b]
    exact Nat.mod_add_div _ _
  rintro ⟨s,t,w,rfl⟩
  rw [legal,low_bits g]
  exact (h.mem _ _).mp t

end PolylogExtractors.JointChanges.Plan

end

/-! # Rounding the preferred number of names -/

section

open Classical Finset
namespace PolylogExtractors.JointChanges.Plan.Setup

variable {v : Plan}

private theorem fraction {D E t : ℕ} (p : E ≤ D) (h : 0 < t) :
    let a : ℝ := D-E
    let s : ℝ := ↑(D-(E-((D-E)/t+1)))
    min (D:ℝ) (a+a/t) ≤ s ∧ s ≤ a+a/t+1 := by
  let u := (D-E)/t
  have aux (r s j : ℕ) (a : s ≤ r) : r-(s-(j+1)) = min r (r-s+j+1) := by
    rcases le_total (j+1) s with w|w
    · rw [min_eq_right (by omega)]; omega
    rw [min_eq_left (by omega)]; omega
  have g : D-(E-((D-E)/t+1)) = min D (D-E+u+1) := aux _ _ u p
  dsimp only
  rw [g,Nat.cast_min,Nat.cast_add,Nat.cast_add,Nat.cast_sub p,Nat.cast_one]
  have r : (0:ℝ) < t := by exact_mod_cast h
  have e : (t:ℝ)*u ≤ D-E := by
    rw [← Nat.cast_sub p]
    exact_mod_cast Nat.mul_div_le (D-E) t
  have f : (D:ℝ)-E ≤ t*((u:ℝ)+1) := by
    rw [← Nat.cast_sub p]
    exact_mod_cast (Nat.lt_mul_div_succ (D-E) h).le
  constructor
  · apply min_le_min le_rfl
    linarith only [(div_le_iff₀' r).mpr f]
  · refine le_trans (min_le_right _ _) ?_
    linarith only [(le_div_iff₀' r).mpr e]

theorem preferred_bounds (h : v.Setup) (g : v.increment ≤ v.eps) :
    v.preferred ≤ v.share true ∧ v.share true ≤ v.preferred + 1/2^v.d := by
  have l := h.ordered.2.1
  have m := fraction (D := 2^v.d) (E := 2^(v.d-v.b))
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)) h.changes
  change min (↑(2^v.d:ℕ):ℝ) _ ≤ (v.keep:ℝ) ∧ (v.keep:ℝ) ≤ _ at m
  rw [v.share_keep] at m
  push_cast at m
  have a : (2:ℝ)^(v.d-v.b) = v.eps*2^v.d := by
    rw [eps,ListCase.eps,one_div,← div_eq_inv_mul,eq_div_iff (by positivity),← pow_add,
      Nat.sub_add_cancel (by unfold Plan.b at *; omega)]
  have t : (2:ℝ)^v.d-2^(v.d-v.b) + (2^v.d-2^(v.d-v.b))/v.t =
      v.preferred * 2^v.d := by
    rw [a,preferred,ListCase.preferred,ListCase.increment,t]
    ring
  rw [t,min_eq_right (mul_le_of_le_one_left (by positivity)
    (show v.preferred ≤ 1 by
      unfold preferred ListCase.preferred; unfold increment eps at *; linarith))] at m
  constructor
  · exact (mul_le_mul_iff_left₀ (by positivity : 0 < (2:ℝ)^v.d)).mp m.1
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (2:ℝ)^v.d)).mp
  rw [add_mul,div_mul_cancel₀ _ (by positivity)]
  exact m.2

theorem rounded_power (h : v.Setup) (g : v.increment ≤ v.eps) :
    99/100 * (v.share true)^(v.t+1) ≤ v.preferred^(v.t+1) := by
  have hp := h.preferred_half
  have hs := h.preferred_bounds g
  have l : 0 < v.share true := by linarith
  have z : 200*((v.t:ℝ)+1) ≤ 2^v.d := by
    have j := v.basic
    have r := h.ordered
    calc
      _ ≤ (2:ℝ)^v.B*2^8 := by
        rw [mul_comm 200]
        exact mul_le_mul h.count (by norm_num) (by norm_num) (by positivity)
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have a : -2 ≤ v.preferred/v.share true - 1 := by
    linarith [div_nonneg (show 0 ≤ v.preferred by linarith) l.le]
  have d := one_add_mul_le_pow a (v.t+1)
  rw [add_sub_cancel,div_pow] at d
  apply (le_div_iff₀ (pow_pos l _)).mp
  refine le_trans ?_ d
  push_cast
  apply (mul_le_mul_iff_left₀ l).mp
  rw [add_mul,mul_assoc,sub_mul,div_mul_cancel₀ _ l.ne']
  have r := mul_le_mul_of_nonneg_left hs.2 (show 0 ≤ (v.t:ℝ)+1 by positivity)
  have u : ((v.t:ℝ)+1)*(1/2^v.d) ≤ 1/200 := by
    rw [← div_eq_mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith only [u,r,hp,hs.1]

end PolylogExtractors.JointChanges.Plan.Setup

end

/-! ## A fixed pair of maps, independent of the supports and changes -/

section

open Classical Finset
namespace PolylogExtractors.JointChanges

/-- Seed and linear reader chosen before the two sources. -/
structure Scheme (v : Plan) (a : Bool) where
  /-- Raw seed generator on the ambient input before parsing. -/
  G : Word v.n → Word v.e
  /-- Hash indexed by the parsed seed, filling the remaining output positions. -/
  H : Word v.d → Word v.n → Word (v.m+a.toNat-v.d)

namespace Scheme

variable {v : Plan} {a : Bool}

/-- The parameter, generator and reader guarantees for this choice. -/
structure Sound (r : Scheme v a) : Prop where
  setup : v.Setup
  extra : a = true → v.second
  seed : v.need.joint r.G
  hash : Strong r.H (v.m-3*v.u) v.u

/-- Parse the generated seed and concatenate it with its corresponding hash output. -/
@[expose] def eval (r : Scheme v a) (x : Word v.n) : Word (v.m+a.toNat) :=
  let s := v.parse a (r.G x)
  Plan.pack (p := v) s (r.H s x)

theorem Sound.eval_legal {r : Scheme v a} (h : r.Sound) (x : Word v.n) :
    v.legal a (number (r.eval x)) := by
  have b : v.d ≤ v.m+a.toNat := by have := h.setup.sizes; omega
  exact (h.setup.allowed b _ _).mpr ⟨_,⟨r.G x,rfl⟩,_,rfl⟩

end Scheme

end PolylogExtractors.JointChanges

end

/-! ## The uniform trial with translated reports -/

section

open Classical Finset
namespace PolylogExtractors.Expanded

open JointChanges (Plan)

namespace Experiment

/-- Mean per label and allowed output. -/
@[expose] def lam (q : Experiment) : ℝ := q.base / Nat.card q.Cell

/-- The relative row size. -/
@[expose] def v (q : Experiment) (r : q.Row) := q.N r / q.base

end Experiment

end PolylogExtractors.Expanded

end

/-! ## Uniform cells and all formal lists -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

instance names (q : Experiment) : Nonempty q.Ω := ⟨⟨q.p.parse q.extra 0,0,rfl⟩⟩

theorem cell_pos (q : Experiment) : 0 < (Nat.card q.Cell:ℝ) := by
  rw [Nat.card_eq_fintype_card]
  positivity

theorem label_pos (q : Experiment) : 0 < (Nat.card q.Label:ℝ) := by
  rw [Nat.card_eq_fintype_card]
  positivity

theorem base_pos (q : Experiment) : 0 < q.base :=
  div_pos (by positivity) q.label_pos

theorem lam_pos (q : Experiment) : 0 < q.lam :=
  div_pos q.base_pos q.cell_pos

theorem labels (q : Experiment) :
    Nat.card q.Label = 2^q.p.obs * (Nat.card q.Cell+1)^q.p.t := by
  simp only [Label,Nat.card_eq_fintype_card,Fintype.card_prod,Word,Fintype.card_fun,
    Fintype.card_option,Fintype.card_fin,ZMod.card]

/-- Encode an allowed cell as a word with the seed in low bits. -/
@[expose] def write (q : Experiment) (z : q.Cell) : Word q.l := pack (p := q.p) z.1.val z.2

namespace Basic

theorem code_width (h : q.Basic) : q.p.d ≤ q.l := by
  have := h.scale.sizes
  unfold l
  omega

theorem injective (h : q.Basic) : Function.Injective q.write := by
  rintro ⟨s,a⟩ ⟨t,b⟩ w
  have e : number s.val = number t.val :=
    (low_bits h.code_width _ _).symm.trans
      ((congrArg (fun x => number x % 2^q.p.d) w).trans (low_bits h.code_width _ _))
  have eq : s = t := Subtype.ext (Place.inj e)
  subst t
  have y := congrArg number w
  change number (pack (p := q.p) (l := q.l) s.val a) =
    number (pack (p := q.p) (l := q.l) s.val b) at y
  rw [packed h.code_width,packed h.code_width] at y
  have m : a = b := Place.inj
    (Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel y))
  rw [m]

theorem name_count (h : q.Basic) : Nat.card q.Ω = q.p.slots q.extra := by
  have m : q.p.slots q.extra ≤ 2^q.p.d := by
    cases q.extra
    · exact le_rfl
    exact h.scale.keep_bounds.2
  rw [Nat.card_eq_fintype_card,← card_univ,← card_range (q.p.slots q.extra)]
  refine card_bij (fun z _ => number z.val)
    (fun z _ => mem_range.mpr ((h.scale.mem _ _).mp z.property))
    (fun _ _ _ _ e => Subtype.ext (Place.inj e)) ?_
  intro i u
  have a := mem_range.mp u
  have b := (ListCase.unpack_value q.p.d i).trans (Nat.mod_eq_of_lt (a.trans_le m))
  exact ⟨⟨_,(h.scale.mem _ _).mpr (b.trans_lt a)⟩,mem_univ _,b⟩

theorem cell_count (h : q.Basic) : Nat.card q.Cell = q.p.slots q.extra * 2^(q.l-q.p.d) := by
  rw [Nat.card_prod,h.name_count,Nat.card_eq_fintype_card,TV.card]

end Basic

end PolylogExtractors.Expanded.Experiment

end

/-! ## Uniform names, name probabilities and capacities -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

namespace Basic

theorem alphabet (h : q.Basic) :
    (Nat.card q.Cell:ℝ) = q.p.share q.extra * 2^q.l := by
  have a : (q.p.slots q.extra:ℝ) = q.p.share q.extra * 2^q.p.d := by
    cases q.extra
    · simp [slots,share]
    exact q.p.share_keep
  rw [h.cell_count,Nat.cast_mul,a,mul_assoc,Nat.cast_pow,Nat.cast_ofNat,← pow_add,
    Nat.add_sub_of_le h.code_width]

theorem base_alphabet (h : q.Basic) (e : q.extra = false) :
    (Nat.card q.Cell:ℝ) = 2^q.p.m := by
  rw [h.alphabet,l,e]
  simp [share]

theorem band (h : q.Basic) :
    (2:ℝ)^q.p.m ≤ Nat.card q.Cell ∧ (Nat.card q.Cell:ℝ) ≤ 2^q.l := by
  have a := h.scale.share_bounds q.extra
  rw [h.alphabet]
  refine ⟨?_,mul_le_of_le_one_left (by positivity) a.2⟩
  by_cases f : q.extra = false
  · simp [l,f,share]
  have g : q.extra = true := Bool.eq_true_of_not_eq_false f
  rw [l,pow_add]
  have u := mul_le_mul_of_nonneg_right a.1 (show (0:ℝ) ≤ 2^q.p.m by positivity)
  rw [g] at u ⊢
  simp only [Bool.toNat_true,pow_one]
  linarith only [u,show (0:ℝ) ≤ 2^q.p.m by positivity]

end Basic

/-- Number of hash values allowed at this seed. -/
@[expose] def capacity (q : Experiment) (s : q.p.Code) : ℝ :=
  2^(q.l-q.p.width s)

theorem capacity_pos (q : Experiment) (s : q.p.Code) : 0 < q.capacity s := by
  unfold capacity
  positivity

theorem probability (q : Experiment) (s : q.p.Code) :
    q.prob s = ((univ.filter fun x => q.p.parse q.extra x = s).card:ℝ) / 2^q.p.e := by
  rw [prob,avg,sum_boole,TV.card_real]

theorem prob_nn (q : Experiment) (s : q.p.Code) : 0 ≤ q.prob s := by
  rw [probability]
  positivity

/-- Actual letters of the seed alphabet. -/
@[expose] def pull (q : Experiment) (z : Word q.p.e) : q.Ω :=
  ⟨q.p.parse q.extra z,z,rfl⟩

theorem by_seed (q : Experiment) (f : q.Ω → ℝ) :
    avg (fun z => f (q.pull z)) = ∑ s : q.Ω, q.prob s.val * f s := by
  have u (z : Word q.p.e) :
      f (q.pull z) = ∑ s : q.Ω, (if q.p.parse q.extra z = s.val then 1 else 0) * f s := by
    have a (s : q.Ω) : q.p.parse q.extra z = s.val ↔ q.pull z = s :=
      ⟨fun h => Subtype.ext h, fun e => congrArg Subtype.val e⟩
    simp only [a,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte]
  simp only [u,Avg.sum,Avg.mulc,prob]

theorem sum_prob (q : Experiment) : ∑ s : q.Ω, q.prob s.val = 1 := by
  simpa only [mul_one,Avg.const] using (q.by_seed (fun _ => 1)).symm

namespace Basic

theorem cap_scale (h : q.Basic) (s : q.p.Code) :
    q.capacity s * 2^(q.p.width s) = 2^q.l := by
  rw [capacity,← pow_add,Nat.sub_add_cancel (h.code_width)]

theorem cap_ratio (h : q.Basic) (s : q.p.Code) :
    q.capacity s / Nat.card q.Cell = 1 / (q.p.share q.extra * 2^(q.p.width s)) := by
  have t := h.scale.share_bounds q.extra
  have a : 0 < q.p.share q.extra := by linarith
  rw [h.alphabet,div_eq_div_iff (by positivity) (by positivity),mul_left_comm,
    h.cap_scale,one_mul]

theorem base_prob (h : q.Basic) (a : q.extra = false) (s : q.Ω) :
    q.prob s.val = (1+q.p.τ q.extra*mark s.val)/2^q.p.d := by
  rcases s with ⟨s,_⟩
  unfold prob
  simp only [a]
  exact h.scale.ordinary_prob _

end Basic

end PolylogExtractors.Expanded.Experiment

end

/-! ## The density on the allowed alphabet -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

theorem seeds_le (q : Experiment) : Nat.card q.Ω ≤ 2^q.p.d := by
  rw [Nat.card_eq_fintype_card,← TV.card]
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

/-- Signed density correction favoring even seeds in the exact base-length case. -/
@[expose] def bias (q : Experiment) (s : q.Ω) := q.p.τ q.extra * mark s.val

theorem bias_le (q : Experiment) (s : q.Ω) : |q.bias s| ≤ 1 := by
  rw [bias,abs_mul,mark_unit,mul_one,τ]
  split
  · rw [abs_of_nonneg (by positivity)]
    exact div_le_self zero_le_one (one_le_pow₀ (by norm_num))
  norm_num

theorem bias_zero (q : Experiment) (a : q.extra = true) (s : q.Ω) : q.bias s = 0 := by
  rw [bias,show q.p.τ q.extra = 0 by simp [τ,a],zero_mul]

namespace Basic

theorem balanced (h : q.Basic) (a : q.extra = false) :
    avg (fun s : q.Ω => mark s.val) = 0 := by
  have g : Function.Surjective (fun s : q.Ω => s.val) := by
    intro x
    have t := (h.scale.mem q.extra x).mpr (by rw [a]; exact Place.number_bound x)
    exact ⟨⟨x,t⟩,rfl⟩
  have n := h.scale.ordered
  exact (Avg.reindex (Equiv.ofBijective _ ⟨Subtype.val_injective,g⟩) mark).trans
    (mark_avg (by omega))

theorem close (h : q.Basic) (s : q.Ω) :
    |q.prob s.val - (1 + q.bias s) * (q.capacity s.val / Nat.card q.Cell)| ≤ 1/2^q.p.e := by
  rw [h.cap_ratio,width]
  by_cases f : q.extra = false
  · rw [h.base_prob f,show q.p.share q.extra = 1 by simp [f,share],one_mul,
      ← div_eq_mul_one_div,bias,sub_self,abs_zero]
    positivity
  have a := Bool.eq_true_of_not_eq_false f
  rw [bias_zero _ a,add_zero,one_mul]
  rcases s with ⟨x,v⟩
  have w := (h.scale.mem _ _).mp v
  rw [a] at w
  simp only [probability,a,h.scale.extra_short,← q.p.share_keep]
  exact ListCase.residue_near w

end Basic

end PolylogExtractors.Expanded.Experiment

end
