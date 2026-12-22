module

public import PEPricedSheet

public section
noncomputable section

open PolylogExtractors.Compression renaming ind → bit

/-! # Testing the pushforward by the actual observation rows -/

section

open Classical Finset

namespace PolylogExtractors.JointCells.Sheet
open Matched Fresh
variable {p : CellCase} {m : Mode} {A : Obs p}

variable {d : Draw p m}

theorem Good.pullback (hd : Good d) (A : Obs p) (r : p.Row m) (g : U p m → ℝ) :
    ∑ x, bit (cell d A r.2 r.1 x) * g x =
      ∑ w, bit (row m A w = r) * g (d w) := by
  refine test (D := fun w => row m A w = r) d ?_ g
  intro w w' he he' eq
  have ht := congrArg Prod.fst (he.trans he'.symm)
  exact hd (Prod.ext ht eq)

theorem Good.density (h : Permit p m) (hd : Good d) (A : Obs p) (r : p.Row m) :
    avg (fun x => bit (cell d A r.2 r.1 x)) = mean A r / volume p m := by
  have e := hd.pullback A r (fun _ => 1)
  simp only [mul_one] at e
  have hx : ∑ w, bit (row m A w = r) = mass A r := by
    rw [mass_card,← sum_boole]
    apply sum_congr rfl
    intro x _
    by_cases h : row m A x = r <;> simp [bit,h]
  have hc : (Fintype.card (U p m):ℝ) = volume p m * 2^p.length m p.r := by
    have he : (plan p m).d + bulk p m = suffix p m + p.length m p.r := by
      rw [MultiShift.Plan.d,Nat.add_assoc,h.output_eq]
      rfl
    simp only [U,Input,Fintype.card_prod,Nat.cast_mul,TV.card_real,← pow_add,he]
    rw [pow_add,volume,Nat.cast_pow,Nat.cast_ofNat]
    rfl
  rw [avg,e,hx,hc,mean,scale_obs h.retained]
  have hM : M p ≠ 0 := by unfold M; positivity
  rw [mul_div_mul_left _ _ hM,div_div,mul_comm (volume p m:ℝ)]

theorem Hits.le (d : Draw p m) (A : Obs p) (h : Permit p m) (z : p.Trial m) :
    Hits d A h z ≤ volume p m := by
  refine (card_filter_le _ _).trans ?_
  rw [card_univ,TV.card]
  exact le_rfl

end PolylogExtractors.JointCells.Sheet

end

/-! ## Grouping all suffixes at a named output -/

section

open Classical Finset

namespace PolylogExtractors.JointCells.Sheet
open Matched Fresh
variable {p : CellCase} {m : Mode} {A : Obs p}

theorem counts {n q : ℕ} {a : MultiShift.Plan} (D : Input a n → Prop)
    (f : Kept a n → ℝ) :
    ∑ v, (count q D v : ℝ) * f v =
      ∑ w, bit (D w) * f (Matched.push a q w).1 := by
  rw [← (permute a q n).symm.sum_comp (fun w => bit (D w)*f (Matched.push a q w).1)]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro v _
  change _ = ∑ i, bit (D (pull a q v i)) * f (Matched.push a q (pull a q v i)).1
  simp only [backward,← sum_mul]
  rw [count,← sum_boole]
  rfl

theorem Good.row_hits {d : Draw p m} (hd : Good d) (A : Obs p)
    (h : Permit p m) (r : p.Row m) (g : Answer p m → ℝ) :
    (∑ y, (Hits d A h (r,y):ℝ) * g y) =
      ∑ w, bit (row m A w = r)*g (out h (d w)) := by
  rw [← hd.pullback A r (fun x => g (out h x))]
  rw [← (names h).symm.sum_comp (fun y => (Hits d A h (r,y):ℝ)*g y)]
  simp only [Hits,Equiv.apply_symm_apply]
  exact counts (q := blocks p m) _ (fun x => g ((names h).symm x))

theorem Good.law {d : Draw p m} (hd : Good d) (A : Obs p) (h : Permit p m)
    (g : p.Row m → Answer p m → ℝ) :
    avg (fun z : p.Trial m => (Hits d A h z:ℝ)*g z.1 z.2) =
      load p * avg (fun w => g (row m A w) (out h (d w))) := by
  apply scale_trials h.retained
  rw [Fintype.sum_prod_type]
  simp_rw [hd.row_hits A h]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  simp [bit]

end PolylogExtractors.JointCells.Sheet

end

/-! ## The deficit is an upper bound for every statistical test -/

section

open Classical Finset

namespace PolylogExtractors.JointCells.Sheet
open Matched Fresh
variable {p : CellCase} {m : Mode} {A : Obs p}

theorem Good.score {d : Draw p m} (hd : Good d) (A : Obs p) (h : Permit p m)
    (g : p.Row m → Answer p m → ℝ) :
    TV.score (fair p.k₁) (fair p.k₂) (fun _ _ => 1)
      (fun x y => (p.tag m y,A x y)) (fun x y => out h (d (x,y))) g =
      avg (fun z : p.Trial m =>
        ((Hits d A h z:ℝ) - CellTable.target p m A z) * g z.1 z.2) / load p := by
  simp only [sub_mul,Avg.sub,hd.law A h,target_test h.retained,← mul_sub,
    mul_div_cancel_left₀ _ (by unfold load; positivity : load p ≠ 0)]
  rw [← Avg.sub,Avg.product]
  simp only [TV.score,mul_one,mul_assoc,← mul_sum,Bit.fair_avg,row]

theorem Good.distance_le {d : Draw p m} (hd : Good d) (A : Obs p) (h : Permit p m) :
    distance (fair p.k₁) (fair p.k₂) (fun _ _ => 1)
      (fun x y => (p.tag m y,A x y)) (fun x y => out h (d (x,y))) ≤
        deficit A (Hits d A h) := by
  let f := fun z : p.Trial m => (Hits d A h z:ℝ) - CellTable.target p m A z
  have he := hd.law A h (fun _ _ => (1:ℝ))
  simp only [mul_one,Avg.const] at he
  have h₀ : avg f = 0 := by unfold f; rw [Avg.sub,he,total_mean,sub_self]
  obtain ⟨g,b,e⟩ := TV.optimal (fair p.k₁) (fair p.k₂) (fun _ _ => 1)
      (fun x y => (p.tag m y,A x y)) (fun x y => out h (d (x,y)))
  rw [← e, hd.score A h]
  apply div_le_div_of_nonneg_right _ (zero_le_one.trans (load_one p))
  rw [← add_zero (avg (fun x => pos (CellTable.target p m A x - Hits d A h x))),← h₀,← Avg.add]
  apply Avg.mono
  intro x
  have hp := b x.1 x.2
  change f x * g x.1 x.2 ≤ _ + f x
  rw [show CellTable.target p m A x - (Hits d A h x:ℝ) = -f x from (neg_sub _ _).symm]
  rcases le_total 0 (f x) with t|t
  · exact (mul_le_of_le_one_right t hp.2).trans (le_add_of_nonneg_left (le_max_right _ _))
  exact (mul_nonpos_of_nonpos_of_nonneg t hp.1).trans (by
    rw [pos,max_eq_left (neg_nonneg.mpr t),neg_add_cancel])

end PolylogExtractors.JointCells.Sheet

end

/-! ## Averaging the disclosure tests over classes -/

section

open Classical Finset

namespace PolylogExtractors.JointCells.Sheet
open Matched Fresh
variable {p : CellCase} {m : Mode} {A : Obs p}

variable {d : Draw p m}

/-- Every observation class satisfies the weighted binomial moment bounds across disclosure tags. -/
@[expose] def Profiles (d : Draw p m) (A : Obs p) : Prop :=
  ∀ i, Matched.Profile (plan p m) (blocks p m) (cell d A i)

theorem Good.class_moment (hd : Good d) (h : Permit p m) (hp : Profiles d A)
    (j : ℕ) (hj : j ≤ min p.H (volume p m)) (g : p.Row m → ℝ)
    (hg : Weight g) (i : Word p.u) :
    |avg (fun t : T p m => avg (fun y =>
       g (t,i)*(((Hits d A h ((t,i),y)).choose j:ℝ) -
         ((volume p m).choose j:ℝ) * (mean A (t,i)/volume p m)^j)))| ≤
      1/2^(35*(p.H*bits p m)) := by
  have hh := hp i j (hj.trans (layers_range h.four m).1)
    (fun t => g (t,i)) (fun t => hg (t,i))
  have e (t : T p m) := hd.density h A (t,i)
  simp only [e] at hh
  have hr (t : T p m) : avg (fun y => ((Hits d A h ((t,i),y)).choose j:ℝ)) =
      avg (fun z : V p m => ((count (blocks p m) (cell d A i t) z).choose j:ℝ)) :=
    Avg.reindex (names h) (fun z => ((count (blocks p m) (cell d A i t) z).choose j:ℝ))
  simp only [Avg.cmul,Avg.sub,Avg.const,hr,mul_sub]
  exact hh

theorem Good.bounded (hd : Good d) (h : Permit p m) (hp : Profiles d A) :
    Bounded p m A (Hits d A h) := by
  refine ⟨Hits.le _ _ _,?_⟩
  intro j hj g hg
  rw [Avg.product,Avg.product,Avg.interchange]
  exact (Avg.abs_le _).trans (Avg.le fun i => hd.class_moment h hp j hj g hg i)

end PolylogExtractors.JointCells.Sheet

end

/-! ## Observation classes extended off the prescribed supports -/

section

open Classical Finset

namespace PolylogExtractors.JointCells.Sheet
open Matched Fresh
variable {p : CellCase} {m : Mode} {A : Obs p}

/-- Support pairs whose underlying indices yield observation i. -/
@[expose] def classOfPair (X : Word p.k₁ ↪ Word p.n) (Y : Word p.k₂ ↪ Word p.n)
    (A : Obs p) (i : Word p.u) (x y : Word p.n) : Prop :=
  ∃ a b, X a = x ∧ Y b = y ∧ A a b = i

theorem class_cuts (X : Word p.k₁ ↪ Word p.n) (Y : Word p.k₂ ↪ Word p.n)
    (h : Observed A p.ρ) (i : Word p.u) :
    ClassTest p.ρ p.u (fun x y => bit (classOfPair X Y A i x y)) := by
  let f := Function.invFun X
  let g := Function.invFun Y
  have e : Function.LeftInverse f X := Function.leftInverse_invFun X.injective
  have d : Function.LeftInverse g Y := Function.leftInverse_invFun Y.injective
  refine ⟨fun x => bit (X (f x) = x),fun y => bit (Y (g y) = y),_,i,
    Thick.ind_weight (fun x => X (f x) = x),Thick.ind_weight (fun y => Y (g y) = y),
    Highest.retained h f g,?_⟩
  intro x y
  have hc : classOfPair X Y A i x y ↔ X (f x) = x ∧ Y (g y) = y ∧ A (f x) (g y) = i := by
    constructor
    · rintro ⟨a,b,rfl,rfl,ht⟩
      rw [e a,d b]
      exact ⟨rfl,rfl,ht⟩
    intro ht
    exact ⟨f x,g y,ht⟩
  by_cases h₁ : X (f x) = x <;> by_cases h₂ : Y (g y) = y <;> simp [bit,hc,h₁,h₂]

end PolylogExtractors.JointCells.Sheet

end

/-! ## A common layout for the pair map and the counting experiment -/

section

open Classical Finset

namespace PolylogExtractors.JointCells.Sheet
open Matched Fresh
variable {p : CellCase} {m : Mode} {A : Obs p}

/-- Separate the first header and group both complete block sequences before their remainders. -/
@[expose] def loom (h : Permit p .pair) :
    (Word p.n × Word p.n) ≃ U p .pair :=
  (Equiv.prodCongr (layout h.input_eq) (Equiv.refl _)).trans
    ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (cloth (weave_ok p))))

variable (h : Permit p .pair)
  (X : Word p.k₁ ↪ Word p.n) (Y : Word p.k₂ ↪ Word p.n)

/-- Arrange both support values in the matched permutation's pair layout. -/
@[expose] def pair : Draw p .pair := fun w => loom h (X w.1,Y w.2)

theorem pair_good : Good (pair h X Y) := by
  intro x y e
  have ht : (X x.1,Y x.2) = (X y.1,Y y.2) :=
    (loom h).injective (congrArg Prod.snd e)
  exact Prod.ext (X.injective (congrArg Prod.fst ht)) (Y.injective (congrArg Prod.snd ht))

theorem pair_class (A : Obs p) (i : Word p.u) (t : T p .pair) (z : U p .pair) :
    cell (pair h X Y) A i t z ↔
      classOfPair X Y A i ((loom h).symm z).1 ((loom h).symm z).2 := by
  constructor
  · rintro ⟨⟨x,y⟩,e,rfl⟩
    unfold pair
    rw [Equiv.symm_apply_apply]
    exact ⟨x,y,rfl,rfl,congrArg Prod.snd e⟩
  rintro ⟨x,y,hx,hy,hi⟩
  refine ⟨(x,y),Prod.ext ?_ hi,?_⟩
  · funext j
    exact Fin.elim0 j
  change loom h (X x,Y y) = z
  rw [hx,hy,Prod.mk.eta,Equiv.apply_symm_apply]

theorem loom_symm (z : U p .pair) :
    (loom h).symm z = (glue h.input_eq z.1 (first (weave_ok p) z.2),second (weave_ok p) z.2) := by
  rfl

end PolylogExtractors.JointCells.Sheet

end

/-! ## Reading a pair in block order -/

section

open Classical Finset

namespace PolylogExtractors.JointCells.Sheet
open Matched Fresh
variable {p : CellCase} {m : Mode} {A : Obs p}

theorem loom_apply (h : Permit p .pair) (x y : Word p.n) :
    loom h (x,y) =
      (window (plan p .pair).d 0 x, weave (weave_ok p)
        (window (left p .pair) (plan p .pair).d x) y) := by
  apply (loom h).symm.injective
  rw [Equiv.symm_apply_apply,loom_symm]
  simp only [first_weave,second_weave,uncut]

end PolylogExtractors.JointCells.Sheet

end

/-! ## Small inputs to the shared randomness procedures -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

variable {X : Type} {N : X → ℕ} {F : X → ℕ → ℕ} {p : X → Plan} {j m : X → ℕ}

/-- All parameter functions are computed by one register program each, for
the ambient time bound N and register file F. -/
structure Inputs (N : X → ℕ) (F : X → ℕ → ℕ) (p : X → Plan) : Prop where
  n : Small N F (fun x => (p x).n)
  A : Small N F (fun x => (p x).A)
  M : Small N F (fun x => (p x).M)
  b : Small N F (fun x => (p x).b)
  t : Small N F (fun x => (p x).t)
  valid : ∀ x, (p x).Valid

namespace Inputs

variable (H : Inputs N F p)
include H

theorem ix (r : X → ℕ) :
    Inputs (fun z : Steps r => N z.1) (Program.indexed F r) (fun z => p z.1) :=
  ⟨H.n.ix _,H.A.ix _,H.M.ix _,H.b.ix _,H.t.ix _,fun z => H.valid z.1⟩

theorem vq : Small N F (fun x => q (p x).vIndex) :=
  ((Small.const 256).mul (H.A.add H.n.scale)).qLevel

theorem v : Small N F (fun x => (p x).v) := H.vq.degree

end Inputs
end PolylogExtractors.MultiShift

end

/-! ## Small field widths at each scale -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

variable {X : Type} {N : X → ℕ} {F : X → ℕ → ℕ} {p : X → Plan} {j m : X → ℕ}

namespace Inputs

variable (H : Inputs N F p)
include H

theorem arity_of (hj : Small N F j) (ht : ∀ x, j x < (p x).t) :
    Small N F (fun x => arity (j x)) :=
  ⟨(hj.add (.const 1)).shift, ((Small.const 2).mul H.A).b.of_le
    fun x => (Plan.Valid.order (ht x)).trans (H.valid x).scales⟩

theorem sq (hj : Small N F j) (ht : ∀ x, j x < (p x).t) :
    Small N F (fun x => q ((p x).sIndex (j x))) := by
  have a := H.arity_of hj ht
  have b := ((((Small.const 128).mul H.A).add a).sub (.const 1)).div a
  exact ((b.add (.const 40)).add (((Small.const 2).mul H.M).clog (by decide))).qLevel

theorem eqWidth (hj : Small N F j) (ht : ∀ x, j x < (p x).t) :
    Small N F (fun x => q ((p x).eIndex (j x))) :=
  (((Small.const 128).mul H.A).add
    ((H.arity_of hj ht).mul (H.sq hj ht).degree)).qLevel

theorem aSize (hj : Small N F j) (ht : ∀ x, j x < (p x).t) :
    Small N F (fun x => (p x).aSize (j x)) :=
  (((H.sq hj ht).degree).add (H.sq hj ht).degree).mul (H.arity_of hj ht)

theorem eSize (hj : Small N F j) (ht : ∀ x, j x < (p x).t) :
    Small N F (fun x => (p x).eSize (j x)) :=
  ((H.eqWidth hj ht).degree).add (H.eqWidth hj ht).degree

end Inputs

end PolylogExtractors.MultiShift

end

/-! # Programs for the cumulative starting positions and the padded length -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

variable {X : Type} {N : X → ℕ} {F : X → ℕ → ℕ} {p : X → Plan} {j m : X → ℕ}

namespace Inputs

variable (H : Inputs N F p)
include H

theorem aStart (hj : Small N F j) (ht : ∀ x, j x ≤ (p x).t) :
    Small N F (fun x => (p x).aStart (j x)) := by
  have B : Bounded N (fun x => (p x).aStart (j x)) :=
    ((Small.const 8192).mul H.M).b.of_le fun x =>
      ((p x).a_mono (ht x)).trans (H.valid x).addr_le
  have t := (H.ix j).aSize hj.index (fun z => z.2.isLt.trans_le (ht z.1))
  exact ⟨(H.v.p.add H.v.p).add (Program.finSum hj
    (q := fun x i => (p x).aSize i.val) t.p), B⟩

theorem addr : Small N F (fun x => (p x).addr) := H.aStart H.t (fun _ => le_rfl)

theorem d : Small N F (fun x => (p x).d) := H.b.add H.addr

theorem zStart (hj : Small N F j) (ht : ∀ x, j x ≤ (p x).t) :
    Small N F (fun x => (p x).zStart (j x)) := by
  have B : Bounded N (fun x => (p x).zStart (j x)) :=
    ((Small.const 65536).mul H.M).b.of_le fun x =>
      ((p x).z_mono (ht x)).trans (H.valid x).z_le
  have t := (H.ix j).eSize hj.index (fun z => z.2.isLt.trans_le (ht z.1))
  exact ⟨H.d.p.add (Program.finSum hj (q := fun x i => (p x).eSize i.val) t.p), B⟩

theorem Jq : Small N F (fun x => q (p x).J) :=
  (H.zStart H.t fun _ => le_rfl).qLevel

theorem L : Small N F (fun x => (p x).L) := H.Jq.degree

theorem chunks (hm : Small N F m) : Small N F (fun x => (p x).chunks (m x)) :=
  ((hm.add H.L).sub (.const 1)).div H.L

theorem padded (hm : Small N F m) : Small N F (fun x => (p x).padded (m x)) :=
  (H.chunks hm).mul H.L

end Inputs

end PolylogExtractors.MultiShift

end

/-! ## Computing the line parameters from short registers -/

section

open Classical Finset

namespace PolylogExtractors.JointCells.File
open Tower
variable {X : Type} {N : X → ℕ} {F : X → ℕ → ℕ} {p : X → CellCase} {m : Mode}

theorem layers_eq (p : CellCase) (m : Mode) :
    layers p m = max 1 (min (Nat.clog 2 p.H) (suffix p m)) := by
  unfold layers
  rw [(Nat.clog_monotone _).map_max,(Nat.clog_monotone _).map_min,
    volume,Nat.clog_pow _ _ (by decide),Nat.clog_eq_one (by decide) (by decide)]
  rfl

variable (f : File N F p)
include f

theorem suffix_cost (m : Mode) : Small N F (fun i => suffix (p i) m) := by
  cases m
  · exact (((f.n.add f.n).sub (f.x.add f.y)).add f.u).add f.r
  exact ((f.n.sub f.x).add f.u).add f.r

theorem layers_cost (m : Mode) : Small N F (fun i => layers (p i) m) := by
  let b := f.H.clog (by decide : 1 < 2)
  have a := b.sub (b.sub (f.suffix_cost m))
  refine ((Small.const 1).add (a.sub (.const 1))).agree ?_
  intro i
  rw [layers_eq]
  omega

theorem inputs (h : ∀ i, Permit (p i) m) :
    MultiShift.Inputs N F (fun i => plan (p i) m) := by
  have hab := f.H.mul ((Small.const 1).add ((f.suffix_cost m).sub
    (f.H.log (by decide : 1 < 2))))
  exact ⟨f.n,hab,f.n.scale.add (hab.mul (f.layers_cost m)),
    f.suffix_cost m,f.layers_cost m,fun i => (h i).valid⟩

theorem left_size (h : ∀ i, Permit (p i) m) : Small N F (fun i => left (p i) m) :=
  f.n.sub (f.inputs h).d

theorem bulk_size (h : ∀ i, Permit (p i) m) : Small N F (fun i => bulk (p i) m) := by
  cases m
  · exact (f.left_size h).add f.n
  exact f.left_size h

theorem block_size (h : ∀ i, Permit (p i) m) : Small N F (fun i => blocks (p i) m) :=
  (f.left_size h).div ((f.inputs h).L.mul (.const _))

end PolylogExtractors.JointCells.File

end

/-! ## Inversion by a polynomial number of squarings -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

private theorem step {j : ℕ} (a : K j) (r : ℕ) :
    a^(2^r-1) * a^(2^r-1) * a = a^(2^(r+1)-1) := by
  rw [← pow_add, ← pow_succ, pow_succ 2]
  congr 1
  have : 0 < (2:ℕ)^r := by positivity
  omega

private theorem last {j : ℕ} (a : K j) :
    a^(2^(deg j-1)-1) * a^(2^(deg j-1)-1) = a⁻¹ := by
  have h : 2 ≤ deg j := by unfold deg; have := Tower.pos j; omega
  have hr := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ deg j-1)
  by_cases ha : a = 0
  · rw [ha, zero_pow (by omega : (2:ℕ)^(deg j-1)-1 ≠ 0), zero_mul, inv_zero]
  apply eq_inv_of_mul_eq_one_left
  rw [step, Nat.sub_add_cancel (by omega : 1 ≤ deg j)]
  simpa only [Tower.card] using FiniteField.pow_card_sub_one_eq_one a ha

variable {X : Type} {n j r : X → ℕ} {v : X → ℕ → ℕ} {a : (x : X) → K (j x)}

private theorem loop_power (h : Small n v (fun x => q (j x))) (hr : Small n v r)
    (ha : Program n v (fun x => encoded (a x))) :
    Program n v (fun x => encoded (a x ^ (2^(r x)-1))) := by
  let st := fun x i => encoded (a x ^ (2^i-1))
  have hs : Program.Space n r st := .width h.degree.b fun _ _ _ => repr_bound _
  refine Program.loop st hr.p hr.b ((Program.compact h).agree fun _ => by simp [st]) hs ?_
  let u (z : Steps r) := a z.1 ^ (2^z.2.val - 1)
  have p : Program (fun z : Steps r => n z.1) (Program.localFile v r st)
      (fun z => encoded (u z)) := Program.state hs
  have H := Program.mulK (j := fun z : Steps r => j z.1) (h.up r st) p p
  exact (Program.mulK (j := fun z : Steps r => j z.1) (h.up r st) H (ha.up r st)).agree
    fun z => congrArg encoded (step _ _)

/-- Field inversion includes the input zero, with no branch on that case.
The loop length is the field degree minus one. -/
theorem inverse_program (h : Small n v (fun x => q (j x)))
    (ha : Program n v (fun x => encoded (a x))) :
    Program n v (fun x => encoded (a x)⁻¹) := by
  have H := loop_power h (h.degree.sub (.const 1)) ha
  exact (Program.mulK h H H).agree fun x => congrArg encoded (last _)

end PolylogExtractors.MultiShift

end

/-! ## Uniform procedures for a shift and a quotient seed -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

variable {X : Type} {n j m : X → ℕ} {v : X → ℕ → ℕ}

theorem basis_number {d : ℕ} (i : Fin d) :
    number (Pi.single i 1 : Word d) = 2^i.val := by
  rw [number, sum_eq_single_of_mem i (mem_univ _)]
  · simp
    rfl
  intro k _ hk
  simp [Pi.single_eq_of_ne hk]

theorem shift_program (h : Small n v (fun x => q (j x))) (hm : Small n v m)
    {r : (x : X) → Word (deg (j x)+deg (j x))}
    (hr : Program n v (fun x => number (r x))) :
    Program n v (fun x => number (shift (j x) (m x) (r x))) := by
  have e : Program (fun z : Steps m => n z.1) (Program.indexed v m)
      (fun z => number (Pi.single z.2 1 : Word (m z.1))) :=
    hm.index.shift.agree fun _ => (basis_number _).symm
  have hc := Program.code (X := Steps m) (n := fun z => n z.1) (v := Program.indexed v m)
    (j := fun z => j z.1) (r := fun z => m z.1)
    (s := fun z => r z.1) (y := fun z => (Pi.single z.2 1 : Word (m z.1)))
    (h.ix m) (hm.ix m) (hr.ix m) e
  exact Program.bits hm (a := fun x => shift (j x) (m x) (r x)) hc

theorem quotient_program (h : Small n v (fun x => q (j x))) (hm : Small n v m)
    {r : (x : X) → Word (deg (j x)+deg (j x))}
    (hr : Program n v (fun x => number (r x))) :
    Program n v (fun x => number (quotient (j x) (m x) (r x))) := by
  let z := fun x => (bits (j x)).symm (window (deg (j x)) 0 (r x))
  let y := fun x => (bits (j x)).symm (window (deg (j x)) (deg (j x)) (r x))
  have hz : Program n v (fun x => encoded (z x)) :=
    Program.toField (j := j) (hr.extract h.degree (.const 0))
  have hy : Program n v (fun x => encoded (y x)) :=
    Program.toField (j := j) (hr.extract h.degree h.degree)
  have hq : Program n v (fun x => encoded (y x / z x)) :=
    (Program.mulK h hy (inverse_program h hz)).agree fun _ => by rw [div_eq_mul_inv]
  exact Program.extract (a := fun x => bits (j x) (y x / z x)) hq hm (.const 0)

end PolylogExtractors.MultiShift

end

/-! ## Register programs for the field coordinates and the prefix map -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

variable {X : Type} {N : X → ℕ} {F : X → ℕ → ℕ} {p : X → Plan} {j m : X → ℕ}

namespace Inputs

variable (H : Inputs N F p)
include H

variable {T : (x : X) → K (p x).J}

theorem prefix_step (hj : Small N F j) (ht : ∀ x, j x < (p x).t)
    (hT : Program N F (fun x => encoded (T x))) :
    Program N F (fun x => number (shift ((p x).sIndex (j x)) (p x).d
      ((p x).prefixKey (j x) ((p x).encode (T x))))) := by
  have z := Program.extract (a := fun x => (p x).encode (T x)) hT
    (H.eSize hj ht) (H.zStart hj fun x => (ht x).le)
  have hs := H.sq hj ht
  have hq := quotient_program (j := fun x => (p x).eIndex (j x))
    (r := fun x => window ((p x).eSize (j x)) ((p x).zStart (j x)) ((p x).encode (T x)))
    (H.eqWidth hj ht) (hs.degree.add hs.degree) z
  exact shift_program (j := fun x => (p x).sIndex (j x)) hs H.d hq

theorem P (hT : Program N F (fun x => encoded (T x))) :
    Program N F (fun x => number ((p x).P (T x))) := by
  let t := fun x => (p x).t
  have h := (H.ix t).prefix_step H.t.index (fun z => z.2.isLt)
    (T := fun z => T z.1) (hT.ix t)
  let u (x : X) (j : Fin (t x)) := shift ((p x).sIndex j.val) (p x).d
    ((p x).prefixKey j.val ((p x).encode (T x)))
  have hu := Program.sumWords H.d H.t (u := u) h
  have w := Program.extract (a := fun x => (p x).encode (T x)) hT H.d (.const 0)
  exact Program.binarySum H.d w hu

end Inputs

end PolylogExtractors.MultiShift

end

/-! ## Multiplying every padded block by the same field scalar -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

variable {X : Type} {N j r : X → ℕ} {F : X → ℕ → ℕ}

theorem unpack_program (h : Small N F (fun x => q (j x)))
    {w : (x : X) → Word (r x * deg (j x))} (hw : Program N F (fun x => number (w x)))
    {i : (x : X) → Fin (r x)} (hi : Small N F (fun x => (i x).val)) :
    Program N F (fun x => encoded ((bits (j x)).symm (Strip.unpack (w x) (i x)))) := by
  simp only [Strip.block]
  exact Program.toField (j := j) (hw.extract h.degree (h.degree.mul hi))

theorem blocks_program (h : Small N F (fun x => q (j x))) (hr : Small N F r)
    {w : (x : X) → Word (r x * deg (j x))} (hw : Program N F (fun x => number (w x)))
    {u : (x : X) → K (j x)} (hu : Program N F (fun x => encoded (u x))) :
    Program N F (fun x => number (Strip.pack (fun i : Fin (r x) =>
      bits (j x) (u x * (bits (j x)).symm (Strip.unpack (w x) i))))) := by
  have hbit := unpack_program (j := fun z : Steps r => j z.1)
    (r := fun z => r z.1) (w := fun z => w z.1) (i := fun z => z.2)
    (h.ix r) (hw.ix r) hr.index
  have hp := Program.mulK (j := fun z : Steps r => j z.1)
    (a := fun z => u z.1) (h.ix r) (hu.ix r) hbit
  exact Program.pack hr h.degree (x := fun x i =>
    bits (j x) (u x * (bits (j x)).symm (Strip.unpack (w x) i))) hp

end PolylogExtractors.MultiShift

end

/-! ## Uniform calculation of the two interpolation seeds and their shift -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

variable {X : Type} {N : X → ℕ} {F : X → ℕ → ℕ} {p : X → Plan} {j m : X → ℕ}

namespace Inputs

variable (H : Inputs N F p)
include H

variable {a : (x : X) → Word (p x).addr} {i : (x : X) → Word (p x).b}

theorem direction (hm : Small N F m) (ha : Program N F (fun x => number (a x))) :
    Program N F (fun x => number ((p x).direction (m x) (a x))) :=
  shift_program (j := fun x => (p x).vIndex) H.vq (H.padded hm)
    (ha.extract (H.v.add H.v) (.const 0))

theorem keys (hj : Small N F j) (ht : ∀ x, j x < (p x).t)
    {z : (x : X) → Word ((p x).aSize (j x))}
    (hi : Program N F (fun x => number (i x))) (hz : Program N F (fun x => number (z x))) :
    Program N F (fun x => number ((p x).keys (j x) (i x) (z x))) := by
  let S := fun x => (p x).sIndex (j x)
  have h := H.sq hj ht
  have r := h.degree.add h.degree
  exact Program.interpolate (j := S) (key := fun x => window (deg (S x)) 0 (i x))
    (z := z) h r ((H.arity_of hj ht).sub (.const 1)) r
    (hi.extract h.degree (.const 0)) hz

theorem alpha_step (hj : Small N F j) (ht : ∀ x, j x < (p x).t)
    (ha : Program N F (fun x => number (a x))) (hi : Program N F (fun x => number (i x))) :
    Program N F (fun x => number (shift ((p x).sIndex (j x)) (p x).L
      ((p x).keys (j x) (i x) (window ((p x).aSize (j x)) ((p x).aStart (j x)) (a x))))) := by
  have z := ha.extract (H.aSize hj ht) (H.aStart hj fun x => (ht x).le)
  have hs := H.keys hj ht (i := i) hi z
  exact shift_program (j := fun x => (p x).sIndex (j x)) (H.sq hj ht) H.L hs

end Inputs

end PolylogExtractors.MultiShift

end

/-! ## Summing scalar shifts at the suffix key -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

variable {X : Type} {N : X → ℕ} {F : X → ℕ → ℕ} {p : X → Plan} {j m : X → ℕ}

namespace Inputs

variable (H : Inputs N F p)
include H

theorem alpha {a : (x : X) → Word (p x).addr} {i : (x : X) → Word (p x).b}
    (ha : Program N F (fun x => number (a x))) (hi : Program N F (fun x => number (i x))) :
    Program N F (fun x => encoded ((p x).alpha (a x) (i x))) := by
  let t := fun x => (p x).t
  have h := (H.ix t).alpha_step H.t.index (fun z => z.2.isLt)
    (a := fun z => a z.1) (i := fun z => i z.1) (ha.ix t) (hi.ix t)
  let u (x : X) (j : Fin (t x)) := shift ((p x).sIndex j.val) (p x).L
    ((p x).keys j.val (i x) (window ((p x).aSize j.val) ((p x).aStart j.val) (a x)))
  have hu := Program.sumWords H.L H.t (u := u) h
  exact Program.toField (j := fun x => (p x).J) (w := fun x => ∑ j, u x j) hu

end Inputs

end PolylogExtractors.MultiShift

end

/-! ## Uniform register evaluation of the one-line shift -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

variable {X : Type} {N : X → ℕ} {F : X → ℕ → ℕ} {p : X → Plan} {j m : X → ℕ}

namespace Inputs

variable (H : Inputs N F p)
include H

theorem scaled (hm : Small N F m)
    {u : (x : X) → K (p x).J} (hu : Program N F (fun x => encoded (u x)))
    {w : (x : X) → Word ((p x).padded (m x))} (hw : Program N F (fun x => number (w x))) :
    Program N F (fun x => number ((p x).scaled (m x) (u x) (w x))) :=
  blocks_program (j := fun x => (p x).J) (w := w) (u := u) H.Jq (H.chunks hm) hw hu

theorem proj (hm : Small N F m)
    {u : (x : X) → K (p x).J} (hu : Program N F (fun x => encoded (u x)))
    {w : (x : X) → Word ((p x).padded (m x))} (hw : Program N F (fun x => number (w x))) :
    Program N F (fun x => number ((p x).proj (m x) (u x) (w x))) :=
  (H.scaled hm hu hw).extract hm (.const 0)

theorem W (hm : Small N F m)
    {a : (x : X) → Word (p x).addr} {i : (x : X) → Word (p x).b}
    (ha : Program N F (fun x => number (a x))) (hi : Program N F (fun x => number (i x))) :
    Program N F (fun x => number ((p x).W (m x) (a x) (i x))) :=
  H.proj hm (H.alpha ha hi) (H.direction hm ha)

end Inputs

end PolylogExtractors.MultiShift

end
