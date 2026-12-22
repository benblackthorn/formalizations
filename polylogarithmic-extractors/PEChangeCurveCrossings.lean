module

public import PEChangeCurveBatchTest
public import PEChangeCurveDetection

public section
noncomputable section

/-! # An affine deficit estimate for all groups in one bucket family -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Color

open Hybrid
variable {X Y I J : Type} {n d : ℕ} {T : Wheel n d}

namespace Batch
variable {q : Batch T I J X Y} {A : Finset X} {B : Finset Y} {w h v : ℕ}
variable [Fintype I] [Fintype J] [LinearOrder I] [Nonempty X] [Nonempty Y]

/-- Number of active candidates whose reported colors satisfy the pattern. -/
@[expose] def count (q : Batch T I J X Y) (x : X) (y : Y) :=
  number (q.active x y) (q.reports x y)
/-- Intercept multiplier allowing one group plus the active count divided by `w`. -/
@[expose] def weight (q : Batch T I J X Y) (w : ℕ) (x : X) (y : Y) :=
  1 + ((q.active x y).card:ℝ)/w
/-- Positive shortfall of accepted candidates colored `z` below the scaled uniform target. -/
@[expose] def margin (q : Batch T I J X Y) (θ : ℝ) (z : Word d) (x : X) (y : Y) :=
  pos (θ*(q.count x y * atom d) -
    number (q.active x y) (fun i => q.reports x y i ∧ q.colors x y i = z))

omit [Fintype I] [Fintype J] [LinearOrder I] [Nonempty X] [Nonempty Y] in
theorem sums (θ b : ℝ) (z : Word d) (x : X) (y : Y) :
    (∑ i ∈ q.active x y, Scene.point θ z (q.reports x y i) (q.colors x y i)) =
      θ*(q.count x y*atom d) -
        number (q.active x y) (fun i => q.reports x y i ∧ q.colors x y i = z) ∧
    (∑ i ∈ q.active x y, b*(hit (q.reports x y) i * atom d)) = b*(q.count x y*atom d) := by
  simp only [Scene.point,count,number,hit,sum_sub_distrib,sum_mul,mul_sum,and_true]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  by_cases h : q.reports x y i ∧ q.colors x y i = z <;> simp [h]

theorem Valid.total (s : q.Valid A B w h v) (θ a b : ℝ) (z : Word d)
    (support : ∀ r, 0 ≤ r → deficit θ r ≤ a + b*r)
    (hw : 1 ≤ w) (ha : 0 ≤ a) :
    box A B (q.margin θ z) ≤
      box A B (fun x y => q.weight w x y*a + b*(q.count x y*atom d)) +
      (Fintype.card I+1:ℝ)^(w+1)*((w:ℝ)*(A.card*B.card*(2*T.ε))) := by
  rw [← sub_le_iff_le_add']
  refine le_trans ?_ (Avg.le (s.all θ a b z support hw))
  simp only [box,Avg.sum,← sum_sub_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  have r := Groups.charge_upper hw (q.active x y) ha
    (fun i => Scene.point θ z (q.reports x y i) (q.colors x y i))
    (fun i => b*(hit (q.reports x y) i * atom d))
  rw [(sums (q:=q) θ b z x y).1,(sums (q:=q) θ b z x y).2] at r
  rw [← Avg.sum]
  exact r

end Batch

end PolylogExtractors.ChangeCurve.Color

end

/-! ## The second color on a fixed family of subcells -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}

/-- Test the active slots of each bucket for the prescribed report colors. -/
@[expose] def family (q : Trial) (j : q.Label) (s : q.Name)
    (p : q.Slots j s) (β : q.Reports j) :
    Color.Batch q.T (Fin q.R) (q.Sites j) (q.Bucket j s) q.X where
  addr i b := q.l (p.slot i b)
  right := q.r
  f i u b := q.f u.val (p.slot i b)
  g _ u := q.g u.val
  active := q.active j s p
  patternR r := r = β

theorem width_T (q : Trial) :
    q.T.k ≤ Chart.space (2*q.t+1) q.S q.T := by
  have l := Nat.le_mul_of_pos_left (q.T.k+q.S.a) (by omega : 0 < 2*q.t+1)
  unfold Chart.space
  omega

theorem Valid.rightSize (a : q.Valid w h v) :
    2^(Chart.space (2*q.t+1) q.S q.T) ≤ Fintype.card q.X := by
  simp only [X,Word,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  exact Nat.pow_le_pow_right (by decide) (a.width.trans (by have := a.cells; omega))

theorem Valid.family (a : q.Valid w h v) (c : q.clear j s) (p : q.Slots j s)
    (β : q.Reports j) :
    (q.family j s p β).Valid univ univ w h (maskFee q.t q.ρ v h) := by
  have d := Nat.pow_le_pow_right (by decide : 0 < 2) q.width_T
  refine ⟨fun i => injective_cap (a.left.comp (p.left i))
    ((d.trans (a.enough _ _)).trans_eq card_univ.symm),injective_cap a.right
    ((d.trans a.rightSize).trans_eq card_univ.symm),
    (Nat.add_le_add_left (Nat.mul_le_mul_left w (q.sites j)) _).trans a.count,?_,
    (Fintype.card_fin _).le.trans a.logR,a.tests,a.detect p,?_⟩
  · by_contra! f
    have z := Nat.eq_zero_of_le_zero (show h ≤ 0 by omega)
    have r := a.logR
    rw [z,pow_zero] at r
    have := a.scaleR
    omega
  intro b _ y _ i u k l
  obtain ⟨m,_,e⟩ := active_iff.mp u
  obtain ⟨r,t,_⟩ := active_iff.mp l
  refine ⟨fun z => p.distinct m r (a.left z),?_⟩
  intro o he
  exact c o (e.symm.trans ((congrArg q.seed he.symm).trans (t.2.2 o)))

end PolylogExtractors.ChangeCurve.Trial

end

/-! ## An ordered pair of addresses in one subcell -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}

/-- Index the second original by `none` and each reported site by slot and index. -/
abbrev Partners (q : Trial) (j : q.Label) := Option (Bool × q.Sites j)

theorem partners (q : Trial) (j : q.Label) :
    Fintype.card (q.Partners j) ≤ 2*q.t+1 := by
  simp only [Partners,Fintype.card_option,Fintype.card_prod,Fintype.card_bool]
  exact Nat.succ_le_succ (Nat.mul_le_mul_left 2 (q.sites j))

variable (p : q.Slots j s) (i k : Fin q.R)

/-- Compare the first slot’s name while testing the second slot and both report lists. -/
@[expose] def pair (P : Word q.d → Prop) :
    Chart q.S (q.Partners j) (q.Bucket j s) q.X where
  l b := q.l (p.slot i b)
  r := q.r
  f o b := o.elim (q.l (p.slot k b))
    (fun z => q.f z.2.val (p.slot (if z.1 then i else k) b))
  g o := o.elim q.r (fun z => q.g z.2.val)
  context b y := q.obs (p.slot i b) y = j.1 ∧ q.obs (p.slot k b) y = j.1
  tag o := o.elim P (fun z a => q.parse a = (q.entry j z.2).1)
  target z := q.parse z = s

/-- No reported substitution of `x'` hits the original sum formed with `x`. -/
@[expose] def noncross (q : Trial) (j : q.Label) (x x' y : q.X) :=
  ∀ a : q.Sites j, q.changed a.val x' y ≠ q.source x y

/-- Distinct filled slots with correct markers and no reported substitution from `k` hitting `i`. -/
@[expose] def safe (b : q.Bucket j s) (y : q.X) :=
  (p.filled i b ∧ p.filled k b ∧ i ≠ k) ∧
    q.marks j (p.slot i b) y ∧ q.marks j (p.slot k b) y ∧
    q.noncross j (p.slot i b) (p.slot k b) y

/-- Require each reported color from `β` and leave the second original unrestricted. -/
@[expose] def tone (β : q.Reports j) (o : q.Partners j) (z : Word q.e) :=
  o.elim True (fun u => z = β u.2)

theorem safe_easy : Easy q.n (safe p i k) (crossRank q.t) := by
  have l := Easy.left (n:=q.n) (Y:=q.X) (fun b => p.filled i b ∧ p.filled k b ∧ i ≠ k)
  have d := Easy.all (fun (a : q.Sites j) b y =>
    q.changed a.val (p.slot k b) y ≠ q.source (p.slot i b) y)
    (q.sites j) fun a => (q.shift a.val (p.slot i) (p.slot k)).neg
  exact l.and (((q.label_easy j).pre (p.slot i) id).and
    (((q.label_easy j).pre (p.slot k) id).and d))

end PolylogExtractors.ChangeCurve.Trial

end

/-! ## Expanding the pair chart at prescribed report colors -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}
variable (p : q.Slots j s) (i k : Fin q.R)

/-- The slot is occupied and its decoded candidate agrees with the specified row. -/
@[expose] def keep (q : Trial) (j : q.Label) (s : q.Name) (p : q.Slots j s)
    (β : q.Reports j) (i : Fin q.R) (b : q.Bucket j s) (y : q.X) :=
  p.filled i b ∧ q.matchesRow j β (p.slot i b) y

/-- Indicator of name `s` at the original sum minus its reference probability. -/
@[expose] def centered (q : Trial) (s : q.Name) (x y : q.X) :=
  hit (fun a => a = s) (q.actual x y) - q.prob s

/-- Centered name indicator restricted to occupied slots matching the row. -/
@[expose] def term (β : q.Reports j) (b : q.Bucket j s) (y : q.X) :=
  if q.keep j s p β i b y then q.centered s (p.slot i b) y else 0

/-- The slots differ and no reported substitution from `k` hits the original at `i`. -/
@[expose] def clean (b : q.Bucket j s) (y : q.X) :=
  i ≠ k ∧ q.noncross j (p.slot i b) (p.slot k b) y

theorem core_iff (P : Word q.d → Prop) (b : q.Bucket j s) (y : q.X) :
    (pair p i k P).core b y ↔ P (q.S.G (q.source (p.slot k b) y)) ∧
      q.names j (p.slot i b) y ∧ q.names j (p.slot k b) y := by
  constructor
  · intro a
    exact ⟨a none,fun o => a (some (true,o)),fun o => a (some (false,o))⟩
  rintro ⟨a,c,d⟩ (_|⟨(_|_),o⟩)
  · exact a
  · exact d o
  exact c o

theorem colors_iff (P : Word q.d → Prop) (β : q.Reports j) (b : q.Bucket j s) (y : q.X) :
    (pair p i k P).colors q.T univ (tone β) b y ↔
      q.tones j (p.slot i b) y = β ∧ q.tones j (p.slot k b) y = β := by
  constructor
  · intro a
    exact ⟨funext fun o => a (some (true,o)) (mem_univ _),
      funext fun o => a (some (false,o)) (mem_univ _)⟩
  rintro ⟨a,b⟩ (_|⟨(_|_),o⟩) _
  · trivial
  · exact congrFun b o
  exact congrFun a o

theorem slope_eq (P : Word q.d → Prop) (b : q.Bucket j s) (y : q.X) :
    (pair p i k P).slope b y = q.centered s (p.slot i b) y := rfl

end PolylogExtractors.ChangeCurve.Trial

end

/-! ## Both seed budgets for comparing two addresses -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}
variable (p : q.Slots j s) (i k : Fin q.R)

theorem Valid.pair_budget (a : q.Valid w h v) (P : Word q.d → Prop) :
    (pair p i k P).Budget q.T (2*q.t+1) (crossRank q.t) v := by
  have e (i : Fin q.R) :
      Observed (fun b y => q.obs (p.slot i b) y) q.ρ :=
    fun z => JointCells.pull_level (a.observation z) (p.slot i) id
  have t := a.positive
  have b := a.short
  refine ⟨a.left.comp (p.left i),a.right,q.partners j,a.first,a.second,a.low,?_,?_⟩
  · exact accepts_pair (p:=q.S.call) (e i) (e k) j.1 a.so
      ((show 2 ≤ 2*q.t+1 by omega).trans a.first)
      (by simp only [Wheel.call]; have := a.margin; omega) a.paid
  exact accepts_pair (p:=q.T.call) (e i) (e k) j.1 a.tobs
    ((show 2 ≤ 2*q.t+1 by omega).trans a.second)
    (by simp only [Wheel.call]; have := a.more; have := a.margin; omega) a.colors

theorem Valid.pair_excludes (a : q.Valid w h v) (P : Word q.d → Prop) :
    (pair p i k P).excludes (safe p i k) univ univ := by
  rintro b _ y _ ⟨⟨hi,hk,n⟩,mi,_,t⟩ (_|⟨c,o⟩)
  · intro e
    exact n (p.distinct hi hk (a.left (add_right_cancel e.symm)))
  cases c
  · exact t o
  intro e
  have u := (mi o.val).mpr e
  have z := o.property
  rw [u] at z
  contradiction

theorem Valid.pair_bound (a : q.Valid w h v) (P : Word q.d → Prop) (β : q.Reports j) :
    |box univ univ ((pair p i k P).score q.T univ (tone β) (safe p i k))| ≤
      (Fintype.card (q.Bucket j s):ℝ)*Fintype.card q.X*Chart.error (2*q.t+1) q.S := by
  have u := (a.pair_budget p i k P).compare
    ((a.enough j s).trans_eq card_univ.symm) (a.rightSize.trans_eq card_univ.symm)
    a.more (safe_easy p i k) (a.pair_excludes p i k P) univ (tone β)
  simpa only [card_univ] using u

end PolylogExtractors.ChangeCurve.Trial

end

/-! ## A clean ordered pair costs two seed tests -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}
variable (p : q.Slots j s) (i k : Fin q.R)

theorem score_eq (P : Word q.d → Prop) (β : q.Reports j) (b : q.Bucket j s) (y : q.X) :
    (pair p i k P).score q.T univ (tone β) (safe p i k) b y =
    if clean p i k b y ∧ q.keep j s p β i b y ∧ q.keep j s p β k b y ∧
        P (q.S.G (q.source (p.slot k b) y)) then q.centered s (p.slot i b) y else 0 := by
  rw [Chart.score,core_iff,colors_iff,slope_eq]
  refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
  constructor
  · rintro ⟨⟨a,b⟩,⟨⟨i,k,d⟩,l,m,n⟩,⟨h,u,v⟩,r,s⟩
    exact ⟨⟨d,n⟩,⟨i,⟨a,l,u⟩,r⟩,⟨k,⟨b,m,v⟩,s⟩,h⟩
  rintro ⟨⟨d,n⟩,⟨i,⟨a,l,u⟩,r⟩,⟨k,⟨b,m,v⟩,s⟩,h⟩
  exact ⟨⟨a,b⟩,⟨⟨i,k,d⟩,l,m,n⟩,⟨h,u,v⟩,r,s⟩

/-- Product of the row’s centered contributions, restricted to clean ordered pairs. -/
@[expose] def product (β : q.Reports j) (b : q.Bucket j s) (y : q.X) :=
  if clean p i k b y then term p i β b y * term p k β b y else 0

theorem product_eq (β : q.Reports j) (b : q.Bucket j s) (y : q.X) :
    product p i k β b y =
      (pair p i k (fun a => q.parse a = s)).score q.T univ (tone β) (safe p i k) b y -
      q.prob s * (pair p i k (fun _ => True)).score q.T univ (tone β) (safe p i k) b y := by
  rw [score_eq,score_eq,product,term,term]
  by_cases a : clean p i k b y
  · by_cases h : q.keep j s p β i b y
    · by_cases u : q.keep j s p β k b y
      · simp only [a,h,u,true_and,ite_true,centered,actual,seed,hit]
        by_cases z : q.parse (q.S.G (q.source (p.slot k b) y)) = s <;> simp [z] <;> ring
      simp [u]
    simp [h]
  simp [a]

theorem prob_range (q : Trial) (s : q.Name) : 0 ≤ q.prob s ∧ q.prob s ≤ 1 :=
  avg_hit_bound _

theorem Valid.product (a : q.Valid w h v) (β : q.Reports j) :
    box univ univ (product p i k β) ≤
      2*((Fintype.card (q.Bucket j s):ℝ)*Fintype.card q.X*Chart.error (2*q.t+1) q.S) := by
  have g := a.pair_bound p i k (fun r => q.parse r = s) β
  have t := (mul_le_of_le_one_left (abs_nonneg _) (q.prob_range s).2).trans
    (a.pair_bound p i k (fun _ => True) β)
  rw [two_mul]
  simp only [box,product_eq,sum_sub_distrib,← mul_sum]
  rw [sub_eq_add_neg,← mul_neg]
  exact add_le_add ((le_abs_self _).trans g) ((mul_le_mul_of_nonneg_left
    (neg_le_abs _) (q.prob_range s).1).trans t)

end PolylogExtractors.ChangeCurve.Trial

end

/-! ## At most one exceptional first slot per reported argument -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}
variable (p : q.Slots j s) (i k : Fin q.R)

variable {b : q.Bucket j s} {y : q.X}

theorem term_bound (β : q.Reports j) : |term p i β b y| ≤ 1 := by
  unfold term
  split
  · unfold centered
    obtain ⟨u,t⟩ := q.prob_range s
    have l := hit_bound (fun a => a = s) (q.actual (p.slot i b) y)
    rw [abs_le]
    constructor <;> linarith
  simp

/-- Occupied slots equal to `k` or hit by a reported substitution of `k`. -/
@[expose] def conflicts (p : q.Slots j s) (k : Fin q.R) (b : q.Bucket j s) (y : q.X) :=
  univ.filter (fun i => p.filled i b ∧ ¬clean p i k b y)

theorem Valid.conflict (a : q.Valid w h v) :
    (conflicts p k b y).card ≤ q.t+1 := by
  let G (r : Option (q.Sites j)) := r.elim (q.source (p.slot k b) y) (fun u =>
    q.changed u.val (p.slot k b) y)
  let A := conflicts p k b y
  have u (i : ↥A) : ∃ o, G o = q.source (p.slot i.val b) y := by
    have v := (mem_filter.mp i.property).2.2
    by_cases t : i.val = k
    · exact ⟨none,by rw [t]; rfl⟩
    obtain ⟨o,h⟩ := not_forall.mp (show ¬q.noncross j (p.slot i.val b) (p.slot k b) y
      from fun g => v ⟨t,g⟩)
    exact ⟨some o,not_not.mp h⟩
  choose e he using u
  have inj : Function.Injective e := by
    intro i i' l
    have s := (he i).symm.trans ((congrArg G l).trans (he i'))
    exact Subtype.ext (p.distinct (mem_filter.mp i.property).2.1
      (mem_filter.mp i'.property).2.1 (a.left (add_right_cancel s)))
  have g := Fintype.card_le_of_injective e inj
  rw [Fintype.card_coe,Fintype.card_option] at g
  exact g.trans (Nat.succ_le_succ (q.sites j))

theorem Valid.cross (a : q.Valid w h v) (β : q.Reports j) (b : q.Bucket j s) (y : q.X) :
    (∑ i, (term p i β b y * term p k β b y - Trial.product p i k β b y)) ≤
      (q.t+1:ℝ) * |term p k β b y| := by
  have r := a.conflict (b:=b) (y:=y) p k
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (by exact_mod_cast r :
    ((conflicts p k b y).card:ℝ) ≤ q.t + 1) (abs_nonneg _))
  rw [← nsmul_eq_mul,← sum_const,conflicts,sum_filter]
  refine sum_le_sum fun i _ => ?_
  by_cases c : clean p i k b y
  · simp [Trial.product,c]
  by_cases f : p.filled i b
  · simp only [Trial.product,ite_eq_right c,sub_zero,ite_eq_left (And.intro f c)]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (term_bound p i β)
  simp [Trial.product,c,f,term,keep]

end PolylogExtractors.ChangeCurve.Trial

end
