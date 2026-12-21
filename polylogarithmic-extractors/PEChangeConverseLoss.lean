module

public import PEExpandedTail

public section
noncomputable section

/-! # The retained entropy fits in the field and the unused affine coordinates -/

section

namespace PolylogExtractors.Expanded.Cost.Capacity
open Classical Finset JointCells PolylogExtractors.Dense Dense.Binary

open JointChanges (Plan)
open JointChanges.Account (reserve depth pos floor_ok absorb read_price)
variable {γ : ℝ} {G D R H C n₀ : ℕ} {p : Plan} {v : ListCase}

variable (b : Capacity p R D G n₀)
include b

theorem kept (g : Margins γ G) (k : ℕ) (hk : (1/2+γ)*p.n ≤ k) :
    width γ p.n + (target p.n G + (p.a₀+1)) ≤ k := by
  have u := g.retained (Δ:=0) b.large.1 (k:=k) (by simpa using hk)
  have r := b.room
  rw [Nat.mul_assoc] at r
  have ht : p.a₀+1 ≤ p.n/G := by
    apply (Nat.le_div_iff_mul_le (by have := g.big;omega : 0 < G)).mpr
    rw [Nat.mul_comm]
    refine (Nat.mul_le_mul_left G
      (show p.a₀+1 ≤ scale p.n+(tested p+1) by unfold tested;omega)).trans ?_
    have := b.small
    omega
  omega

theorem avail (hg : 16 ≤ G) : p.m + target p.n G ≤ p.n := by
  have h : p.n/G ≤ p.n/16 := Nat.div_le_div_left hg (by decide)
  have := b.small
  unfold target
  omega

theorem layout (g : Margins γ G) (hg : 16 ≤ G) (s : Size R G n₀)
    (hd : 1 ≤ D) (hr : H*103 ≤ p.C₁) :
    Layout γ R G D H p := by
  have := b.small
  exact ⟨b.ready,b.rank,read_price p hr,b.budget g s hd,b.kept g,
    by unfold target;omega,b.avail hg⟩

end PolylogExtractors.Expanded.Cost.Capacity

end

/-! ## A single threshold for every length and every scheme -/

section

namespace PolylogExtractors.Expanded.Cost
open Classical Finset JointCells PolylogExtractors.Dense Dense.Binary

open JointChanges (Plan)
open JointChanges.Account (reserve depth pos floor_ok absorb read_price)
variable {γ : ℝ} {G D R H C n₀ : ℕ} {p : Plan} {v : ListCase}

theorem supply (h : 0 < γ) (hd : 1 ≤ D) (H : ℕ) :
    ∃ B C R G : ℕ, 1 ≤ B ∧ 1 ≤ C ∧
      ∀ v, valid B v → Layout γ R G D H (spec v C) := by
  obtain ⟨G,g⟩ := margins (show 0 < min γ 1 from lt_min h zero_lt_one)
  have hl : (32:ℝ) ≤ G := g.gap.trans (mul_le_of_le_one_left (by positivity) (min_le_right _ _))
  have hg : 16 ≤ G := by
    have : 32 ≤ G := by exact_mod_cast hl
    omega
  have gm : Margins γ G :=
    ⟨h,g.big,g.gap.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))⟩
  obtain ⟨R,n₀,s⟩ := Binary.size G (by omega)
  let C := 1200 + H*103
  refine ⟨price R D G C n₀,C,R,G,by unfold price;omega,by unfold C;omega,?_⟩
  intro v hv
  exact (capacity (by unfold C;omega) s.pos hv).layout gm hg s hd
    (show H*103 ≤ C from Nat.le_add_left _ _)

end PolylogExtractors.Expanded.Cost

end

/-! ## Hitting every requested seed on a large sum -/

section

namespace PolylogExtractors.Expanded
open Classical Finset PolylogExtractors.Dense Dense.Binary Ordered Compression

open JointChanges (Plan)
variable {p : Plan} {R G D m k : ℕ}

theorem Budget.hit (h : Budget p R G D m k) (X : Word (p.m/4) → Word p.n)
    (Y : Word k → Word p.n) (i : Function.Injective X) (j : Function.Injective Y)
    (g : p.e < p.a₀) (w : Word p.e) :
    ∃ x y, Dense.Seed.many R p.e D m (X x + Y y) = w := by
  let f := fun _ : Fin 0 => X
  let r := fun _ : Fin 0 => id (α:=Word p.n)
  let T := fun (_ : Word k) (_ : Fin 0 → Word p.e) (z : Word p.e) => ind (z=w)
  have e := h.bias (P:=fun _ : Fin 0 => fun _ _ => True) (f:=f) (g:=r)
    (S:=Set.univ) (T:=Set.univ) i j (fun a => Fin.elim0 a) (fun _ _ => trivial)
    (fun _ _ => trivial) (Dense.full le_rfl) (Dense.full le_rfl)
    (by simp) (by simp) (fun a => Fin.elim0 a)
  have a := (Dense.Seed.compare e (by positivity) (T:=T)
    (by intro _ _ z; by_cases b : z=w <;> simp [T,ind,b])).plain
  have b := a.trans (History.Schedule.scaled_fee (le_refl _))
  by_contra! missing
  have vacuous (P : Fin 0 → Prop) : (∀ a, P a) ↔ True :=
    iff_true_intro (fun a => Fin.elim0 a)
  simp only [vacuous,ite_true,T,mean_ind] at b
  simp only [ind,missing,ite_false,zero_sub,
    mul_assoc,← mul_sum,flat_avg,Avg.const,abs_neg,
    abs_of_pos (by positivity : (0:ℝ) < 1/2^p.e)] at b
  exact (one_div_lt_one_div_of_lt (by positivity : (0:ℝ) < 2^p.e)
    (pow_lt_pow_right₀ (by norm_num) g)).not_ge b

end PolylogExtractors.Expanded

end

/-! ## Every legal seed and every suffix occur together -/

section

namespace PolylogExtractors.Expanded.Layout
open Classical Finset JointCells PolylogExtractors.Dense

open JointChanges (Plan Scheme)
variable {γ : ℝ} {R G D H : ℕ} {p : Plan}
  (b : Layout γ R G D H p) (h : LongRead H)

theorem letter (a : Bool) (s : Word p.d) (w : Word p.e) (u : Word (p.m+a.toNat-p.d)) :
    ∃ x, (b.make h a).G x = w ∧ (b.make h a).H s x = u := by
  let A := (b.make h a).H s
  have l : p.m+a.toNat-p.d + target p.n G ≤ p.n := by
    have := b.space
    have := b.setup.sizes
    have := Bool.toNat_le a
    omega
  obtain ⟨Y,j,c,d⟩ := Scheme.some_fiber A l
  obtain ⟨z,hz⟩ := b.onto h a s (u-c)
  obtain ⟨X,i,r,e⟩ := Scheme.some_fiber A (show p.m+a.toNat-p.d + p.m/4 ≤ p.n by
    have := b.short;omega)
  obtain ⟨t,ht⟩ := b.onto h a s r
  have g : p.e < p.a₀ := by
    have j := b.setup.sizes
    have f := Nat.le_mul_of_pos_left p.e (by omega : 0 < p.t+1)
    unfold JointChanges.Plan.a₀
    rw [mul_assoc]
    omega
  obtain ⟨x,y,o⟩ := b.seed.hit (fun x => X x+t) (fun y => Y y+z)
    (fun _ _ b => i (add_right_cancel b)) (fun _ _ b => j (add_right_cancel b)) g w
  refine ⟨X x+t+(Y y+z),o,?_⟩
  have f : ∀ x y, A (x+y) = A x + A y := (b.strong h a).1 s
  change A t = r at ht
  change A z = u-c at hz
  change A _ = _
  rw [f,f,f,d,e,ht,hz,show r+r = 0 from funext fun _ => CharTwo.add_self_eq_zero _,
    zero_add,add_sub_cancel]

theorem active (a : Bool) (w : Word (p.m+a.toNat)) :
    (∃ x, (b.make h a).eval x = w) ↔ p.legal a (number w) := by
  have hd : p.d ≤ p.m+a.toNat := by have := b.setup.sizes;omega
  rw [b.setup.allowed hd]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,⟨(b.make h a).G x,rfl⟩,_,rfl⟩
  rintro ⟨s,⟨y,rfl⟩,u,rfl⟩
  obtain ⟨x,z,l⟩ := b.letter h a (p.parse a y) y u
  exact ⟨x,by simp only [Scheme.eval,z,l]⟩

end PolylogExtractors.Expanded.Layout

end

/-! ## The exact alphabet with either input fixed -/

section

namespace PolylogExtractors.Expanded.Layout
open Classical Finset JointCells PolylogExtractors.Dense

variable {γ : ℝ} {R G D H C : ℕ} {v : ListCase} {a : Bool}
    (b : Layout γ R G D H (spec v C)) (h : LongRead H)

private theorem both {n l : ℕ} (f : Word n → Word l) (z : Word n) (w : Word l) :
    ((∃ x, f (x+z) = w) ↔ ∃ x, f x = w) ∧ ((∃ y, f (z+y) = w) ↔ ∃ x, f x = w) := by
  constructor
  · exact ⟨fun ⟨x,e⟩ => ⟨_,e⟩, fun ⟨x,e⟩ => ⟨x-z,by rw [sub_add_cancel,e]⟩⟩
  exact ⟨fun ⟨x,e⟩ => ⟨_,e⟩, fun ⟨x,e⟩ => ⟨x-z,by rw [add_sub_cancel,e]⟩⟩

theorem alphabet (a : Bool) : (spec v C).alphabet a (b.output h a) := by
  intro z w
  rw [← b.active h a w]
  exact both (b.make h a).eval z w

theorem full : v.onto .sum (b.output h false) := by
  intro w
  exact (b.active h false w).mpr (Nat.mod_lt _ (by positivity : 0 < (2:ℕ)^(spec v C).d))

end PolylogExtractors.Expanded.Layout

end

/-! ## Instantiating the coordinates at the same entropy threshold -/

section

open Classical Finset
namespace PolylogExtractors.Coordinates

open PolylogExtractors.Dense JointCells Expanded

theorem dense_changes {γ : ℝ} {D : ℕ} (h : 0 < γ) (hd : 1 ≤ D) :
    Coordinates.construction γ D := by
  obtain ⟨u⟩ := Dense.Cells.supplied staggered_reads
  obtain ⟨B,C,R,G,hb,hc,w⟩ := Cost.supply h hd u.C
  have base (i : {v : ListCase // valid B v}) : Layout γ R G D u.C (spec i.val C) :=
    w i.val i.property
  have extra (i : {v : ListCase // valid B v ∧ v.second}) :
      Layout γ R G D u.C (spec i.val C) := w i.val i.property.1
  refine ⟨B,C,(fun n => Binary.menu n R),hb,hc,Binary.menu_least_tower R,
    (fun v hv => (w v hv).seed.power.field),⟨fun i => (base i).output u.right false,fun i => ?_,?_⟩,
    ⟨fun i => (extra i).output u.right true,fun i => ?_,?_⟩⟩
  · exact ⟨(base i).secure u.right Tilt.lastBit (by simp),(base i).full u.right,
      (base i).alphabet u.right false⟩
  · exact Layout.program (z:=fun i : {v : ListCase // valid B v} => i.val)
      (C:=C) base u.right false
  · exact ⟨(extra i).secure u.right Tilt.lastBit (fun _ => i.property.2),
      (extra i).alphabet u.right true⟩
  exact Layout.program (z:=fun i : {v : ListCase // valid B v ∧ v.second} => i.val)
    (C:=C) extra u.right true

end PolylogExtractors.Coordinates

end

/-! ## The one-sided obstruction with a uniform disclosed column -/

section

namespace PolylogExtractors.Expanded
open Classical Finset

theorem Protected.attack_le {v : ListCase} {mode : Mode} {l : ℕ}
    {F : Word v.n × Word v.n → Word l}
    (b : Protected v mode F) {r : ℝ} (a : rowAttack mode F v.k v.t v.obs r) : r ≤ v.eps := by
  obtain ⟨p,hp,A,f,y,s⟩ := a
  exact s.trans (b p hp A f y)

/-- The reserved-list step of the converse. Exclude one report list at every
    observation value. The remaining count H makes B*M*H integral even at b = 1. -/
@[expose] def ReservedRows : Prop :=
  ∀ (mode : Mode) (n k t l u b : ℕ), 0 < n → k ≤ n → 1 ≤ t → 1 ≤ b →
    ∀ F : Word n × Word n → Word l, 2 ≤ letters mode F →
      let K := (2:ℝ)^k
      let M := (letters mode F : ℝ)
      let J := (2:ℝ)^u * M^t
      let H := J - (2:ℝ)^u
      let θ := M / (2:ℝ)^l
      let ε := 1/(2:ℝ)^b
      let B := 1/(8*ε^2)
      let p := B*M*H/K
      B*M*J ≤ K → rowAttack mode F k t u
        (1-θ + p*(excess θ B - (1-θ) - 1/H/2 - Real.sqrt (1/(B*M))/2) - t/(2:ℝ)^n)

end PolylogExtractors.Expanded

end

/-! ## Shortening the report list and forcing a large column -/

section

namespace PolylogExtractors.Expanded
open Classical Finset ListCase

variable {v : ListCase} {m l : ℕ} {mode : Mode}

theorem Protected.shorten {F : Word v.n × Word v.n → Word m} (h : Protected v mode F)
    (u : l ≤ m) :
    ∃ F' : Word v.n × Word v.n → Word l,
      Protected v mode F' ∧ (fullColumn mode F → fullColumn mode F') := by
  obtain ⟨e,a⟩ := Urn.head_bits u
  refine ⟨e ∘ F,?_,?_⟩
  · intro p hp A f y₀
    exact (shorter mode F f (fun _ _ => y₀) e a p (PolylogExtractors.flat univ)
      (fun _ y => y) (fun x _ => A x)).trans (h p hp A f y₀)
  rintro ⟨y,t⟩
  refine ⟨y,Function.Surjective.comp ?_ t⟩
  intro z
  by_contra w
  push Not at w
  have k := a (fun x => if x = z then 1 else 0)
  simp [avg,w] at k
  exact (ne_of_gt (by positivity)) k.symm

variable {F : Word v.n × Word v.n → Word l}

theorem Protected.range (b : Protected v mode F) (k : v.k ≤ v.n) :
    1-v.eps ≤ (letters mode F:ℝ) / 2^l := by
  let p := PolylogExtractors.flat (univ : Finset (Word v.n))
  have a : Source p v.k := from_flat (by
    rw [card_univ,TV.card]
    exact Nat.pow_le_pow_right (by decide) k)
  let f := (fun (_ : Fin v.t) (x : Word v.n) => x)
  let A := fun (_ _ : Word v.n) => (0 : Word v.obs)
  let out := fun x y => F (read mode x y)
  let C := fun y => univ.image (fun x => out x y)
  let R := fun x y => (y,A x y,reports mode f (fun _ _ => 0) F x y)
  let T := fun r : Word v.n × Word v.obs × (Fin v.t → Option (Word l)) =>
    fun z => if z ∈ C r.1 then (1:ℝ) else 0
  have t : ∀ r z, 0 ≤ T r z ∧ T r z ≤ 1 := by
    intro r z
    unfold T
    split <;> norm_num
  have h : TV.score p p (fun _ _ => 1) R out T ≤ v.eps :=
    (TV.bounded t).trans (b p a (fun _ => 0) f 0)
  let m := (letters mode F:ℝ)/2^l
  have e : 1-m ≤ TV.score p p (fun _ _ => 1) R out T := by
    trans ∑ x, ∑ y, p x*p y*(1-m)
    · simp only [← sum_mul,← mul_sum,a.2.1,one_mul,le_refl]
    apply sum_le_sum
    intro x _
    apply sum_le_sum
    intro y _
    have g : T (R x y) (out x y) = 1 :=
      ite_eq_left (mem_image.mpr ⟨x,mem_univ _,rfl⟩)
    rw [g,mul_one]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (a.1 x) (a.1 y))
    apply sub_le_sub_left
    simp only [avg,T,R,sum_boole,TV.card_real,m]
    rw [filter_mem_eq_inter,univ_inter]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Labels.small mode F univ y)
      (by positivity)
  exact sub_le_comm.mp (e.trans h)

end PolylogExtractors.Expanded

end

/-! ## Bounding the marker, replacement and variance errors -/

section

open Classical Finset
namespace PolylogExtractors.JointChanges

open ListCase
variable {v : ListCase} {c n l m t : ℕ} {mode : Mode}

theorem Prepared.power_gap (h : Prepared v c) : (v.m+2)*v.t+2*(basis v c).u ≤ v.effective := by
  have z : (v.t+1)*v.m+2*v.b ≤ v.effective+2 := h.ent.1
  have b : 1 ≤ v.b := h.accuracy
  have l : (basis v c).u+1 ≤ (basis v c).d := h.sizes.1
  have d : 1 ≤ (basis v c).e := by have := h.sizes; omega
  have β : 1000*(16*(v.t+1)*(basis v c).e) ≤ v.m := h.room
  have α : 16*(v.t+1) ≤ 16*(v.t+1)*(basis v c).e := Nat.le_mul_of_pos_right _ d
  have w := h.ordered.2.2
  change (basis v c).d ≤ (basis v c).e ∧ 1000*(basis v c).e ≤ v.m at w
  rw [add_mul,one_mul] at z
  rw [add_mul,mul_comm v.m]
  omega

theorem Prepared.image_error (h : Prepared v c) {M : ℝ}
    (p : (2:ℝ)^v.m ≤ M) (a : M ≤ 2^(v.m+2)) :
    1/M^v.t + Real.sqrt (M^v.t / 2^v.effective)/2 + v.t*(2/(2:ℝ)^v.n) ≤ v.eps/100 := by
  have e : (1:ℝ) ≤ M := (one_le_pow₀ (by norm_num)).trans p
  have j : (2:ℝ)^(basis v c).u ≤ M^v.t := by
    have g : (basis v c).u ≤ v.m := (Nat.le_succ _).trans (h.sizes.1.trans
      (h.sizes.2.1.trans h.sizes.2.2.1))
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (by omega : (basis v c).u ≤ v.m)).trans (p.trans (le_self_pow₀ e (Nat.ne_of_gt h.changes)))
  have j₁ : 1/M^v.t ≤ (basis v c).δ := one_div_le_one_div_of_le (by positivity) j
  have d : 0 < (basis v c).δ := by unfold Plan.δ; positivity
  have j₂ : Real.sqrt (M^v.t / 2^v.effective) ≤ (basis v c).δ := by
    refine Real.sqrt_le_iff.mpr ⟨d.le,?_⟩
    rw [Plan.δ,div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    calc
      _ ≤ ((2:ℝ)^(v.m+2))^v.t * (2^(basis v c).u)^2 := by gcongr
      _ = (2:ℝ)^((v.m+2)*v.t+2*(basis v c).u) := by
        rw [← pow_mul,← pow_mul,← pow_add,mul_comm 2 (basis v c).u]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) h.power_gap
  have j₃ : (v.t:ℝ) / 2^v.n ≤ (basis v c).δ :=
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        ((show v.m ≤ v.k by have : 2*v.m ≤ v.k := h.valid_m; omega).trans h.cap))).trans h.deep
  have r : (basis v c).δ * ((v.t:ℝ)+1) * 10^30 ≤ v.eps^2 := h.roundoff
  have t := mul_nonneg d.le (Nat.cast_nonneg (α := ℝ) v.t)
  have u : v.eps^2 ≤ v.eps := by
    simpa only [sq,mul_one] using mul_le_mul_of_nonneg_left v.eps_le_one v.eps_pos.le
  rw [← mul_div_assoc, mul_comm (v.t:ℝ),mul_div_assoc]
  linarith only [r,t,u,d,j₁,j₂,j₃]

end PolylogExtractors.JointChanges

end
