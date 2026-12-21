module

public import PEExpandedUncrossed

public section
noncomputable section

/-! # The rational-change comparison on arbitrary independent sources -/

section

namespace PolylogExtractors.Expanded.Layout
open Classical Finset JointCells PolylogExtractors.Dense

variable {γ : ℝ} {R G D H C : ℕ} {v : ListCase} {a : Bool}
    (b : Layout γ R G D H (spec v C)) (h : LongRead H)

@[expose] def output (a : Bool) (w : Word v.n × Word v.n) : Word (v.m+a.toNat) :=
  (b.make h a).eval w.1

theorem population {n k : ℕ} {μ : Word n → ℝ} (r : Source μ k) : 2^k ≤ Fintype.card (Word n) := by
  have s := sum_le_sum (s:=univ) (f:=μ) (g:=fun _ => (1:ℝ)/2^k) (fun x _ => r.2.2 x)
  rw [r.2.1,sum_const,card_univ,nsmul_eq_mul,mul_one_div,le_div_iff₀ (by positivity),one_mul] at s
  exact_mod_cast s

/-- The coordinates and program are fixed before the input laws and partition.
The second input is disclosed along with the joint observation and reports. -/
theorem secure (bit : JointChanges.LastBit) (more : a = true → v.second) :
    Coordinates.robust γ (fun n => Dense.Binary.menu n R) D v (b.output h a) := by
  intro l hl μ ν hp hq c A ho f g hg
  let F := b.output h a
  let Q := reports .sum f g F
  let out := fun x y => F (read .sum x y)
  obtain ⟨T,d,t⟩ := TV.optimal μ ν (fun _ _ => 1) (fun x y => (y,A x y,Q x y)) out
  let W (x y) := T (y,A x y,Q x y) (out x y) - avg (T (y,A x y,Q x y))
  obtain ⟨X,Y,i,j,e⟩ := Supports.select2 μ ν hp hq (population hp) (population hq) W
  rw [← t,TV.score]
  simp only [mul_one]
  apply e.trans
  let q := trial (b.make h a) X Y (fun x y => A (X x) (Y y)) f g
  have r : q.Access R G D (count D v.t) (target v.n G) (c ∘ Y) := by
    refine ⟨⟨b.setup,more,i,j,b.strong h a⟩,b.seed,b.parts l hl,?_,?_,rfl⟩
    · exact fun w z => (ho w z).pull X Y (fun _ a => a)
    intro w z
    obtain ⟨K,bK,mK⟩ := hg w z
    refine ⟨K,bK,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact mK _ hy
  refine Expanded.flat bit r.good (fun x y => Q (X x) (Y y)) ?_
    (fun y z a => T (Y y,z,a)) (fun _ _ _ _ => d _ _)
  intro x y u
  simp only [reports,read,cond,Prod.mk.injEq,and_true,Q,F,output]
  congr 1

end PolylogExtractors.Expanded.Layout

end

/-! ## Evaluation of the corrected sum construction -/

section

namespace PolylogExtractors.Expanded.Layout
open Classical Finset JointCells PolylogExtractors.Dense

open JointChanges (Plan Port)
variable {γ : ℝ} {R G D H : ℕ} {I : Type} {N : I → ℕ} {v : I → ℕ → ℕ}
  {p : I → Plan} (h : LongRead H) (e : Port N v p) (b : ∀ i, Layout γ R G D H (p i))
  (a : Bool) {s : (i : I) → Word (p i).d} {x : (i : I) → Word (p i).n}

include e

theorem compute (j : Program N v (fun i => number (x i))) :
    Program N v (fun i => number (((b i).make h a).eval (x i))) := by
  let u := fun i => ((b i).make h a).G (x i)
  let s := fun i => (p i).parse a (u i)
  have d := e.names.add e.names
  have r : Small N v (fun i => count D (p i).t) :=
    (((Small.const 2).mul (e.changes.add (.const 1))).mul (.const (Poles.limit D))).add (.const 1)
  have k : Program N v (fun i => number (u i)) := Dense.Seed.many_program R D e.ambient d r (w:=x) j
  have t := e.parse (fun i => (b i).setup) a (z:=u) k
  have y := corrected h e b a (s:=s) (x:=x) t j
  refine (t.add (e.names.shift.mul y)).agree fun i => ?_
  have w : (p i).d ≤ (p i).m+a.toNat := by have := (b i).setup.sizes;omega
  exact (Plan.packed w (s i) (((b i).make h a).H (s i) (x i))).symm

end PolylogExtractors.Expanded.Layout

end

/-! ## The six numerical parameters and the sum register -/

section

namespace PolylogExtractors.Expanded.Layout
open Classical Finset JointCells PolylogExtractors.Dense

open JointChanges (Plan Port)
variable {γ : ℝ} {R G D H C : ℕ} {I : Type} {z : I → ListCase}

theorem bounds {p : Plan} (b : Layout γ R G D H p) :
    p.k ≤ p.v.n ∧ p.b ≤ p.n ∧ p.t ≤ p.n ∧ p.obs ≤ p.n ∧ p.ρ ≤ p.n := by
  have := b.dim
  have := b.setup.cap
  have := b.setup.valid_m
  have := b.setup.obs_le
  have := b.setup.obs_bound
  have := b.setup.many
  have := b.rank
  omega

theorem parameters (b : ∀ i, Layout γ R G D H (spec (z i) C)) :
    Port (Port.size z) (Port.inputs z) (fun x => spec (z x.1) C) := by
  let u := Bounded.self (Port.size z)
  have n : Small (Port.size z) (Port.inputs z) (Port.size z) := .reg 0 (fun _ => rfl) u
  exact ⟨n,n,.reg 1 (fun _ => rfl) (u.of_le fun x => (b x.1).bounds.1),
    .reg 2 (fun _ => rfl) (u.of_le fun x => (b x.1).bounds.2.1),
    .reg 3 (fun _ => rfl) (u.of_le fun x => (b x.1).bounds.2.2.1),
    .reg 4 (fun _ => rfl) (u.of_le fun x => (b x.1).bounds.2.2.2.1),
    .reg 5 (fun _ => rfl) (u.of_le fun x => (b x.1).bounds.2.2.2.2),.const C⟩

theorem program (b : ∀ i, Layout γ R G D H (spec (z i) C)) (h : LongRead H) (a : Bool) :
    Program (Port.size z) (Port.inputs z) (fun x => number ((b x.1).output h a x.2)) := by
  let u := Bounded.self (Port.size z)
  have j : Program (Port.size z) (Port.inputs z) (fun x => number x.2.1) :=
    Program.reg 6 (fun _ => rfl) (u.word fun x => x.2.1)
  exact compute h (parameters b) (fun x => b x.1) a (x:=fun x => x.2.1) j

end PolylogExtractors.Expanded.Layout

end

/-! ## The logarithmic factor covers the name length -/

section

namespace PolylogExtractors.Expanded.Cost
open Classical Finset JointCells PolylogExtractors.Dense Dense.Binary

open JointChanges (Plan)
open JointChanges.Account (reserve depth pos floor_ok absorb read_price)
variable {γ : ℝ} {G D R H C n₀ : ℕ} {p : Plan} {v : ListCase}

abbrev poles (D : ℕ) := 2*Poles.limit D+1
abbrev fixed (R D G n₀ : ℕ) :=
  2^R * Poles.cost D * poles D ^ 2 + D + poles D + 4*G + n₀ + 1

abbrev bank (G C : ℕ) := 2^20*G*C
abbrev price (R D G C n₀ : ℕ) :=
  16*reserve (bank G C) + 2^22*G + fixed R D G n₀ + 8

theorem spend (hc : 1 ≤ C) (hg : 1 ≤ G)
    (h : valid (price R D G C n₀) v) :
    let q := spec v C
    q.t+1 ≤ q.k ∧ fixed R D G n₀*(q.t+1)^2 ≤ q.k ∧
    2^20*G*((q.t+1)*q.d) ≤ q.m ∧ 2^20*G*q.ρ ≤ q.m := by
  let q := spec v C
  let N := q.t+1
  let L := depth N
  let T := price R D G C n₀
  let Z := bank G C
  have hn : 1 ≤ N := Nat.succ_pos _
  have hl : 1 ≤ L := JointChanges.Account.pos hn
  have hb : 1 ≤ q.B := by have := q.basic; omega
  have hz : 1 ≤ Z := Nat.mul_pos (Nat.mul_pos (by decide) hg) hc
  have hh : T*(N^2*L*q.B + N*q.ρ) ≤ q.k := h.2.2.2.2
  have hf : T*(N^2*L*q.B) ≤ q.k := (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans hh
  have hs : N^2 ≤ N^2*L*q.B := (Nat.le_mul_of_pos_right _ hl).trans
    (Nat.le_mul_of_pos_right _ hb)
  have hw : 8*(q.B*N) ≤ q.k := by
    have hx : q.B*N ≤ N^2*L*q.B := by
      rw [Nat.mul_comm q.B]
      exact Nat.mul_le_mul_right _ ((Nat.le_self_pow (by decide) N).trans
        (Nat.le_mul_of_pos_right _ hl))
    exact (Nat.mul_le_mul (by unfold T price; omega) hx).trans hf
  obtain ⟨h₁,h₂⟩ := floor_ok q hw
  refine ⟨h₁,(Nat.mul_le_mul (by unfold T price;omega) hs).trans hf,?_,?_⟩
  · have ht : N ≤ 2^(7*L) :=
      (show N ≤ 2*N by omega).trans ((Nat.le_pow_clog (by decide : 1 < 2) (2*N)).trans
        (Nat.pow_le_pow_right (by decide) (show L ≤ 7*L by omega)))
    have hr : 2*N*(reserve Z*q.B*N*L) ≤ 2*N*q.m := by
      refine le_trans ?_ (hf.trans h₂)
      rw [show 2*N*(reserve Z*q.B*N*L) = 2*reserve Z*(N^2*L*q.B) by ring]
      exact Nat.mul_le_mul_right _ (by unfold T price Z; omega)
    have u := absorb hb hz hn hl ht (Nat.le_of_mul_le_mul_left hr (by omega))
    change 2^20*G*(N*(C*q.B*q.J)) ≤ q.m
    exact le_trans (le_of_eq (show 2^20*G*(N*(C*q.B*q.J)) = Z*q.B*N*q.J by
      unfold Z bank; ring)) u
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2*N)
  refine le_trans ?_ (hh.trans h₂)
  rw [show 2*N*(2^20*G*q.ρ) = 2^21*G*(N*q.ρ) by ring]
  exact Nat.mul_le_mul (by unfold T price;omega) (Nat.le_add_left _ _)

end PolylogExtractors.Expanded.Cost

end

/-! ## Room for the affine suffix, observation and rational comparisons -/

section

namespace PolylogExtractors.Expanded.Cost
open Classical Finset JointCells PolylogExtractors.Dense Dense.Binary

open JointChanges (Plan)
open JointChanges.Account (reserve depth pos floor_ok absorb read_price)
variable {γ : ℝ} {G D R H C n₀ : ℕ} {p : Plan} {v : ListCase}

structure Capacity (p : Plan) (R D G n₀ : ℕ) : Prop where
  ready : p.Setup
  fixedCost : fixed R D G n₀*(p.t+1)^2 ≤ p.k
  high : 2*p.k ≤ p.n
  rank : p.ρ ≤ p.n
  pairs : p.t+1 ≤ p.k
  room : 256*G*(scale p.n+(tested p+1)) ≤ p.m/4

theorem capacity (hc : 1200 ≤ C) (hg : 1 ≤ G)
    (h : valid (price R D G C n₀) v) :
    Capacity (spec v C) R D G n₀ := by
  let q := spec v C
  obtain ⟨hu,hf,hd,hr⟩ := spend (by omega : 1 ≤ C) hg h
  have hk : 2*q.k ≤ q.n := h.2.1
  have hw : 1200*q.B ≤ q.d :=
    (Nat.mul_le_mul_right q.B hc).trans (Nat.le_mul_of_pos_right _ (show 0 < q.J by
      unfold Plan.J; omega))
  have ht : scale q.n + 1 ≤ (q.t+1)*q.d := by
    apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos q.t))
    have := q.basic
    unfold Plan.B at *
    omega
  have ha : q.a₀ = 32*((q.t+1)*q.d) := by unfold Plan.a₀ Plan.e; ring
  have hl : tested q = 36*((q.t+1)*q.d) + 2*q.ρ := by
    unfold tested
    rw [ha]
    change (2*q.t+1+1)*(q.d+q.d) + 2*q.ρ + 32*((q.t+1)*q.d) = _
    ring
  change 2^20*G*((q.t+1)*q.d) ≤ q.m at hd
  change 2^20*G*q.ρ ≤ q.m at hr
  change q.t+1 ≤ q.k at hu
  rw [Nat.mul_assoc] at hd hr
  have hm := Nat.le_mul_of_pos_left ((q.t+1)*q.d) hg
  have hb : q.Setup := by
    refine ⟨h.1,by have : 2*v.k ≤ v.n := h.2.1;exact show v.k ≤ v.n by omega,
      h.2.2.2.1,h.2.2.1,by omega,?_,by omega⟩
    unfold Plan.u
    omega
  refine ⟨hb,hf,hk,?_,hu,?_⟩
  · change q.ρ ≤ q.n
    have := Nat.le_mul_of_pos_left q.ρ hg
    have := hb.valid_m
    omega
  change 256*G*(scale q.n+(tested q+1)) ≤ q.m/4
  have hx := Nat.mul_le_mul_left G (show scale q.n+(tested q+1) ≤
      37*((q.t+1)*q.d)+2*q.ρ by omega)
  rw [Nat.mul_add G (37*_),
    Nat.mul_left_comm G 37,Nat.mul_left_comm G 2] at hx
  rw [Nat.mul_assoc]
  omega

end PolylogExtractors.Expanded.Cost

end

/-! ## Field size and degree bounds for all rational changes -/

section

namespace PolylogExtractors.Expanded.Cost.Capacity
open Classical Finset JointCells PolylogExtractors.Dense Dense.Binary

open JointChanges (Plan)
open JointChanges.Account (reserve depth pos floor_ok absorb read_price)
variable {γ : ℝ} {G D R H C n₀ : ℕ} {p : Plan} {v : ListCase}

variable (b : Capacity p R D G n₀)
include b

theorem baseline : fixed R D G n₀ ≤ p.n := by
  have u := Nat.le_mul_of_pos_right (fixed R D G n₀)
    (Nat.pow_pos (Nat.succ_pos p.t) (n:=2))
  exact (u.trans b.fixedCost).trans (by have := b.high;omega)

omit b in
theorem count_le : count D p.t ≤ poles D*(p.t+1) := by
  unfold count poles
  rw [Nat.add_mul,one_mul,show 2*(p.t+1)*Poles.limit D = 2*Poles.limit D*(p.t+1) by ring]
  omega

theorem total : count D p.t ≤ p.n := by
  have u := b.fixedCost
  refine (count_le (D := D) (p := p)).trans
    ((Nat.mul_le_mul (by unfold fixed;omega : poles D ≤ fixed R D G n₀)
      (Nat.le_self_pow (by decide : 2 ≠ 0) _)).trans ?_)
  have := b.high
  omega

theorem poles_fit (hd : 1 ≤ D) : Poles.Room (menu p.n R) D (count D p.t) := by
  refine ⟨hd,Nat.succ_pos _,?_⟩
  have hx := Nat.mul_le_mul_left (2^R*Poles.cost D)
    (Nat.pow_le_pow_left (count_le (D := D) (p := p)) 2)
  rw [mul_pow (poles D),← Nat.mul_assoc, Nat.mul_assoc (2^R) (Poles.cost D)] at hx
  apply Nat.lt_of_mul_lt_mul_left (a:=2^R)
  refine lt_of_lt_of_le ?_ (menu_width p.n R)
  have hz := b.fixedCost
  have hm := Nat.mul_le_mul_right ((p.t+1)^2)
    (show 2^R*Poles.cost D*poles D^2 ≤ fixed R D G n₀ by unfold fixed;omega)
  have := b.high
  have := b.pairs
  omega

theorem degree :
    (p.need.R+1)*count D p.t*D*count D p.t ≤ p.n^8 := by
  have hn : 1 ≤ p.n := by have := b.ready.many;omega
  have hh : p.need.R+1 ≤ p.n := by
    change 2*p.t+1+1 ≤ p.n
    have := b.high
    have := b.pairs
    omega
  have hd : D ≤ p.n := by have := b.baseline;unfold fixed at *;omega
  exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hh b.total) hd) b.total).trans
    ((le_of_eq (show p.n*p.n*p.n*p.n = p.n^4 by ring)).trans
      (Nat.pow_le_pow_right hn (by decide)))

end PolylogExtractors.Expanded.Cost.Capacity

end

/-! ## The two discarded masses in the comparison -/

section

namespace PolylogExtractors.Expanded.Cost.Capacity
open Classical Finset JointCells PolylogExtractors.Dense Dense.Binary

open JointChanges (Plan)
open JointChanges.Account (reserve depth pos floor_ok absorb read_price)
variable {γ : ℝ} {G D R H C n₀ : ℕ} {p : Plan} {v : ListCase}

variable (b : Capacity p R D G n₀)
include b

theorem large : 4*G ≤ p.n ∧ n₀ ≤ p.n := by
  have := b.baseline
  unfold fixed at *
  omega

theorem small : 4*p.m ≤ p.n := by
  have := b.ready.valid_m
  have := b.high
  omega

theorem tail (hg : 1 ≤ G) :
    p.need.R*(D+1)*2^(tested p+1) ≤ 2^(target p.n G) := by
  have hn : p.n ≤ 2^scale p.n := by
    refine (show p.n ≤ 2*p.n by omega).trans ((Nat.le_pow_clog (by decide : 1 < 2) _).trans ?_)
    exact Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
  have hi : p.need.R ≤ p.n := by
    change 2*p.t+1 ≤ p.n
    have := b.high
    have := b.pairs
    omega
  have hd : D+1 ≤ p.n := by have := b.baseline; unfold fixed at *; omega
  have hu := b.room
  rw [Nat.mul_assoc] at hu
  have := b.small
  have := Nat.le_mul_of_pos_left (scale p.n+(tested p+1)) hg
  refine (Nat.mul_le_mul_right (2^(tested p+1))
    (Nat.mul_le_mul (hi.trans hn) (hd.trans hn))).trans ?_
  rw [←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold target;omega)

theorem budget (g : Margins γ G) (s : Size R G n₀) (hd : 1 ≤ D) :
    Budget p R G D (count D p.t) (target p.n G) := by
  have h := g.field_space s b.large.1 b.large.2 (w:=p.n) le_rfl (Nat.le_succ _)
  have := b.small
  refine ⟨⟨s.pos,h.1,h.2,by omega,b.room⟩,?_,b.poles_fit hd,?_,b.degree,b.tail s.pos⟩
  · have := b.ready.ordered
    omega
  change (2*p.t+1)*Poles.limit D < 2*(p.t+1)*Poles.limit D + 1
  exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (by omega))

end PolylogExtractors.Expanded.Cost.Capacity

end
