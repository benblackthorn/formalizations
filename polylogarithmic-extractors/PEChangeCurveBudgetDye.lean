module

public import PEChangeCurveColorFee

public section
noncomputable section

/-! # Comparison of the first name with prescribed reported names and colors -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Hybrid.Chart

variable {X Y I : Type} {n d e v r j : ℕ} {S : Wheel n d} {T : Wheel n e}
  {A : Finset X} {B : Finset Y} {q : Chart S I X Y} {D : X → Y → Prop} {E : Finset I}

variable [Fintype I] [Nonempty X] [Nonempty Y] {w : ℕ}

theorem Budget.compare (h : q.Budget T r v w)
    (x : 2^(space r S T) ≤ A.card) (y : 2^(space r S T) ≤ B.card)
    (z : S.a ≤ T.a) (p : Easy n D v) (l : q.excludes D A B)
    (E : Finset I) (b : I → Word e → Prop) :
    |box A B (q.score T E b D)| ≤ A.card * B.card * error r S := by
  let : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  have a := (card_le_univ E).trans h.sites
  exact (retain_colors h (show E.card+0 ≤ r by omega) p l b).trans (price_le a z x y)

end PolylogExtractors.ChangeCurve.Hybrid.Chart

end

/-! ## Retaining two arbitrary observations as level tests -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Hybrid

variable {X Y I U W : Type} {k n m d r t s j : ℕ} {p : Seed}

variable {C D : X → Y → Prop} {v u ρ z : ℕ}

theorem weaken_level {f : Word p.n → Word p.n → ℝ}
    (a : LevelTest f ρ z) (h : ρ ≤ p.ρ) : LevelTest f p.ρ z := by
  obtain ⟨s,Ω,i,q,M,hq,hs,hM,he⟩ := a
  exact ⟨s,Ω,i,q,M,hq,hs,fun j => (hM j).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ h))),he⟩

theorem accepts_pair [Finite Y] {A B : X → Y → Word u} (a : Observed A ρ)
    (b : Observed B ρ) (z : Word u)
    (hρ : ρ ≤ p.ρ) (c : 2 ≤ p.R) (fit : u+4 ≤ scale p.n + p.a + p.d)
    (cost : 32*(v+1) ≤ p.ρ+1) :
    Accepts p (fun x y => A x y = z ∧ B x y = z) v := by
  intro D r σ τ
  let C (i : Fin 3) (x y : Word p.n) := if i = 0 then A (σ x) (τ y) = z
    else if i = 1 then B (σ x) (τ y) = z else D (σ x) (τ y)
  refine ⟨3,by omega,C,?_,?_⟩
  · intro i
    by_cases f : i = 0
    · simp only [C,ite_eq_left f]
      exact ⟨_,by omega,fit,weaken_level (JointCells.pull_level (a z) σ τ) hρ⟩
    by_cases g : i = 1
    · simp only [C,ite_eq_right f,ite_eq_left g]
      exact ⟨_,by omega,fit,weaken_level (JointCells.pull_level (b z) σ τ) hρ⟩
    simp only [C,ite_eq_right f,ite_eq_right g]
    exact ⟨4,le_rfl,by omega,r.level cost σ τ⟩
  intro x y
  constructor
  · rintro ⟨⟨e,h⟩,k⟩ i
    simp [C,e,h,k]
  · exact fun g => ⟨⟨g 0,g 1⟩,g 2⟩

end PolylogExtractors.ChangeCurve.Hybrid

end

/-! ## The finite hypotheses for the first-answer and color comparisons -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}

/-- Log rank budget for slot occupancy, equality markers and collisions across two candidates. -/
@[expose] def crossRank (t : ℕ) :=
  both 7 (both (price t 7) (both (price t 7) (price t 7)))

/-- Log rank budget for comparing a name with up to `2*t+1` other sites. -/
@[expose] def firstFee (t : ℕ) :=
  Chart.charge (2*t+1) (crossRank t) (2*t+1)

/-- Log rank budget for retaining colors alongside tests on the first seed. -/
@[expose] def secondFee (t v : ℕ) :=
  Chart.rankPrice (2*t+1) (crossRank t) v

/-- Log rank cost of testing slot activity, including observations, markers and first-seed
conditions. -/
@[expose] def maskFee (t u v h : ℕ) :=
  join (32*8*(h+6)) (join (join (32*(u+1)*(h+10))
    (join ((price t 7+1)*(32*(h+12))) ((v+1)*t+1))) v)

/-- Source, observation and seed conditions for groups of width `w`, at most `2^h` slots and
first-seed log rank ≤ `v`. -/
structure Valid (q : Trial) (w h v : ℕ) : Prop where
  left : Function.Injective q.l
  right : Function.Injective q.r
  observation : Observed q.obs q.ρ
  positive : 1 ≤ q.t
  scaleR : 2 ≤ q.R
  cells : q.m+1 ≤ q.k
  width : Chart.space (2*q.t+1) q.S q.T ≤ q.m
  first : 2*q.t+1 ≤ q.S.R
  second : 2*q.t+1 ≤ q.T.R
  more : q.S.a ≤ q.T.a
  so : q.ρ ≤ q.S.ρ
  tobs : q.ρ ≤ q.T.ρ
  bits : q.u ≤ q.S.a
  low : ∀ P : Word q.d → Prop, Low (fun x y => sign (P (q.S.G (x+y)))) v
  fine : ∀ P : Word q.d → Prop, Hybrid.Fine q.n (fun x y => P (q.S.G (x+y))) (q.S.a+2) v
  paid : 32*(firstFee q.t+1) ≤ q.S.ρ+1
  colors : 32*(secondFee q.t v+1) ≤ q.T.ρ+1
  group : 1 ≤ w
  logR : q.R ≤ 2^h
  margin : q.t+h+12 ≤ q.S.a
  short : q.u ≤ h
  count : w + w*q.t ≤ q.T.R
  tests : 32*(128*h*(h+maskFee q.t q.ρ v h+1)+1) ≤ q.T.ρ+1

theorem sites (q : Trial) (j : q.Label) : Fintype.card (q.Sites j) ≤ q.t :=
  (Fintype.card_le_of_injective (fun i : q.Sites j => i.val)
    Subtype.val_injective).trans_eq (Fintype.card_fin _)

theorem Valid.packed (e : q.Valid w h v) (j : q.Label) (s : q.Name) :
    Nonempty (q.Slots j s) := by
  refine packing ?_ e.scaleR _ _
  simp only [Word,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide) e.cells

theorem Valid.enough (e : q.Valid w h v) (j : q.Label) (s : q.Name) :
    2^(Chart.space (2*q.t+1) q.S q.T) ≤ Fintype.card (q.Bucket j s) := by
  apply le_trans _ (card_bounds _ _ _).1
  simp only [Word,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  exact Nat.pow_le_pow_right (by decide) e.width

end PolylogExtractors.ChangeCurve.Trial

end

/-! ## Numerical checks on the two seeds and the first hash -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve

/-- Parameters for splitting an output into a name, a hash and a color. -/
structure Ticket where
  /-- Input, observation, change and output parameters of the extraction problem. -/
  p : Case
  /-- Whether the evaluator receives the pair or only its sum. -/
  mode : Mode
  /-- Common constant for seed entropy requirements and the first seed’s log rank. -/
  J : ℕ
  /-- Constant controlling the seed length of the strong hash family. -/
  C : ℕ
  /-- Number of output bits reserved for the final color. -/
  e : ℕ

namespace Ticket
variable (b : Ticket)
/-- Ambient dimension encoding a pair or a sum according to the mode. -/
@[expose] def n := Disclosure.ambient b.mode b.p.n
/-- Number of separately changed evaluations in the case. -/
@[expose] def t := b.p.t
/-- Cardinality of the alphabet of final colors. -/
@[expose] def E := 2^b.e
/-- Group width for sampling candidate addresses in the color comparison. -/
@[expose] def w := b.E^(4*(b.t+1))
/-- Bits reserved for the name, allowing for the hash seed length. -/
@[expose] def d := 100*(b.C+1)*b.p.P*(1+Nat.clog 2 b.p.k)
/-- Bit budget for indexing slots and testing their activity. -/
@[expose] def h := (2*b.t+6)*b.d
/-- Hash output length after reserving the name and color bits. -/
@[expose] def m := b.p.l-b.d-b.e
/-- Min-entropy threshold of the strong seeded hash. -/
@[expose] def rk := b.m+b.d-b.e-b.p.P
/-- Ceiling binary logarithm of twice the group width. -/
@[expose] def g := Nat.clog 2 (2*b.w)
/-- First seed parameters for producing a double-width word to parse into a name. -/
@[expose] def main : Seed :=
  ⟨b.n,b.w^2*b.d*b.p.Q^2,b.w*b.d,b.d+b.d,2*b.t+1,b.p.Q*b.g⟩
/-- Second seed parameters for coloring groups together with their changed evaluations. -/
@[expose] def color : Seed :=
  ⟨b.n,b.w^16*b.d^5*b.p.Q^4,b.w^2*b.d,b.e,(b.w+2)*(b.t+1),b.w^2*b.d^2*b.p.Q^2*b.g⟩
/-- Log rank allowance `b.J * b.main.k` for predicates on the first seed. -/
@[expose] def v := b.J*b.main.k

/-- The group width fits the precision scale and the source covers the entropy cost. -/
@[expose] def fits : Prop :=
  b.w ≤ b.p.P ∧ b.w^17*b.d^5*b.p.Q^4 ≤ b.p.k

/-- Numerical hypotheses for both seeds, the hash and all comparison tests. -/
structure Ready : Prop where
  valid : b.p.Valid
  fits : b.fits
  exponent : 1 ≤ b.e
  narrow : b.e+b.p.P ≤ b.d
  long : b.d+b.e ≤ b.p.l
  deep : 2*b.e ≤ b.p.P
  slack : b.t ≤ b.d
  width : b.m+1 ≤ b.p.k
  law : b.main.k + (2*b.t+1)*(b.color.k+b.main.a) + b.main.a ≤ b.m
  first : b.main.k ≤ b.n
  second : b.color.k ≤ b.n
  seed : b.J*b.main.price*(b.main.ρ+scale b.n^2)^2 ≤ b.main.k
  dye : b.J*b.color.price*(b.color.ρ+scale b.n^2)^2 ≤ b.color.k
  hash : b.rk ≤ b.n
  scale : scale b.n ≤ b.p.P
  length : b.m+8*b.p.P ≤ b.rk
  pay : b.C*b.p.P*readRatio b.p.P b.rk ≤ b.d
  ranks : b.p.ρ ≤ b.main.ρ ∧ b.p.ρ ≤ b.color.ρ
  paid : 32*(Trial.firstFee b.t+1) ≤ b.main.ρ+1
  colors : 32*(Trial.secondFee b.t b.v+1) ≤ b.color.ρ+1
  tests : 32*(128*b.h*(b.h+Trial.maskFee b.t b.p.ρ b.v b.h+1)+1) ≤ b.color.ρ+1
  margin : b.t+b.h+12 ≤ b.main.a
  rent : 4+2*b.h+(2*b.t+1)*(2*b.t+5) ≤ b.main.a
  rate : (b.h+1)*(b.w+1)+1+b.w+b.e ≤ b.color.a

end Ticket

end PolylogExtractors.ChangeCurve

end

/-! ## An exponential reserve when the entropy exceeds a fixed power of the precision -/

section

namespace PolylogExtractors.ChangeCurve

theorem growth_far {P k U : ℕ}
    (h : 32*(Nat.clog 2 U + 20 + Nat.clog 2 P) < Nat.clog 2 k) :
    U*P^13*(1+Nat.clog 2 k)^5 ≤ k := by
  let r := Nat.clog 2 k
  let d := r/16
  have hr : 1+r ≤ 2^(4+d) := by
    rw [Nat.pow_add]
    have hd := Nat.lt_two_pow_self (n:=d)
    have he : 1+r ≤ 16*(1+d) := by unfold d;omega
    exact he.trans (Nat.mul_le_mul_left 16 (by omega))
  have a := Nat.le_pow_clog (by decide : 1 < 2) U
  have b := Nat.le_pow_clog (by decide : 1 < 2) P
  refine (Nat.mul_le_mul (Nat.mul_le_mul a (Nat.pow_le_pow_left b 13))
    (Nat.pow_le_pow_left hr 5)).trans ?_
  rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add]
  apply Nat.le_of_not_lt
  intro e
  have ht := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr e.le
  unfold d r at ht
  omega

end PolylogExtractors.ChangeCurve

end

/-! ## Converting the cell density to two integer bounds -/

section

open Classical Finset

namespace PolylogExtractors.ChangeCurve.Ticket
open Hybrid
variable {b : Ticket}

theorem case_window {p : Case} {e : ℕ} (l : 1/(2:ℝ)^e ≤ p.ratio)
    (u : p.ratio ≤ (2:ℝ)^e) :
    p.obs+p.l*(p.t+1) ≤ p.k+e ∧ p.k ≤ p.obs+p.l*(p.t+1)+e := by
  unfold Case.ratio at l u
  rw [← pow_mul,← pow_add] at l u
  constructor
  · apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    rw [pow_add (2:ℝ) p.k]
    have hh := (div_le_div_iff₀ (by positivity) (by positivity)).mp l
    rwa [one_mul] at hh
  · apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    rw [pow_add (2:ℝ) _ e,mul_comm]
    exact (div_le_iff₀ (by positivity)).mp u

theorem window {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ L : ℕ, ∀ e : ℕ, L ≤ e → 1/(2:ℝ)^e ≤ Λ ∧ Λ ≤ (2:ℝ)^e := by
  obtain ⟨L,hL⟩ := pow_unbounded_of_one_lt (max Λ (1/Λ)) (by norm_num : (1:ℝ) < 2)
  refine ⟨L,fun e he => ?_⟩
  have h := hL.le.trans (pow_le_pow_right₀ (by norm_num) he)
  exact ⟨(div_le_iff₀ (by positivity)).mpr (by
    rw [mul_comm]
    exact (div_le_iff₀ hΛ).mp ((le_max_right _ _).trans h)),(le_max_left _ _).trans h⟩

theorem logarithmic (A : ℕ) :
    ∃ U : ℕ, ∀ b : Ticket, U ≤ b.e → A ≤ b.g ∧ A*b.g^3 ≤ b.w := by
  refine ⟨A+1+32*(Nat.clog 2 A+20+Nat.clog 2 1),?_⟩
  intro b he
  have hew : b.e ≤ Nat.clog 2 b.w := by
    have hi : 2^b.e ≤ b.w := Nat.le_self_pow (by omega : 4*(b.t+1) ≠ 0) b.E
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (hi.trans (Nat.le_pow_clog (by decide : 1 < 2) b.w))
  have hg : b.g ≤ 1+Nat.clog 2 b.w := by
    refine (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ?_
    rw [pow_add,pow_one]
    exact Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by decide : 1 < 2) b.w)
  have h := growth_far (U:=A) (P:=1) (k:=b.w) (by omega)
  rw [one_pow,mul_one] at h
  have hp := Nat.clog_mono_right 2 (show b.w ≤ 2*b.w by omega)
  refine ⟨by unfold g;omega,?_⟩
  exact le_trans (Nat.mul_le_mul_left A ((Nat.pow_le_pow_left hg 3).trans
    (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 5)))) h

end PolylogExtractors.ChangeCurve.Ticket

end

/-! ## Dilation inequalities for the elementary sign tests -/

section

open Classical Finset

namespace PolylogExtractors.ChangeCurve.Ticket
open Hybrid
variable {b : Ticket}

variable {x y X Y L t : ℕ}

theorem join_scale (h : 1 ≤ L) (a : x ≤ X*L) (b : y ≤ Y*L) :
    join x y ≤ join X Y * L := by
  unfold join
  linarith

theorem price_scale (h : 1 ≤ L) (a : x ≤ X*L) : price t x ≤ price t X * L := by
  unfold price
  rw [mul_assoc _ (X+1)]
  exact Nat.mul_le_mul_left _ (by linarith)

theorem both_scale (h : 1 ≤ L) (a : x ≤ X*L) (b : y ≤ Y*L) :
    both x y ≤ both X Y * L := by
  apply price_scale h
  rw [add_mul]
  exact Nat.add_le_add a b

theorem second_scale (t J : ℕ) (h : 1 ≤ L) :
    Trial.secondFee t (J*L) ≤ Trial.secondFee t J * L :=
  both_scale h (Nat.le_mul_of_pos_right _ h) (both_scale h (price_scale h le_rfl) le_rfl)

theorem mask_scale {d u v : ℕ} (t J T : ℕ)
    (h : 1 ≤ L) (hd : 1 ≤ d) (hu : (u+1)*d ≤ L) (hv : v = J*L) :
    Trial.maskFee t u v (T*d) ≤ Trial.maskFee t 0 J T * L := by
  have hl := (Nat.le_mul_of_pos_left d (Nat.succ_pos u)).trans hu
  refine join_scale h ?_ (join_scale h (join_scale h ?_ (join_scale h ?_ ?_)) hv.le)
  · rw [mul_assoc (32*8) (T+6)]
    exact Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_left T hl])
  · calc
      _ ≤ 32*(u+1)*((T+10)*d) := Nat.mul_le_mul_left _ (by linarith)
      _ = 32*(0+1)*(T+10)*((u+1)*d) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hu
  · rw [mul_assoc _ (32*(T+12)),mul_assoc 32 (T+12)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by
      nlinarith [Nat.mul_le_mul_left T hl]))
  · rw [add_mul _ 1 L,one_mul,mul_right_comm]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by linarith)) h

end PolylogExtractors.ChangeCurve.Ticket

end

/-! # Relating the ambient, seed and cell lengths -/

section

open Classical Finset

namespace PolylogExtractors.ChangeCurve.Ticket
open Hybrid
variable {b : Ticket}

/-- Preliminary size and density bounds used to verify the two seed budgets. -/
structure Room (b : Ticket) : Prop where
  valid : b.p.Valid
  fits : b.fits
  exponent : 1 ≤ b.e
  lower : b.p.obs+b.p.l*(b.t+1) ≤ b.p.k+b.e
  upper : b.p.k ≤ b.p.obs+b.p.l*(b.t+1)+b.e
  space : (4*b.t+8)*(b.t+1)+2 ≤ b.w
  slots : 32*(b.t+1)^2 ≤ b.w
  read : 32*(Trial.firstFee b.t+1) ≤ b.g
  price : 200*b.J*b.g^3 ≤ b.w

namespace Room
theorem W (b : Ticket) : 2*b.e ≤ b.w := by
  have hi : 2^b.e ≤ b.w := Nat.le_self_pow (by omega : 4*(b.t+1) ≠ 0) b.E
  have h (e : ℕ) : 2*e ≤ 2^e := by
    induction e with
    | zero => decide
    | succ j ih =>
      have hs := Nat.lt_two_pow_self (n:=j)
      rw [pow_succ]
      omega
  exact (h b.e).trans hi

theorem wide (x : Room b) : 2*b.e ≤ b.p.P := (W b).trans x.fits.1

theorem big (b : Ticket) : 100*b.p.P ≤ b.d :=
  (Nat.mul_le_mul_right b.p.P (Nat.le_mul_of_pos_right 100 (Nat.succ_pos b.C))).trans
    (Nat.le_mul_of_pos_right _ (by omega : 0 < 1+Nat.clog 2 b.p.k))

theorem data (x : Room b) : 0 < b.d ∧ b.e ≤ b.d ∧ b.p.obs+b.e ≤ b.d ∧ b.e+b.p.P ≤ b.d := by
  have h := big b
  have r := x.wide
  unfold Case.P at *
  omega

theorem gpos (x : Room b) : 1 ≤ b.g := by have := x.read; omega

theorem wpos (x : Room b) : 1 ≤ b.w := by
  have := W b
  have := x.exponent
  omega

theorem qpos (b : Ticket) : 1 ≤ b.p.Q := by
  have h : 1 ≤ scale b.p.n := by unfold scale;omega
  unfold Case.Q
  exact le_trans (Nat.one_le_pow _ _ h) (Nat.le_add_left _ _)

theorem ns (x : Room b) : b.p.k ≤ b.n ∧ b.n ≤ 2*b.p.n := by
  obtain ⟨lo,hi⟩ := Disclosure.ambient_bounds b.mode b.p.n
  exact ⟨x.valid.2.1.trans lo, by rw [two_mul]; exact hi⟩

theorem small (x : Room b) : scale b.n ≤ b.p.P ∧ scale b.n ^ 2 ≤ 4*b.p.Q := by
  have hn := x.ns.2
  have h : Nat.clog 2 (2*b.n) ≤ 1 + Nat.clog 2 (2*b.p.n) := by
    refine (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ?_
    rw [pow_add,pow_one]
    exact Nat.mul_le_mul_left 2 (hn.trans (Nat.le_pow_clog (by decide : 1 < 2) _))
  constructor
  · have h' := Nat.clog_mono_right 2 (show 2*b.n ≤ 4*b.p.n by omega)
    unfold scale Case.P
    omega
  calc
    _ ≤ (2*scale b.p.n)^2 := Nat.pow_le_pow_left (by unfold scale;omega) _
    _ = 4*scale b.p.n^2 := by rw [mul_pow];rfl
    _ ≤ 4*b.p.Q := Nat.mul_le_mul_left 4 (Nat.le_add_left _ _)
end Room

end PolylogExtractors.ChangeCurve.Ticket

end

/-! ## Covering the full family of masks at the color comparison -/

section

open Classical Finset

namespace PolylogExtractors.ChangeCurve.Ticket
open Hybrid
variable {b : Ticket}

/-- Coefficient in the rank estimate for all masks used in the color comparison. -/
@[expose] def bill (t J : ℕ) :=
  let T := 2*t+6
  32*(128*T*(T+Trial.maskFee t 0 J T+1)+1)

theorem bill_scale {t J T L d u : ℕ} (hd : 1 ≤ d) (hl : (u+1)*d ≤ L) :
    32*(128*(T*d)*(T*d+Trial.maskFee t u (J*L) (T*d)+1)+1) ≤
      (32*(128*T*(T+Trial.maskFee t 0 J T+1)+1))*(d*L) := by
  have hx := (Nat.le_mul_of_pos_left d (Nat.succ_pos u)).trans hl
  have ho := hd.trans hx
  have hm := mask_scale t J T ho hd hl rfl
  have h : T*d+Trial.maskFee t u (J*L) (T*d)+1 ≤ (T+Trial.maskFee t 0 J T+1)*L := by
    linarith [Nat.mul_le_mul_left T hx]
  rw [mul_assoc 32 _ (d*L),add_mul _ 1 (d*L),one_mul]
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add _ (Nat.mul_pos hd ho)
  exact (Nat.mul_le_mul_left _ h).trans (le_of_eq (by ring))

namespace Room

theorem size_rank (x : Room b) : (b.p.ρ+1)*b.d ≤ b.w^2*b.d*b.p.Q^2 := by
  have h0 : 1 ≤ scale b.p.n := by unfold scale;omega
  have h : b.p.ρ+1 ≤ b.p.Q := Nat.add_le_add_left (Nat.one_le_pow _ _ h0) _
  rw [mul_comm _ b.d]
  exact Nat.mul_le_mul (Nat.le_mul_of_pos_left b.d (Nat.pow_pos x.wpos))
    (h.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))

theorem masks (x : Room b) (hg : bill b.t b.J ≤ b.g) :
    32*(128*b.h*(b.h+Trial.maskFee b.t b.p.ρ b.v b.h+1)+1) ≤ b.color.ρ+1 := by
  have h := bill_scale (T:=2*b.t+6) (t:=b.t) (J:=b.J) x.data.1 x.size_rank
  refine le_trans h (le_trans (Nat.mul_le_mul_right _ hg) ?_)
  change _ ≤ b.w^2*b.d^2*b.p.Q^2*b.g+1
  exact le_trans (le_of_eq (by ring)) (Nat.le_succ _)

theorem colors (x : Room b) (hg : 32*(Trial.secondFee b.t b.J+1) ≤ b.g) :
    32*(Trial.secondFee b.t b.v+1) ≤ b.color.ρ+1 := by
  let R := b.w^2*b.d*b.p.Q^2
  have hp : 1 ≤ R := (Nat.mul_pos (Nat.succ_pos b.p.ρ) x.data.1).trans_le x.size_rank
  have hh := second_scale b.t b.J hp
  refine le_trans (Nat.mul_le_mul_left 32 (Nat.add_le_add hh hp)) ?_
  rw [← add_one_mul,← mul_assoc]
  refine (Nat.mul_le_mul_right R hg).trans ?_
  refine (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left R x.data.1)).trans ?_
  change _ ≤ b.w^2*b.d^2*b.p.Q^2*b.g+1
  unfold R
  exact le_trans (le_of_eq (by ring)) (Nat.le_succ _)

end Room

end PolylogExtractors.ChangeCurve.Ticket

end

/-! ## Enough free bits for the two retained comparisons -/

section

open Classical Finset

namespace PolylogExtractors.ChangeCurve.Ticket
open Hybrid
variable {b : Ticket}

namespace Room

theorem room_k (x : Room b) : b.w*b.color.k ≤ b.p.k := by
  refine le_trans (le_of_eq ?_) x.fits.2
  change b.w*(b.w^16*b.d^5*b.p.Q^4) = _
  ring

theorem sizes (x : Room b) : b.d ≤ b.main.a ∧ b.main.a ≤ b.main.k ∧ b.main.k ≤ b.color.k := by
  have hw := x.wpos
  have hd := x.data.1
  have hq := qpos b
  refine ⟨Nat.le_mul_of_pos_left _ hw,?_,?_⟩
  · exact (Nat.mul_le_mul_right b.d (Nat.le_self_pow (by decide : 2 ≠ 0) b.w)).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq))
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right hw (by decide : 2 ≤ 16))
    (Nat.le_self_pow (by decide : 5 ≠ 0) _)) (Nat.pow_le_pow_right hq (by decide : 2 ≤ 4))

theorem affordable (x : Room b) : (4*b.t+8)*b.color.k ≤ b.p.l := by
  obtain ⟨hd,ha,hk⟩ := x.sizes
  have hdl := hd.trans (ha.trans hk)
  have hs := (Nat.mul_le_mul_right b.color.k x.space).trans x.room_k
  have ht := hs.trans x.upper
  have hb := x.data.2.2.1.trans hdl
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos b.t)
  nlinarith only [ht,hb,Nat.zero_le b.color.k]

theorem left (x : Room b) : b.d+b.e ≤ b.p.l ∧
    b.main.k + (2*b.t+1)*(b.color.k+b.main.a) + b.main.a ≤ b.m := by
  have h := x.affordable
  have ha := x.sizes.2.1
  have hk := x.sizes.2.2
  have hc := x.data.2.1
  have hd := x.sizes.1
  have h' := Nat.mul_le_mul_left (2*b.t+1) (Nat.add_le_add (le_refl b.color.k) (ha.trans hk))
  have ht : b.main.k + (2*b.t+1)*(b.color.k+b.main.a) + b.main.a + b.d+b.e ≤ b.p.l := by
    nlinarith only [h,ha,hk,hc,hd,h',Nat.zero_le b.color.k]
  unfold m
  omega

theorem head (x : Room b) : b.p.l ≤ b.p.k := by
  have hi := x.left.1
  have hp : 1 ≤ b.t := x.valid.2.2
  have hl := x.lower
  have ht := Nat.mul_le_mul_left b.p.l (show 2 ≤ b.t+1 by omega)
  omega

theorem seed_bound (x : Room b) : b.main.k ≤ b.n ∧ b.color.k ≤ b.n := by
  have hc := (Nat.le_mul_of_pos_left b.color.k x.wpos).trans (x.room_k.trans x.ns.1)
  exact ⟨x.sizes.2.2.trans hc,hc⟩
end Room

end PolylogExtractors.ChangeCurve.Ticket

end

/-! ## Integer prices of the long read and the retained labels -/

section

open Classical Finset

namespace PolylogExtractors.ChangeCurve.Ticket
open Hybrid
variable {b : Ticket}

namespace Room
theorem hash (x : Room b) : b.m+1 ≤ b.p.k ∧ b.rk ≤ b.p.k ∧ b.m+8*b.p.P ≤ b.rk := by
  have ha := x.head
  have := x.left.1
  have hd := big b
  have hh := x.wide
  have he := x.data.1
  unfold rk m
  omega

theorem charge (x : Room b) : b.C*b.p.P*readRatio b.p.P b.rk ≤ b.d := by
  have h : 1 ≤ b.p.P := by unfold Case.P;omega
  have hp : 1 ≤ b.p.k := by have := x.hash.1;omega
  have hi : max 1 ((b.rk+b.p.P-1)/b.p.P) ≤ b.p.k := by
    refine max_le hp ?_
    rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul h,Nat.succ_mul]
    have h' := Nat.le_mul_of_pos_right b.p.k h
    have := x.hash.2.1
    omega
  exact Nat.mul_le_mul (Nat.mul_le_mul_right b.p.P (by omega : b.C ≤ 100*(b.C+1)))
    (Nat.add_le_add_left (Nat.clog_mono_right 2 hi) 1)

theorem slack (x : Room b) : b.t ≤ b.d ∧ 2*b.t+2 ≤ b.w ∧ 3*(b.t+1) ≤ b.w := by
  have h := x.space
  have ht := Nat.le_mul_of_pos_right (4*b.t+8) (show 0 < b.t+1 by omega)
  have hp := x.fits.1
  have hd := big b
  omega

theorem rents (x : Room b) : b.t+b.h+12 ≤ b.main.a ∧
    4+2*b.h+(2*b.t+1)*(2*b.t+5) ≤ b.main.a := by
  have hd := x.data.1
  have hs := Nat.mul_le_mul_right b.d x.slots
  have hl := Nat.le_mul_of_pos_right (b.t+12) hd
  have hi := Nat.le_mul_of_pos_right ((2*b.t+1)*(2*b.t+5)+4) hd
  have hh := Nat.zero_le (b.t^2*b.d)
  change b.t+((2*b.t+6)*b.d)+12 ≤ b.w*b.d ∧ 4+2*((2*b.t+6)*b.d)+(2*b.t+1)*(2*b.t+5) ≤ b.w*b.d
  constructor <;> nlinarith [Nat.zero_le (b.t*b.d)]

theorem rate (x : Room b) : (b.h+1)*(b.w+1)+1+b.w+b.e ≤ b.color.a := by
  have hd := x.data.1
  have hw := x.wpos
  have he := x.data.2.1
  have hs : 2*(2*b.t+7)+3 ≤ b.w := by nlinarith [x.slots]
  have hu := Nat.mul_le_mul (Nat.add_le_add (le_refl b.h) hd) (show b.w+1 ≤ 2*b.w by omega)
  have hr := Nat.mul_le_mul_right (b.w*b.d) hs
  have hwd := Nat.le_mul_of_pos_right b.w hd
  have hdw := Nat.le_mul_of_pos_left b.d hw
  change _ ≤ b.w^2*b.d
  unfold h at hu ⊢
  nlinarith only [hu,hr,hwd,hdw,he,hw]
end Room

end PolylogExtractors.ChangeCurve.Ticket

end

/-! ## Rank costs before the logarithmic reserve -/

section

open Classical Finset

namespace PolylogExtractors.ChangeCurve.Ticket
open Hybrid
variable {b : Ticket}

namespace Room
theorem rank (x : Room b) : b.p.ρ ≤ b.main.ρ ∧ b.p.ρ ≤ b.color.ρ ∧
    32*(Trial.firstFee b.t+1) ≤ b.main.ρ+1 ∧
    b.main.ρ + scale b.n^2 ≤ 5*b.p.Q*b.g ∧
    b.color.ρ + scale b.n^2 ≤ 5*(b.w^2*b.d^2*b.p.Q^2*b.g) := by
  have hq := qpos b
  have hq' : b.p.ρ ≤ b.p.Q := Nat.le_add_right _ _
  have h := Nat.le_mul_of_pos_right b.p.Q x.gpos
  have i := Nat.le_mul_of_pos_left b.g hq
  have j : b.p.Q*b.g ≤ b.w^2*b.d^2*b.p.Q^2*b.g :=
    Nat.mul_le_mul_right b.g ((Nat.le_self_pow (by decide : 2 ≠ 0) b.p.Q).trans
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos x.wpos) (Nat.pow_pos x.data.1))))
  have s := x.small.2
  refine ⟨hq'.trans h,hq'.trans (h.trans j),x.read.trans (i.trans (Nat.le_succ _)),?_,?_⟩
  · change b.p.Q*b.g+_ ≤ _
    rw [mul_assoc 5]
    omega
  · change b.w^2*b.d^2*b.p.Q^2*b.g+_ ≤ _
    omega

theorem first_price (x : Room b) :
    b.main.price ≤ 4*(b.w*b.d)*(2*b.t+2)^4*b.g := by
  have hs := x.small.1
  have hd := big b
  have hi := x.sizes.1
  have hp : scale b.n+b.w*b.d+(b.d+b.d) ≤ 4*(b.w*b.d) := by
    change b.d ≤ b.w*b.d at hi
    omega
  exact Nat.mul_le_mul (Nat.mul_le_mul_right ((2*b.t+2)^4) hp)
    (Nat.clog_mono_right 2 (Nat.mul_le_mul_left 2 x.slack.2.1))

theorem seed (x : Room b) (grow : 100*b.J*(2*b.t+2)^4*b.g^3 ≤ b.w) :
    b.J*b.main.price*(b.main.ρ+scale b.n^2)^2 ≤ b.main.k := by
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left b.J x.first_price)
    (Nat.pow_le_pow_left x.rank.2.2.2.1 2)).trans ?_
  exact le_trans (le_of_eq (by ring :
    b.J*(4*(b.w*b.d)*(2*b.t+2)^4*b.g)*(5*b.p.Q*b.g)^2 =
    100*b.J*(2*b.t+2)^4*b.g^3*(b.w*b.d*b.p.Q^2)))
    ((Nat.mul_le_mul_right _ grow).trans (le_of_eq (by
      change b.w*_ = b.w^2*b.d*b.p.Q^2
      ring)))
end Room

end PolylogExtractors.ChangeCurve.Ticket

end

/-! ## The cost of the color seed -/

section

open Classical Finset

namespace PolylogExtractors.ChangeCurve.Ticket
open Hybrid
variable {b : Ticket}

namespace Room

theorem seed_width (x : Room b) : (b.w+2)*(b.t+1)+1 ≤ b.w^2 := by
  have hw := x.wpos
  have h : b.w+2 ≤ 3*b.w := by omega
  have he := Nat.mul_le_mul_right (b.t+1) h
  have hn : 4*(b.t+1) ≤ b.w := by nlinarith [x.slots]
  nlinarith [Nat.mul_le_mul_left b.w hn]

theorem second_price (x : Room b) :
    b.color.price ≤ 3*(b.w^2*b.d)*(b.w^2)^4*(2*b.g) := by
  have hs := x.small.1
  have hd := big b
  have he := x.data.2.1
  have hi := Nat.le_mul_of_pos_left b.d (show 0 < b.w^2 from Nat.pow_pos x.wpos)
  have hp : scale b.n+b.w^2*b.d+b.e ≤ 3*(b.w^2*b.d) := by omega
  have hl : Nat.clog 2 (2*((b.w+2)*(b.t+1)+1)) ≤ 2*b.g := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [mul_comm 2 b.g,pow_mul]
    have h : 2*b.w^2 ≤ (2*b.w)^2 := by rw [mul_pow];exact Nat.mul_le_mul_right _ (by decide)
    exact (Nat.mul_le_mul_left 2 x.seed_width).trans
      (h.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) _))
  exact Nat.mul_le_mul (Nat.mul_le_mul hp (Nat.pow_le_pow_left x.seed_width 4)) hl

theorem dye (x : Room b) :
    b.J*b.color.price*(b.color.ρ+scale b.n^2)^2 ≤ b.color.k := by
  have h : 150*b.J*b.g^3 ≤ b.w^2 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 150 ≤ 200))).trans
      (x.price.trans (Nat.le_self_pow (by decide : 2 ≠ 0) b.w))
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left b.J x.second_price)
    (Nat.pow_le_pow_left x.rank.2.2.2.2 2)).trans ?_
  exact le_trans (le_of_eq (by ring :
    b.J*(3*(b.w^2*b.d)*(b.w^2)^4*(2*b.g))*(5*(b.w^2*b.d^2*b.p.Q^2*b.g))^2 =
    150*b.J*b.g^3*(b.w^14*b.d^5*b.p.Q^4)))
    ((Nat.mul_le_mul_right _ h).trans (le_of_eq (by
      change b.w^2*_ = b.w^16*b.d^5*b.p.Q^4
      ring)))
end Room

end PolylogExtractors.ChangeCurve.Ticket

end
