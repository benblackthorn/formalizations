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

@[expose] def crossRank (t : ℕ) :=
  both 7 (both (price t 7) (both (price t 7) (price t 7)))

@[expose] def firstFee (t : ℕ) :=
  Chart.charge (2*t+1) (crossRank t) (2*t+1)

@[expose] def secondFee (t v : ℕ) :=
  Chart.rankPrice (2*t+1) (crossRank t) v

@[expose] def maskFee (t u v h : ℕ) :=
  join (32*8*(h+6)) (join (join (32*(u+1)*(h+10))
    (join ((price t 7+1)*(32*(h+12))) ((v+1)*t+1))) v)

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

structure Ticket where
  p : Case
  mode : Mode
  J : ℕ
  C : ℕ
  e : ℕ

namespace Ticket
variable (b : Ticket)
@[expose] def n := Disclosure.ambient b.mode b.p.n
@[expose] def t := b.p.t
@[expose] def E := 2^b.e
@[expose] def w := b.E^(4*(b.t+1))
@[expose] def d := 100*(b.C+1)*b.p.P*(1+Nat.clog 2 b.p.k)
@[expose] def h := (2*b.t+6)*b.d
@[expose] def m := b.p.l-b.d-b.e
@[expose] def rk := b.m+b.d-b.e-b.p.P
@[expose] def g := Nat.clog 2 (2*b.w)
@[expose] def main : Seed :=
  ⟨b.n,b.w^2*b.d*b.p.Q^2,b.w*b.d,b.d+b.d,2*b.t+1,b.p.Q*b.g⟩
@[expose] def color : Seed :=
  ⟨b.n,b.w^16*b.d^5*b.p.Q^4,b.w^2*b.d,b.e,(b.w+2)*(b.t+1),b.w^2*b.d^2*b.p.Q^2*b.g⟩
@[expose] def v := b.J*b.main.k

@[expose] def fits : Prop :=
  b.w ≤ b.p.P ∧ b.w^17*b.d^5*b.p.Q^4 ≤ b.p.k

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
