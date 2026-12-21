module

public import PEChangeCurveSize

public section
noncomputable section

/-! # The slots arising from the incomplete final blocks -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Ticket

open Hybrid JointCells
variable {b : Ticket}

theorem Ready.spare (a : b.Ready) :
    ((2:ℝ)^b.e)^(b.t+5)*(2^b.p.obs*((b.D:ℝ)+1)^b.t)*b.D ≤ 2^b.h := by
  have q : (b.D:ℝ) ≤ 2^b.d := by exact_mod_cast a.D_hi
  have u : (b.D:ℝ)+1 ≤ 2^(b.d+1) := by
    rw [pow_succ]
    linarith only [q,one_le_pow₀ (n:=b.d) (by norm_num : (1:ℝ)≤2)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) u b.t) (by positivity))
    (by positivity)) q (by positivity) (by positivity)).trans ?_
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have r := a.narrow
  have x := b.P_low
  have y : b.p.obs ≤ b.p.P := by unfold Case.P; omega
  have k := Nat.mul_le_mul_left b.t (show b.e+1 ≤ b.d by omega)
  unfold h
  nlinarith only [k,r,y]

theorem Ready.card_identity (a : b.Ready) :
    ((2:ℝ)^b.e)^(b.t+1)*(2^b.p.obs*((b.D:ℝ)*2^b.m)^(b.t+1)) =
      Mesh.theta b.p b.E^(b.t+1)/b.p.ratio * 2^b.p.k := by
  rw [a.theta,Case.ratio,div_pow,mul_pow ((b.D:ℝ)*2^b.m)]
  unfold t
  field_simp

theorem Ready.enough (a : b.Ready) : (2:ℝ)^b.e ≤ b.D*2^b.m := by
  have i : (2:ℝ)^b.e ≤ 2^b.p.P :=
    pow_le_pow_right₀ (by norm_num) (by have := a.deep; omega)
  exact (i.trans a.large).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))

end PolylogExtractors.ChangeCurve.Ticket

end

/-! ## Quantitative precision of the two seed calls -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Ticket

open Hybrid JointCells
variable {b : Ticket}

theorem Ready.color (a : b.Ready) :
    ((2:ℝ)^b.h+1)^(b.w+1) * (b.w * (2*(1/2^b.color.a))) ≤ 1/2^b.e := by
  have w : (b.w:ℝ) ≤ 2^b.w := by exact_mod_cast Nat.lt_two_pow_self.le
  have r : (2:ℝ)^b.h+1 ≤ 2^(b.h+1) := by
    rw [pow_succ]
    linarith only [one_le_pow₀ (n:=b.h) (by norm_num : (1:ℝ) ≤ 2)]
  have h := pow_le_pow_left₀ (by positivity) r (b.w+1)
  refine (mul_le_mul h (mul_le_mul_of_nonneg_right w (by positivity)) (by positivity)
    (by positivity)).trans ?_
  rw [← pow_mul]
  have k : (2:ℝ)^((b.h+1)*(b.w+1)+1+b.w+b.e) ≤ 2^b.color.a :=
    pow_le_pow_right₀ (by norm_num) a.rate
  rw [pow_add,pow_add,pow_succ] at k
  field_simp
  linarith only [k]

theorem Ready.error (a : b.Ready) :
    ((2:ℝ)^b.h)^2*(2*(8*Chart.factor (2*b.t+1)*(1/2^b.main.a))) ≤ 1 := by
  have f : Chart.factor (2*b.t+1) ≤ ((2:ℝ)^(2*b.t+5))^(2*b.t+1) := by
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast (show 2*b.t+1+4 ≤ 2^(2*b.t+5) by
      rw [show 2*b.t+1+4=2*b.t+5 by omega]
      exact Nat.lt_two_pow_self.le)
  have z : (2:ℝ)^(4+2*b.h+(2*b.t+1)*(2*b.t+5)) ≤ 2^b.main.a :=
    pow_le_pow_right₀ (by norm_num) a.rent
  rw [pow_add,pow_add,mul_comm 2 b.h,pow_mul,mul_comm (2*b.t+1),pow_mul] at z
  have l := (mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ (2:ℝ)^4*(2^b.h)^2)).trans z
  field_simp
  linarith only [l]

end PolylogExtractors.ChangeCurve.Ticket

end

/-! ## All observations use the same two seeds and occupancy -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Ticket

open Hybrid JointCells
variable {b : Ticket}
namespace Plan
variable (a : b.Plan)
variable (X Y : Word b.p.k → Word b.n)
variable (f g : Fin b.p.t → Word b.p.k → Word b.n)
variable (A : Word b.p.k → Word b.p.k → Word b.p.obs)

open Mesh

theorem slots :
    let q := a.design.run X Y f g A
    q.E^(q.t+1)*(q.area/q.K) ≤
      (1+2^q.t/q.E)*density b.p b.E + 1/q.E^4 := by
  intro q
  apply Trial.area_price
  · exact one_le_pow₀ (by norm_num)
  · exact a.ok.enough
  · unfold Trial.K Trial.X
    rw [TV.card_real]
    exact a.ok.card_identity
  · rw [show q.R = 2^b.h by rfl,Nat.cast_pow,Nat.cast_ofNat]
    exact a.ok.spare
  · change 0 < (2:ℕ)^b.h
    positivity

theorem estimated {x : ℝ} (lo : 1 ≤ x) (hi : x^2 ≤ 2^b.e) :
    let q := a.design.run X Y f g A
    1-theta b.p b.E + q.estimate b.w b.p.P (fee b.p b.E) (rate b.p b.E)
        (1/x) (1/2^b.p.P) ≤
      answer b.p b.E + Bill.constant b.t (1/b.p.ratio)/x := by
  intro q
  have e : (b.E:ℝ) = q.E := by rw [E,Nat.cast_pow,Nat.cast_ofNat]; rfl
  have feeBound := fee_le b.p b.E_pos
  rw [e] at feeBound
  have r : q.colorFee b.w ≤ 1/q.E := by
    rw [Trial.colorFee,show q.R = 2^b.h by rfl,Nat.cast_pow,Nat.cast_ofNat]
    exact a.ok.color
  have s : (q.R:ℝ)^2*(2*Chart.error (2*q.t+1) q.S) ≤ 1 := by
    rw [show q.R = 2^b.h by rfl,Nat.cast_pow,Nat.cast_ofNat]
    exact a.ok.error
  have k : (b.w:ℝ) = q.E^(4*(q.t+1)) := by rw [w,Nat.cast_pow,e]; rfl
  have c := Bill.total q (b := rate b.p b.E) lo hi a.ok.cash a.ok.large
    (fee_nn b.p b.E) feeBound (density_nn b.p b.E_pos) (density_le b.p b.E_pos)
    (net b.p b.E_pos) (a.slots X Y f g A) r s k
  refine (add_le_add le_rfl c).trans_eq ?_
  rw [answer,value,density,← mul_div_assoc,show q.t = b.t by rfl]
  ring

end Plan

end PolylogExtractors.ChangeCurve.Ticket

end

/-! ## Lifting the test to arbitrary independent input laws -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Design

open Hybrid
variable {p : Case} {n : ℕ} {r : Design p n} {ξ : ℝ}

variable {X Y : Word p.n → Word n} {μ ν : Word p.n → ℝ}
  {R : Word p.n → Word p.n → Fin p.t → Option (Word p.l)}

theorem Sound.right (h : r.Sound ξ) (k : p.k ≤ p.n) (i : Function.Injective X)
    (j : Function.Injective Y) (b : Source μ p.k) (c : Source ν p.k)
    (A : Word p.n → Word p.n → Word p.obs) (hA : Observed A p.ρ) (f g : Changes p.n p.t)
    (w : ∀ x y l, R x y l = if X (f l x)+Y (g l y) = X x+Y y then none
      else some (r.eval (X (f l x)+Y (g l y)))) :
    distance μ ν (fun _ _ => 1) (fun x y => (y,A x y,R x y))
      (fun x y => r.eval (X x+Y y)) ≤ ξ := by
  obtain ⟨T,d,t⟩ := TV.optimal μ ν (fun _ _ => 1) (fun x y => (y,A x y,R x y))
    (fun x y => r.eval (X x+Y y))
  have l : 2^p.k ≤ Fintype.card (Word p.n) := by
    rw [TV.card]
    exact Nat.pow_le_pow_right (by decide) k
  let V := fun x y => T (y,A x y,R x y) (r.eval (X x+Y y)) - avg (T (y,A x y,R x y))
  obtain ⟨P,Q,u,s,e⟩ := Supports.select2 μ ν b c l l V
  rw [← t,TV.score]
  simp only [mul_one]
  apply e.trans
  have fit := h (X ∘ P) (Y ∘ Q) (i.comp u) (j.comp s) (fun x y => A (P x) (Q y))
    (fun z => JointCells.pull_level (hA z) P Q)
      (fun a x => X (f a (P x))) (fun a y => Y (g a (Q y)))
  exact fit.flat (fun x y => R (P x) (Q y)) (fun x y => w (P x) (Q y))
    (fun y z a => T (Q y,z,a)) (fun _ _ _ _ => d _ _)

theorem Sound.both (h : r.Sound ξ) (k : p.k ≤ p.n) (i : Function.Injective X)
    (j : Function.Injective Y) (mode : Mode) (F : p.Map)
    (u : ∀ x y, F (read mode x y) = r.eval (X x+Y y))
    (d : ∀ x y z w, read mode x y = read mode z w ↔ X x+Y y = X z+Y w) :
    p.protects mode F ξ := by
  intro μ ν b c A hA f g
  simp only [changeError,u]
  apply max_le
  · rw [TV.flip]
    have t : (fun y x => r.eval (X x+Y y)) = fun y x => r.eval (Y y+X x) :=
      funext fun _ => funext fun _ => congrArg _ (add_comm _ _)
    rw [t]
    refine h.right k j i c b (fun y x => A x y) (fun z => (hA z).flip) g f ?_
    intro y x l
    simp only [reports,d,u,add_comm (Y _)]
  refine h.right k i j b c A hA f g ?_
  intro x y l
  simp only [reports,d,u]

end PolylogExtractors.ChangeCurve.Design

end

/-! ## The same finite criterion for pairs and sums -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Design

open Hybrid
variable {p : Case} {n : ℕ} {r : Design p n} {ξ : ℝ}

open Disclosure

@[expose] def output (mode : Mode) {p : Case} (r : Design p (ambient mode p.n)) : p.Map :=
  fun z => r.eval (first mode p.n z.1 + last mode p.n z.2)

theorem protects (mode : Mode) {p : Case} (r : Design p (ambient mode p.n))
    (h : r.Sound ξ) (b : p.k ≤ p.n) :
    p.protects mode (output mode r) ξ := by
  apply h.both b (first_inj mode _) (last_inj mode _) mode _ _ (read_eq _)
  intro x y
  apply congrArg r.eval
  cases mode
  · rfl
  exact add_zero (x+y)

end PolylogExtractors.ChangeCurve.Design

end

/-! ## Finite security at the limiting value plus an explicit vanishing error -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Ticket

open Hybrid JointCells
variable {b : Ticket}

namespace Plan
open Mesh
variable (a : b.Plan)

theorem sound {x : ℝ} (lo : 1 ≤ x) (hi : x^2 ≤ 2^b.e) :
    a.design.Sound (answer b.p b.E + Bill.constant b.t (1/b.p.ratio)/x) := by
  intro X Y hx hy A ha f g
  obtain ⟨l,u⟩ := theta_range b.p b.E_pos
  have p : 0 < x := by linarith
  exact ⟨a.ok.write_inj,b.w,b.h,b.v,b.d,b.rk,b.p.P,theta b.p b.E,
    fee b.p b.E,rate b.p b.E,1/x,1/2^b.p.P,
    a.valid X Y f g A hx hy ha,a.reader X Y f g A,a.ok.theta,l.le,u,fee_nn _ _,
    rate_nn _ _,by positivity,line b.p b.E_pos,a.ok.charge,a.estimated X Y f g A lo hi⟩

@[expose] def map : b.p.Map := Design.output b.mode a.design

@[expose] def slack (t : ℕ) (Λ : ℝ) := 3+3/Λ+Bill.constant t (1/Λ)

theorem accurate {x : ℝ} (lo : 1 ≤ x) (hi : x^2 ≤ 2^b.e) :
    b.p.protects b.mode a.map (limitValue b.t b.p.ratio + slack b.t b.p.ratio / x) := by
  have s := Design.protects b.mode a.design (a.sound lo hi) a.ok.valid.2.1
  have l : x ≤ b.E := by
    rw [E,Nat.cast_pow,Nat.cast_ofNat]
    exact Bill.square lo hi
  have d := ratio_pos b.p
  have y := div_le_div_of_nonneg_left (by positivity : 0 ≤ 3+3/b.p.ratio)
    (by linarith : 0 < x) l
  have c := calibrated b.p b.E_pos
  intro μ ν hμ hν A u f g
  refine (s μ ν hμ hν A u f g).trans ?_
  rw [slack,add_div]
  unfold t
  linarith only [y,c]

end Plan

end PolylogExtractors.ChangeCurve.Ticket

end

/-! ## A single algorithm for both binary input models -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve

open JointCells

structure Engine where
  seed : PreciseSeed
  C : ℕ
  pos : 1 ≤ C
  long : LongRead C

namespace Engine

theorem available : Nonempty Engine := by
  obtain ⟨u⟩ := preciseSeed
  obtain ⟨C,hc,_,b,e,r,Q,s,t⟩ := staggered_reads
  exact ⟨⟨u,C,hc,⟨b,e,r,Q,s,t⟩⟩⟩

variable (H : Engine) (m : Mode) (p : Case)

@[expose] def ticket : Ticket := ⟨p,m,H.seed.C,H.C,p.select H.C⟩

@[expose] def admits : Prop := (H.ticket m p).Ready

@[expose] def plan (v : H.admits m p) : (H.ticket m p).Plan := ⟨v,H.seed,rfl,H.long⟩

@[expose] def run : p.Map :=
  if v : H.admits m p then (H.plan m p v).map else fun _ => 0

theorem equation (v : H.admits m p) : H.run m p = (H.plan m p v).map :=
  dite_eq_left v

end Engine

end PolylogExtractors.ChangeCurve

end

/-! ## Pricing the logarithmic cost of a finer approximation -/

section

namespace PolylogExtractors.ChangeCurve

theorem ratio_growth (A C : ℕ) : ∃ B : ℕ, ∀ P Q k : ℕ, 20 ≤ P → 1 ≤ Q → Q ≤ 2*P^2 →
    B*P^5*Q^4*(Nat.clog 2 P)^5 ≤ k → A*(C*P*(1+Nat.clog 2 k))^5*Q^4 ≤ k := by
  let U := 16*A*C^5
  let D := 32*(Nat.clog 2 U+21)+1
  refine ⟨A*C^5*D^5,?_⟩
  intro P Q k hP _ hQ hk
  by_cases h : 32*(Nat.clog 2 U + 20 + Nat.clog 2 P) < Nat.clog 2 k
  · calc
      _ ≤ A*(C*P*(1+Nat.clog 2 k))^5*(2*P^2)^4 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hQ 4)
      _ = U*P^13*(1+Nat.clog 2 k)^5 := by unfold U;ring
      _ ≤ k := growth_far h
  have hp : 1 ≤ Nat.clog 2 P := Nat.clog_pos (by decide) (by omega)
  have hl : 1 + Nat.clog 2 k ≤ D * Nat.clog 2 P := by
    have hh := Nat.le_mul_of_pos_right (Nat.clog 2 U) hp
    unfold D
    nlinarith
  refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left _ hl) 5))) (le_trans (le_of_eq ?_) hk)
  ring

end PolylogExtractors.ChangeCurve

end
