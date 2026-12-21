module

public import PEChangeCurveBudgetScaling

public section
noncomputable section

/-! # Relating the ambient, seed and cell lengths -/

section

open Classical Finset

namespace PolylogExtractors.ChangeCurve.Ticket
open Hybrid
variable {b : Ticket}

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

/-! ## Pricing the independent color -/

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
