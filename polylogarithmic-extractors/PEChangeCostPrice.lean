module

public import PETiltAverageArithmetic

public section
noncomputable section

/-! # A strict finite margin at the integer output length -/

section

open Classical Finset

namespace PolylogExtractors.Tilt
open Real
variable {L v a σ U r τ ξ b : ℝ}

variable {x δ z E : ℝ}

theorem sqrt_margin (hd : 0 ≤ δ) (hd' : δ ≤ 1/2)
    (hz : 1 ≤ z) (hl : (1-δ)*z^2 ≤ L) :
    1/2 ≤ L ∧ 2-2*δ ≤ 2*√L*(2*(1/(2*z))) := by
  have h : 0 ≤ 1-δ := by linarith
  have h₁ : 1/2 ≤ L := by
    have hs := mul_le_mul_of_nonneg_left (one_le_pow₀ hz : 1 ≤ z^2) h
    linarith
  have h₂ : (1-δ)*z ≤ √L := by
    apply le_sqrt_of_sq_le
    rw [mul_pow]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg z)) hl
    nlinarith
  have h₃ : 0 < z := by linarith
  refine ⟨h₁,?_⟩
  field_simp
  linarith

theorem margin (hx : 4096 ≤ x) (hz : 1 ≤ z) (hc : L ≤ x^2)
    (hl : (1-1/x^100)*z^2 ≤ L)
    (he : 2*√L * E ≤ 2-(1/x^3)*(1/x^10)/4 + 2*(1/x^10)^2*L + (400*L+202)*(1/x^100)) :
    E + 200*(1/x^100) ≤ 2*(1/(2*z)) := by
  have hx' : 0 < x := by linarith
  have hd := (magnitude hx hc).2.2.2.2.2
  have h := sqrt_margin (by positivity) hd hz hl
  have hL : 0 < L := by linarith only [h.1]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*√L)
  linarith only [residue hx hc,h.2,he]

end PolylogExtractors.Tilt

end

/-! ## Integer counts force a saving on the last bit -/

section

open Classical Finset

namespace PolylogExtractors.Tilt
open Real
variable {L v a σ U r τ ξ b : ℝ}

theorem lastBit : JointChanges.LastBit := by
  intro Y S C _ _ _ _ _ _ B b hb hB
  dsimp only
  intro L V mark U Z hl hu hv hm hs hz h₁ h₂ hi
  let x : ℝ := 2^B
  let z : ℝ := 2^(b-1)
  have e₁ : (2:ℝ)^(100*B) = x^100 := by rw [Nat.mul_comm,pow_mul]
  have e₂ : (2:ℝ)^(10*B) = x^10 := by rw [Nat.mul_comm,pow_mul]
  have e₃ : (2:ℝ)^(2*b-2) = z^2 := by rw [show 2*b-2=(b-1)*2 by omega,pow_mul]
  have e₄ : (2:ℝ)^b = 2*z := by
    unfold z
    conv_lhs => arg 2; rw [← Nat.sub_add_cancel hb]
    rw [pow_succ']
  rw [e₁,e₃] at hl
  rw [e₃] at hu
  rw [e₁] at h₁
  rw [e₁,e₂] at h₂ hi
  rw [e₁,e₂,e₄]
  have hx : 4096 ≤ x :=
    (by norm_num : (4096:ℝ) ≤ 2^12).trans (pow_le_pow_right₀ one_le_two (by omega))
  have hx' : 0 < x := by unfold x; positivity
  have hz' : 1 ≤ z := one_le_pow₀ one_le_two
  have hc : L ≤ x^2 := hu.trans
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ one_le_two (by omega : b-1 ≤ B)) _)
  obtain ⟨a,c,d,e,f,g⟩ := magnitude hx hc
  apply margin hx hz' hc hl
  exact saving (sqrt_margin (by positivity) g hz' hl).1 a c d e f hv hm hs hz h₁ h₂ hi

end PolylogExtractors.Tilt

end

/-! ## Charging a logarithmic read length at the live output scale -/

section

open Classical Finset

namespace PolylogExtractors.JointChanges
open JointCells
variable {A C W V N L B R J k n m : ℕ}

namespace Account

/-- Logarithmic factor `⌈log₂(2N)⌉` for `N` evaluations including the original, zero at `N = 0`. -/
@[expose] def depth (N : ℕ) := Vary.indexLog N
/-- Logarithmic allowance for the product of evaluation count N and rate penalty R. -/
@[expose] def span (N R : ℕ) := 1+Nat.clog 2 (2+N*R)
/-- Seed cost multiplier `N⁵ · depth N · R` for `N` evaluations. -/
@[expose] def weight (N R : ℕ) := N^5 * depth N * R
/-- For positive `B`, the seed length factor grows logarithmically in the number of `B`-bit
blocks covering `m`. -/
@[expose] def steps (m B : ℕ) := 1+Nat.clog 2 (2+(m+B-1)/B)

theorem pos (h : 1 ≤ N) : 1 ≤ depth N := Vary.log_pos h

theorem many (h : 1 ≤ N) (r : 1 ≤ R) : N ≤ weight N R ∧ R ≤ weight N R := by
  have hd := pos h
  unfold weight
  constructor
  · exact (Nat.le_self_pow (by decide) N).trans
      ((Nat.le_mul_of_pos_right _ hd).trans (Nat.le_mul_of_pos_right _ r))
  · exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos h) hd)

theorem span_bound (h : 1 ≤ N) (r : 1 ≤ R) : weight N R ≤ 2^(7*span N R) := by
  have hs : 2+N*R ≤ 2^(span N R) :=
    (Nat.le_pow_clog (by decide : 1 < 2) _).trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_add_left _ _))
  have hn : N ≤ 2^span N R := by have := Nat.le_mul_of_pos_right N r; omega
  have hr : R ≤ 2^span N R := by have := Nat.le_mul_of_pos_left R h; omega
  have hl : depth N ≤ 2^span N R := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    have z : 2*N ≤ 2^(span N R+1) := by rw [pow_succ]; omega
    exact z.trans (Nat.pow_le_pow_right (by decide) Nat.lt_two_pow_self)
  unfold weight
  refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hn 5) hl) hr).trans_eq ?_
  rw [← pow_mul,← pow_add,← pow_add]
  congr 1
  omega

theorem step_exp {x : ℕ} (hx : 16 ≤ x) : x+3 ≤ 2^(x/2) := by
  have z (d : ℕ) (hd : 8 ≤ d) : 2*d+4 ≤ 2^d := by
    induction d, hd using Nat.le_induction with
    | base => decide
    | succ i hi ih => rw [pow_succ]; omega
  exact le_trans (by omega) (z (x/2) (by omega))

end Account

end PolylogExtractors.JointChanges

end

/-! ## Absorbing the variable seed length without charging a logarithm of entropy -/

section

open Classical Finset

namespace PolylogExtractors.JointChanges
open JointCells
variable {A C W V N L B R J k n m : ℕ}

namespace Account

/-- Quadratic multiplier in C allowing the variable seed length to fit within m. -/
@[expose] def reserve (C : ℕ) := 64*(C+1)*C

theorem absorb (hB : 1 ≤ B) (hC : 1 ≤ C) (hW : 1 ≤ W) (hL : 1 ≤ L)
    (hR : W ≤ 2^(7*L)) (h : reserve C * B * W * L ≤ m) :
    C * B * W * steps m B ≤ m := by
  have hcb : 0 < C*B*W := Nat.mul_pos (Nat.mul_pos hC hB) hW
  let x := m/(C*B*W)
  have hx : 64*(C+1)*L ≤ x := (Nat.le_div_iff_mul_le hcb).mpr (by
    refine le_trans (le_of_eq ?_) h
    unfold reserve
    ring)
  have h₁ := Nat.le_mul_of_pos_left L (by omega : 0 < C+1)
  have h₂ := Nat.le_mul_of_pos_right (C+1) hL
  rw [Nat.mul_assoc 64] at hx
  have ht : 16 ≤ x := by omega
  have ha : m < (x+1)*(C*B*W) :=
    (Nat.div_lt_iff_lt_mul hcb).mp (Nat.lt_succ_self x)
  have hb : (m+B-1)/B ≤ (x+1)*(C*W) := by
    rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hB,Nat.succ_mul]
    rw [show (x+1)*(C*W)*B = (x+1)*(C*B*W) by ring]
    omega
  have hm : 2+(m+B-1)/B ≤ 2^(x-1) := by
    calc
      _ ≤ (x+3)*(C*W) := by
        have := Nat.mul_pos hC hW
        rw [Nat.add_mul] at hb ⊢
        omega
      _ ≤ 2^(x/2)*(2^C*2^(7*L)) :=
        Nat.mul_le_mul (step_exp ht) (Nat.mul_le_mul Nat.lt_two_pow_self.le hR)
      _ ≤ 2^(x-1) := by
        rw [← pow_add,← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  have hs : steps m B ≤ x := by
    have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hm
    unfold steps
    omega
  rw [Nat.mul_comm _ (steps _ _)]
  exact (Nat.le_div_iff_mul_le hcb).mp hs

end Account

end PolylogExtractors.JointChanges

end

/-! ## Moving the rank price to the working entropy -/

section

open Classical Finset

namespace PolylogExtractors.JointChanges
open JointCells
variable {A C W V N L B R J k n m : ℕ}

namespace Account
variable {v : ListCase}

theorem rate_pos (hn : 1 ≤ v.n) (hk : 1 ≤ v.k) (A : ℕ) : 1 ≤ rate A v := by
  refine le_min (Nat.pow_pos (by unfold scale; positivity)) ?_
  rw [Nat.le_div_iff_mul_le (Nat.pow_pos hk),one_mul]
  have hh : 0 < (v.ρ+1)^2*((v.t+1)*v.n)^A :=
    Nat.mul_pos (by positivity) (Nat.pow_pos (Nat.mul_pos (Nat.succ_pos _) hn))
  omega

theorem ceil_mul {x y : ℕ} (h : 0 < y) : x ≤ ((x+y-1)/y)*y := by
  have hk := (Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self ((x+y-1)/y))
  rw [Nat.succ_mul] at hk
  omega

theorem infer (hk : 1 ≤ v.k) (hm : 1 ≤ v.m)
    (hz : v.k ≤ 2*(v.t+1)*v.m) (hx : W*2^A*rate A v ≤ v.m) :
    sufficient A v.n v.m v.ρ W := by
  let t := v.t+1
  let y := (v.ρ+1)^2*(t*v.n)^A
  have hr : rate A v = min ((v.ρ+scale v.n^2)^2) ((y+v.k^A-1)/v.k^A) := rfl
  obtain h|h := min_choice ((v.ρ+scale v.n^2)^2) ((y+v.k^A-1)/v.k^A)
  · refine ⟨hm,Or.inl ?_⟩
    rw [hr,h] at hx
    exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity))).trans hx
  · have hq : y ≤ rate A v * v.k^A := by
      rw [hr,h]
      exact ceil_mul (Nat.pow_pos hk)
    have ht : 0 < (2*t)^A := by unfold t; positivity
    refine ⟨hm,Or.inr (Nat.le_of_mul_le_mul_left ?_ ht)⟩
    calc
      _ = W*2^A*y := by unfold y; simp only [mul_pow]; ring
      _ ≤ W*2^A*(rate A v*v.k^A) := Nat.mul_le_mul_left _ hq
      _ = W*2^A*rate A v*v.k^A := (Nat.mul_assoc _ _ _).symm
      _ ≤ v.m*(2*t*v.m)^A := Nat.mul_le_mul hx (Nat.pow_le_pow_left hz _)
      _ = _ := by rw [mul_pow (2*t) v.m]; ring

end Account

end PolylogExtractors.JointChanges

end

/-! ## Charging the integer part of the output length -/

section

open Classical Finset

namespace PolylogExtractors.JointChanges
open JointCells
variable {A C W V N L B R J k n m : ℕ}

namespace Account
variable (p : Plan)

theorem ambient : p.n ≤ p.v.n + p.v.n :=
  (Disclosure.ambient_bounds p.mode p.v.n).2

theorem spread : p.B ≤ 2*(scale p.v.n + p.b + p.obs) := by
  have := Bill.stretch (ambient p)
  unfold Plan.B
  omega

theorem factor (A : ℕ) : price A p.v = (scale p.v.n+p.b+p.obs) *
    weight (p.t+1) (rate A p.v) * span (p.t+1) (rate A p.v) * (p.t+1) := by
  unfold price weight span depth Vary.indexLog
  dsimp only [Plan.t,Plan.b,Plan.obs]
  ring

theorem floor_ok (hl : 8*(p.B*(p.t+1)) ≤ p.k) :
    p.t+1 ≤ p.k ∧ p.k ≤ 2*(p.t+1)*p.m := by
  have h := p.basic
  have h₁ := Nat.le_mul_of_pos_left (p.t+1) (show 0 < p.B by omega)
  have h₂ := Nat.le_mul_of_pos_right p.B (show 0 < p.t+1 by omega)
  have hc : p.effective+2-2*p.b < (p.m+1)*(p.t+1) :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mp (Nat.lt_succ_self _)
  rw [Nat.succ_mul p.m,Nat.mul_comm p.m] at hc
  have e : p.effective = p.k - p.obs := rfl
  rw [e] at hc
  rw [Nat.mul_assoc 2]
  omega

theorem budget (hc : 1 ≤ C) (h : Valid A (16*reserve C) p.v) :
    p.t+1 ≤ p.v.n ∧ p.v.k ≤ 2*(p.v.t+1)*p.v.m ∧
      C*p.B*weight (p.t+1) (rate A p.v)*p.J ≤ p.m := by
  obtain ⟨hn,hk,hkn,_,_,ht⟩ := h
  let N := p.t+1
  let R := rate A p.v
  have hr := rate_pos hn hk A
  have hw : 1 ≤ weight N R := Nat.le_trans (Nat.succ_pos _) (many (Nat.succ_pos p.t) hr).1
  have hs : 1 ≤ span N R := Nat.le_add_right _ _
  have hB : 1 ≤ p.B := by have := p.basic; omega
  have h₀ : 8*(reserve C*p.B*weight N R*span N R*N) ≤ p.k := by
    rw [factor p] at ht
    refine le_trans ?_ ht
    calc
      _ ≤ 8*(reserve C*(2*(scale p.v.n+p.b+p.obs))*weight N R*span N R*N) := by
        gcongr
        exact spread p
      _ = _ := by unfold N R; ring
  have hc' : 0 < reserve C := by unfold reserve; positivity
  have h₁ : p.B ≤ reserve C*p.B*weight N R*span N R :=
    ((Nat.le_mul_of_pos_left _ hc').trans (Nat.le_mul_of_pos_right _ hw)).trans
      (Nat.le_mul_of_pos_right _ hs)
  have ⟨ht',hf⟩ := floor_ok p
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right N h₁)).trans h₀)
  refine ⟨ht'.trans hkn,hf,absorb hB hc hw hs (span_bound (Nat.succ_pos p.t) hr) ?_⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0 < N from Nat.succ_pos _)
  rw [Nat.mul_assoc 2,Nat.mul_comm (p.t+1)] at hf
  change p.k ≤ 2*(p.m*N) at hf
  change reserve C*p.B*weight N R*span N R*N ≤ p.m*N
  omega

end Account

end PolylogExtractors.JointChanges

end

/-! ## The price of the seed inside one changed output -/

section

open Classical Finset

namespace PolylogExtractors.JointChanges
open JointCells
variable {A C W V N L B R J k n m : ℕ}

namespace Account
variable (p : Plan)

/-- Threshold multiplier covering the seed request under either entropy rate bound. -/
@[expose] def constant (A J : ℕ) := 32000+(64+8*16^A)*J*2048*2^A

theorem dimensions (h : 1200 ≤ p.C₁) : 12*p.u ≤ p.d ∧ scale p.n ≤ p.d := by
  have h' : 1 ≤ p.J := Nat.le_add_right _ _
  have he : 1200*p.B ≤ p.d := Nat.mul_le_mul h (Nat.le_refl p.B) |>.trans
    (Nat.le_mul_of_pos_right _ h')
  unfold Plan.u
  have hs : scale p.n ≤ p.B := by unfold Plan.B; omega
  omega

theorem request (hc : 1200 ≤ p.C₁) :
    p.need.price ≤ 2048*p.d*(p.t+1)^5 * depth (p.t+1) := by
  let t := p.t+1
  have hs := (dimensions p hc).2
  have hd : 1 ≤ depth t := pos (Nat.succ_pos p.t)
  have hb : scale p.n + p.a₀ + p.e ≤ 35*t*p.d := by
    unfold Plan.a₀ Plan.e
    change scale p.n+16*t*(p.d+p.d)+(p.d+p.d) ≤ _
    have hx : p.d ≤ t*p.d := Nat.le_mul_of_pos_left _ (Nat.succ_pos p.t)
    rw [Nat.mul_assoc 16,Nat.mul_add,Nat.mul_assoc 35]
    omega
  have hl : Nat.clog 2 (2*(2*t)) ≤ 2*depth t := by
    have hz := Bill.doubled (a := t) (b := 2*t) (by omega)
    unfold depth Vary.indexLog at *
    omega
  unfold Plan.need Seed.price
  dsimp only
  rw [show 2*p.t+1+1=2*t by unfold t;omega]
  refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ hb) hl).trans ?_
  calc
    _ = 1120*p.d*t^5*depth t := by ring
    _ ≤ 2048*p.d*t^5*depth t := by gcongr; norm_num

theorem fold (hc : 1200 ≤ p.C₁) (A J : ℕ) :
    (64+8*16^A)*(J*p.need.price)*2^A*rate A p.v ≤
      constant A J*p.d*weight (p.t+1) (rate A p.v) := by
  have hs := request p hc
  calc
    _ ≤ (64+8*16^A)*(J*(2048*p.d*(p.t+1)^5*depth (p.t+1)))*2^A*rate A p.v := by gcongr
    _ = ((64+8*16^A)*J*2048*2^A)*p.d*weight (p.t+1) (rate A p.v) := by
      unfold weight
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

end Account

end PolylogExtractors.JointChanges

end
