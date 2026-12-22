module

public import PEConcreteFamily
public import PEInstMixed
import PEProofs

public section
noncomputable section

/-! # Joint witnesses for sharp lengths and both dense-input regimes -/

section

namespace PolylogExtractors.Inst
open Classical Finset PolylogExtractors.Dense JointCells Maximum Density

/-- Simultaneous, unbounded instances at two distinct dense rates.
The shared domain supplies all four uniform programs and the next-bit converses. -/
theorem density_applied :
    ∃ M : ℕ, 1 ≤ M ∧
      (∀ N : ℕ, ∃ d : {k : ℕ // Room M k}, N ≤ d.val-3 ∧
        Valid (d,false) ∧ Valid (d,true)) ∧
      Brief M ∧ Profile M ∧ Mixed M .pair ∧ Mixed M .sum := by
  obtain ⟨a,b⟩ := Density.result
  have h := a gap (by norm_num [gap]) (by norm_num [gap])
  obtain ⟨C,hc,l⟩ := from_length h.1
  obtain ⟨D,_,p⟩ := from_profile h.2
  obtain ⟨E,_,m⟩ := from_hash (b gap (by norm_num [gap]) (by norm_num [gap]))
  let M := C+D+E
  have e : E ≤ M := by unfold M;omega
  refine ⟨M,by unfold M;omega,?_,l M (by unfold M;omega),p M (by unfold M;omega),
    m M e .pair,m M e .sum⟩
  intro N
  obtain ⟨k,a,u⟩ := sizes M N
  exact ⟨⟨k,a⟩,u,Inst.valid _,Inst.valid _⟩

/-- On the input of rate three quarters, test the short and profile
programs. A competing prefix one bit longer fails at the same threshold. -/
theorem density_verified :
    ∃ M : ℕ, 1 ≤ M ∧ ∃ i : Inst.Cases M, 128 ≤ output i ∧ i.2 = false ∧ Valid i ∧
      (∃ F, experiment i F ≤ 1/4) ∧
      (∃ G, experiment i G ≤ Density.profile (cell (short i) i.2) +
        Density.slack (cell (short i) i.2) true) ∧
      ∃ μ ν, ∃ (f : Word (size i) → Word 1), Source μ (short i) ∧ Source ν (other i) ∧
        1/4 < Shortfall.adv .sum μ ν (fun x _ => f x)
          (fun x y => window (output i+1) 0 (x+y)) := by
  obtain ⟨a,b⟩ := Verified.density gap (by norm_num [gap]) (by norm_num [gap])
  obtain ⟨C,c,q⟩ := from_length a
  obtain ⟨D,_,u⟩ := from_profile b
  obtain ⟨k,w,r⟩ := sizes (C+D) 128
  let i : Inst.Cases (C+D) := (⟨k,w⟩,false)
  obtain ⟨F,v,_⟩ := q (C+D) (by omega)
  obtain ⟨G,g,_⟩ := u (C+D) (by omega)
  exact ⟨C+D,by omega,i,r,rfl,Inst.valid i,⟨F i,(v i).1⟩,⟨G i,(g i).1 true⟩,
    (v i).2 (fun x y => window (output i+1) 0 (x+y))⟩

/-- The two rates use different sides of the density alternative. The
next-bit obstruction in each mode still has bounded triple sumset. -/
theorem shifts_verified :
    ∃ M : ℕ, 1 ≤ M ∧ ∃ d : {k : ℕ // Room M k}, 128 ≤ d.val-3 ∧
      (∀ v : Bool,
        let i : Inst.Cases M := (d,v)
        Valid i ∧ ∀ m : Mode,
          (∃ F : Word (size i) × Word (size i) → Word (longer i m),
            Density.excess m (left i) (right i) report (fun x y => F (read m x y)) ≤ 1/4) ∧
          ∃ μ ν, ∃ (f : Word (size i) → Word 1),
            Source μ (short i) ∧ Source ν (other i) ∧ Density.Triple ν (other i) 4 ∧
            Large gap (job (short i) i.2) ν ∧
            1/4 < Density.excess m μ ν (fun x y => if m = .pair then f x else f y)
              (fun x y => window (longer i m+1) 0 (x+y))) := by
  obtain ⟨M,h,p⟩ := from_hash (Verified.shifts gap (by norm_num [gap]) (by norm_num [gap]))
  obtain ⟨k,w,r⟩ := sizes M 128
  refine ⟨M,h,⟨k,w⟩,r,?_⟩
  intro v
  let i : Inst.Cases M := (⟨k,w⟩,v)
  refine ⟨Inst.valid i,?_⟩
  intro m
  obtain ⟨F,q,_⟩ := p M le_rfl m
  exact ⟨⟨F i,(q i).1⟩,(q i).2 (fun x y => window (longer i m+1) 0 (x+y))⟩

end PolylogExtractors.Inst

end

/-! ## A scale at which the logarithmic price is paid -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Case

private theorem large_power {v : ℕ} (h : 10 ≤ v) : 19*v+22 ≤ 2^v := by
  induction v, h using Nat.le_induction with
  | base => decide
  | succ v _ ih => rw [pow_succ]; omega

theorem enough_of_size {p : Case} {v B : ℕ} (h : 10 ≤ v) (c : B ≤ v)
    (l : 2^(2^v) ≤ p.k) (s : p.P ≤ 2^(v+1)) : p.enough B := by
  have q := (basics p).2.2
  have j : Nat.clog 2 p.P ≤ p.P := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  calc
    B*p.P^5*p.Q^4*(Nat.clog 2 p.P)^5
      ≤ B*p.P^5*(2*p.P^2)^4*p.P^5 := by gcongr
    _ = B*2^4*p.P^18 := by ring
    _ ≤ 2^v*2^4*(2^(v+1))^18 := by
      have d : B ≤ 2^v := c.trans Nat.lt_two_pow_self.le
      gcongr
    _ = 2^(v+4+(v+1)*18) := by rw [pow_add _ (v+4),pow_add _ v 4,pow_mul]
    _ ≤ 2^(2^v) := Nat.pow_le_pow_right (by decide) (by have := large_power h; omega)
    _ ≤ p.k := l

theorem example_scale {p : Case} {v : ℕ} (h : 32+p.obs+p.ρ+p.t ≤ v)
    (n : p.n = 2*p.k) (k : p.k ≤ 2^(v+1)*2^(2^v)) : p.P ≤ 2^(v+1) := by
  have f : 4*p.n ≤ 2^(v+4+2^v) := by
    rw [n,pow_add,show v+4 = v+1+3 by omega,pow_add]
    linarith only [k]
  have y := Nat.clog_le_of_le_pow f
  have z := large_power (by omega : 10 ≤ v)
  unfold P
  rw [pow_succ]
  omega

end PolylogExtractors.ChangeCurve.Case

end

/-! ## Arbitrarily large instances with each prescribed residue -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Case

theorem inhabited (t r B N obs ρ : ℕ) (ht : 0 < t) (hr : r ≤ t) :
    ∃ (p : Case) (m : ℕ), p.Valid ∧ N ≤ p.n ∧ p.n = 2*p.k ∧ p.obs = obs ∧
      p.ρ = ρ ∧ p.t = t ∧ p.l = m ∧ p.k = p.obs + m*(t+1)+r ∧
      p.ratio = 2^r ∧ p.enough B := by
  let v := 32+obs+ρ+t+B+N
  let m := 2^(2^v)
  let k := obs + m*(t+1)+r
  let p : Case := ⟨2*k,k,t,obs,ρ,m⟩
  have i : 32+obs+ρ+t ≤ v := by unfold v; omega
  have y : v ≤ 2^v := Nat.lt_two_pow_self.le
  have z : v ≤ m := y.trans Nat.lt_two_pow_self.le
  have d : m ≤ k := by unfold k; rw [mul_add,mul_one]; omega
  have c : k ≤ 2^(v+1)*m := by
    have x : obs+r ≤ m := by omega
    have a := Nat.mul_le_mul_right m (show t+2 ≤ 2^(v+1) by rw [pow_succ]; omega)
    unfold k
    rw [add_mul,mul_comm t] at a
    rw [mul_add,mul_one]
    omega
  have a : p.P ≤ 2^(v+1) := example_scale (v := v) i rfl c
  refine ⟨p,m,⟨?_,?_,ht⟩,?_,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · change 0 < 2*k
    omega
  · change k ≤ 2*k
    omega
  · change N ≤ 2*k
    have : N ≤ v := by unfold v; omega
    omega
  · have s := ratio_at (p := p) (m := m) (r := r) (d := 0) rfl
    simpa only [Nat.add_zero,pow_zero,one_pow,div_one] using s
  exact enough_of_size (by omega : 10 ≤ v) (by unfold v; omega) d a

end PolylogExtractors.ChangeCurve.Case

end

/-! ## Nonvacuity of the profile and the half-error maximum -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve

/-- The two inputs can both have entropy rate exactly one half.  At the same
public parameters the converse applies to every competing output length. -/
theorem half_examples :
    ∃ (D : Mode → Case → Prop) (G : (b : Mode) → (p : Case) → p.Map),
      Uniform D G ∧ (∀ t r B N obs ρ : ℕ, 0 < t → r ≤ t →
      ∃ (p : Case) (m : ℕ), p.Valid ∧ N ≤ p.n ∧ p.n = 2*p.k ∧ p.obs = obs ∧
        p.ρ = ρ ∧ p.t = t ∧ p.l = m ∧ p.k = p.obs + m*(t+1)+r ∧
        p.ratio = 2^r ∧ p.enough B ∧
        ∀ b L, Exact D G {p with l := L} (m + if t+2 ≤ 2^r then 1 else 0) b) := by
  obtain ⟨D,G,h,s⟩ := Verified.extraBit
  refine ⟨D,G,h,?_⟩
  intro t r B N obs ρ ht hr
  obtain ⟨C,c⟩ := s t ht
  obtain ⟨p,m,v,n,d,a,q,e,l,z,u,f⟩ := Case.inhabited t r (B+C) N obs ρ ht hr
  exact ⟨p,m,v,n,d,a,q,e,l,z,u,f.weaken (Nat.le_add_right B C),fun b L =>
    c {p with l := L} m r v e hr z (f.weaken (Nat.le_add_left C B)) b⟩

end PolylogExtractors.ChangeCurve

end

/-! ## Paying the logarithmic and rate charges at once -/

section

open Classical Finset
namespace PolylogExtractors.Sample

variable {A j c d k : ℕ}
/-- Coefficient covering logarithmic and rate costs at entropy at least half the input width. -/
@[expose] def budget (A c : ℕ) := 4*c*2^A

theorem rate_le (j : ℕ) : (1 + L j^2)^2 ≤ 4*L j^4 := by
  have i : 1 ≤ L j := by have := scale_pos j; omega
  have w : 1 + L j^2 ≤ 2*L j^2 := by have := Nat.one_le_pow 2 (L j) i; omega
  exact (Nat.pow_le_pow_left w 2).trans_eq (by ring)

theorem ample_both (b : ample (budget A c) j) (u : K j ≤ k) (h : d ≤ c*L j) :
    d * (1+scale (N j)^2)^2 ≤ k ∧ d * (1+1)^2 * (N j)^A ≤ k*k^A := by
  have i : 1 ≤ 2^A := Nat.one_le_pow _ _ (by decide)
  have l : 1 ≤ L j := by have := scale_pos j; omega
  have f := b.trans u
  have q : d * (1+scale (N j)^2)^2 ≤ k :=
    calc
      _ ≤ c*L j*(4*L j^4) := Nat.mul_le_mul h (rate_le j)
      _ = 4*c*L j^5 := by ring
      _ ≤ budget A c*L j^10 := Nat.mul_le_mul (Nat.le_mul_of_pos_right _ i)
        (Nat.pow_le_pow_right l (by decide))
      _ ≤ k := f
  have g : d * (1+1)^2 * 2^A ≤ k :=
    calc
      _ ≤ c*L j*(1+1)^2 * 2^A := by gcongr
      _ = budget A c*L j := by unfold budget; ring
      _ ≤ budget A c*L j^10 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
      _ ≤ k := f
  rw [N,mul_pow,← mul_assoc]
  exact ⟨q,Nat.mul_le_mul g (Nat.pow_le_pow_left u _)⟩

theorem ample_paid (b : ample (budget A c) j) (u : K j ≤ k) (h : d ≤ c*L j) :
    sufficient A (N j) k 1 d := by
  have a : 1 ≤ K j := by unfold K;omega
  exact ⟨a.trans u,Or.inl (ample_both b u h).1⟩

end PolylogExtractors.Sample

end

/-! ## One threshold for all nearby deficits in both input models -/

section

open Classical Finset
namespace PolylogExtractors.Sample

open Maximum
variable {A C j d e u r : ℕ}
/-- Length instance with entropy deficits `d,e`, observation width `u` and additional loss `r`. -/
@[expose] def task (j d e u r : ℕ) : Goal :=
  ⟨⟨N j,N j-d,N j-e,u,1⟩,r⟩

theorem entropy (x : d ≤ K j) (y : e ≤ K j) :
    K j ≤ (task j d e u r).small := by
  change K j ≤ min (N j-d) (N j-e)
  unfold N
  omega

theorem loss (m : Mode) (x : d ≤ K j) (y : e ≤ K j) :
    (task j d e u r).lack m = (if m = .pair then d+e else d) + u := by
  cases m <;> simp [task,Context.lack,Context.available,Disclosure.ambient,N] <;> omega

theorem regular (b : ample (budget A (2*C)) j) (m : Mode)
    (x : d ≤ K j) (y : e ≤ K j) (z : u+r ≤ L j) :
    (task j d e u r).standard A C m := by
  have n : 1 ≤ N j := by unfold N K; omega
  refine ⟨n,Nat.sub_le _ _,Nat.sub_le _ _,Or.inl (ample_paid b (entropy x y) ?_)⟩
  change C * (L j + u + r) ≤ 2*C*L j
  rw [mul_comm 2 C,mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

theorem near (b : ample (budget A (2*C)) j) (m : Mode)
    (x : d ≤ K j) (y : e ≤ K j) (z : d+e+u+r ≤ L j) :
    let p := task j d e u r
    C*((p.ρ+1)^2*(scale p.n + p.lack m + p.r)) ≤ p.small := by
  intro p
  have i : 1 ≤ 2^A := Nat.one_le_pow _ _ (by decide)
  have a : 2*C*4 ≤ budget A (2*C) := by
    unfold budget
    rw [mul_comm _ 4]
    exact Nat.le_mul_of_pos_right _ i
  have c := entropy (u := u) (r := r) x y
  have t := loss (u := u) (r := r) m x y
  change C*((1+1)^2*(L j + (task j d e u r).lack m + r)) ≤ _
  rw [t]
  refine le_trans ?_ (b.trans c)
  have s : L j + (if m = .pair then d+e else d)+u+r ≤ 2*L j := by split <;> omega
  calc
    _ ≤ C*((1+1)^2*(2*L j)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = (2*C*4)*L j := by ring
    _ ≤ _ := Nat.mul_le_mul a (Nat.le_self_pow (by decide) _)

end PolylogExtractors.Sample

end

/-! ## Direct tests of both the upper map and the forbidden next length -/

section

open Classical Finset
namespace PolylogExtractors.Sample

open Maximum Highest

variable {p : Goal} {m : Mode} {l : ℕ} {ε : ℝ}

/-- Secure output witnessed on flat sources with initial-bit parity and all required disclosure
directions. -/
@[expose] def Realized (p : Goal) (m : Mode) (l : ℕ) (ε : ℝ) :=
  ∃ (μ ν : Word p.n → ℝ) (F : Word p.n × Word p.n → Word l),
    ExactSource μ p.k₁ ∧ ExactSource ν p.k₂ ∧ Observed (bit (n := p.n) p.u) p.ρ ∧
    secure p.toContext m ε F ∧
    Shortfall.adv m μ ν (bit p.u) (fun x y => F (read m x y)) ≤ ε ∧
    (m = .sum → p.k₁ = p.k₂ →
      distance μ ν (fun _ _ => 1) (fun x y => (x,bit p.u x y))
        (fun x y => F (read .sum x y)) ≤ ε)

/-- Length `l` meets the prescribed error and every `(l+1)`-bit map exceeds it. -/
@[expose] def Sharp (p : Goal) (m : Mode) (l : ℕ) (ε : ℝ) :=
  0 < ε ∧ (2:ℝ)^(p.r+2)*ε^2 = 1 ∧ p.u+p.r+24 ≤ p.small ∧
    p.optimalBits m p.r = l ∧ Realized p m l ε ∧
    ∀ G : Word p.n × Word p.n → Word (l+1),
      ∃ μ ν, ∃ f : Word p.n → Word p.u,
        Source μ p.k₁ ∧ Source ν p.k₂ ∧ Observed (fun x (_ : Word p.n) => f x) p.ρ ∧
        ε < Shortfall.adv m μ ν (fun x _ => f x) (fun x y => G (read m x y))

theorem apply_secure {F : Word p.n × Word p.n → Word l}
    (h : secure p.toContext m ε F) (d : 1 ≤ p.small)
    (a : p.k₁ ≤ p.n) (b : p.k₂ ≤ p.n) : Realized p m l ε := by
  obtain ⟨μ,hμ⟩ := law ((le_min_iff.mp d).1) a
  obtain ⟨ν,hν⟩ := law ((le_min_iff.mp d).2) b
  have o := observed p.n p.u p.ρ
  have v := h μ ν _ hμ.1 hν.1 o
  refine ⟨μ,ν,F,hμ,hν,o,h,?_,?_⟩
  · cases m
    · exact v
    exact v.1
  intro e
  subst m
  exact v.2

theorem sharp (never : Maximum.Impossible) (a : p.k₁ ≤ p.n) (b : p.k₂ ≤ p.n)
    (d : p.u+p.r+24 ≤ p.small) (hi : 0 < ε) (he : (2:ℝ)^(p.r+2)*ε^2 = 1)
    (e : p.optimalBits m p.r = l) {F : Word p.n × Word p.n → Word (p.optimalBits m p.r)}
    (h : withError p m F) : Sharp p m l ε := by
  subst l
  exact ⟨hi,he,d,rfl,apply_secure (h ε hi.le he) (by omega) a b,
    never p m _ ε a b d hi.le he (Nat.lt_succ_self _)⟩

end PolylogExtractors.Sample

end

/-! ## One scale includes the balanced and the near-full cases -/

section

open Classical Finset
namespace PolylogExtractors.Sample

open Maximum
variable {A C j d e u r : ℕ}

/-- Every standard instance attains the predicted optimal length and rules out one more bit. -/
@[expose] def Solves (A C : ℕ) :=
  ∀ (p : Goal) (m : Mode), p.standard A C m → ∀ (l : ℕ) (ε : ℝ),
    0 < ε → (2:ℝ)^(p.r+2)*ε^2 = 1 → p.optimalBits m p.r = l → Sharp p m l ε

theorem solver (c : Longest A) (v : Maximum.Impossible) :
    ∃ C : ℕ, 1 ≤ C ∧ Solves A C := by
  obtain ⟨B,b,s⟩ := c
  refine ⟨B,b,?_⟩
  intro p m f l ε a e i
  obtain ⟨F,h,_⟩ := s m
  obtain ⟨fit,q⟩ := h ⟨p,f⟩
  exact sharp v f.2.1 f.2.2.1 fit a e i q

/-- Equal half-entropy inputs with a single observed bit and error one quarter. -/
@[expose] def ordinary (j : ℕ) := task j (K j) (K j) 1 2

theorem ordinary_K (j : ℕ) : (ordinary j).k₁ = K j ∧ (ordinary j).k₂ = K j := by
  simp [ordinary,task,N,two_mul]

theorem ordinary_length (j : ℕ) (m : Mode) :
    (ordinary j).optimalBits m (ordinary j).r = (ordinary j).available m - 3 := by
  have l := loss (j := j) (u := 1) (r := 2) m le_rfl le_rfl
  have s : 4 ≤ (ordinary j).lack m := by
    unfold ordinary
    rw [l]
    unfold K
    split <;> omega
  have i : (ordinary j).r = 2 := rfl
  have u : (ordinary j).u = 1 := rfl
  simp only [Context.optimalBits,Context.bonus,Context.length,i,u]
  split_ifs <;> omega

theorem ordinary_hit (h : Solves A C) (b : ample (budget A (2*C)) j) (m : Mode) :
    let p := ordinary j
    p.standard A C m ∧ 0 < p.available m-3 ∧ Sharp p m (p.available m-3) (1/4) := by
  intro p
  have t : p.standard A C m :=
    regular b m le_rfl le_rfl (by have := scale_pos j; omega)
  refine ⟨t,?_,h p m t _ _ (by norm_num) ?_ (ordinary_length j m)⟩
  · change 0 < (ordinary j).available m-3
    have s : 5 ≤ K j := by unfold K; omega
    cases m <;> simp only [Context.available,cond,(ordinary_K j).1,(ordinary_K j).2] <;> omega
  · change (2:ℝ)^(2+2)*(1/4)^2 = 1
    norm_num

end PolylogExtractors.Sample

end

/-! ## Separate price for the ordinary output program -/

section

open Classical Finset
namespace PolylogExtractors.Sample

open Maximum
variable {A C D j : ℕ}

/-- At loss two, all standard instances realize the base length at error one quarter. -/
@[expose] def RegularMaps (A C : ℕ) :=
  ∀ (p : Goal) (m : Mode), p.standard A C m → p.r = 2 →
    Realized p m (p.length m p.r) (1/4)

theorem regular_maps (a : Ordinary A) : ∃ C : ℕ, 1 ≤ C ∧ RegularMaps A C := by
  obtain ⟨C,c,f⟩ := a
  refine ⟨C,c,?_⟩
  intro p m s r
  obtain ⟨F,h,_⟩ := f m
  let i : Cases A C m := ⟨p,s⟩
  have hε : (2:ℝ)^(p.r+2)*(1/4)^2 = 1 := by rw [r];norm_num
  have d : p.u+p.r+24 ≤ p.small := (h i).1
  exact apply_secure ((h i).2 _ (by norm_num) hε) (by omega) s.2.1 s.2.2.1

theorem two_more (j : ℕ) (m : Mode) :
    let p := task j 1 0 0 2
    p.optimalBits m p.r = p.length m p.r + 2 := by
  intro p
  have i : 5 ≤ K j := by unfold K; omega
  have z : p.lack m = 1 := by
    change (task j 1 0 0 2).lack m = 1
    rw [loss m (by omega) (by omega)]
    split <;> decide
  have t : p.r = 2 := rfl
  have v : p.u = 0 := rfl
  have y : p.k₂ = p.n := Nat.sub_zero _
  simp [Context.optimalBits,Context.bonus,z,t,v,y]

/-- The quarter-error base length is attained and adding `extra` bits gives the exact optimum. -/
@[expose] def BothLengths (A C D j : ℕ) (m : Mode) (extra : ℕ) (p : Goal) :=
  p.n = N j ∧ p.standard A C m ∧ p.standard A D m ∧
  Realized p m (p.length m p.r) (1/4) ∧ Sharp p m (p.length m p.r+extra) (1/4)

theorem together (a : Solves A C) (w : RegularMaps A D)
    (b : ample (budget A (2*C)) j) (f : ample (budget A (2*D)) j) (m : Mode) :
    BothLengths A C D j m 0 (ordinary j) ∧ BothLengths A C D j m 2 (task j 1 0 0 2) := by
  have h := scale_pos j
  have k : 5 ≤ K j := by unfold K;omega
  have r : (ordinary j).standard A D m := regular f m le_rfl le_rfl (by omega)
  have v : (task j 1 0 0 2).standard A C m := regular b m (by omega) (by omega) (by omega)
  have e : (task j 1 0 0 2).standard A D m := regular f m (by omega) (by omega) (by omega)
  obtain ⟨p,_,q⟩ := ordinary_hit a b m
  exact ⟨⟨rfl,p,r,w _ m r rfl,q⟩,
    ⟨rfl,v,e,w _ m e rfl,a _ m v _ _ (by norm_num)
      (by change (2:ℝ)^(2+2)*(1/4)^2 = 1;norm_num) (two_more _ _)⟩⟩

end PolylogExtractors.Sample

end
