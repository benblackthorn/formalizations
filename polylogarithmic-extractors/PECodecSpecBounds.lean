module

public import PECodecMarks

public section
noncomputable section

/-! # Numerical and actual seeds for one marked answer -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

namespace Reject
open Budget
variable (B : Machine p)

@[expose] def alarm (μ : p.State → ℝ) (h : ℕ) (s : Word p.d) (x y : p.State) :=
  marked B μ h s (B.indexAt s x) (B.indexAt s y) (window (3*h) 0 (B.answerAt s x y))

theorem clean (g : B.Clean h v)
    (a : Source μ 0) (b : Source ν 0)
    (x : entropy (p := p) μ (6*h)) (y : entropy (p := p) ν (6*h)) :
    (avg fun s => mean μ ν (alarm B μ h s)) ≤ 1/(2:ℝ)^v + 1/(2:ℝ)^h := by
  have d := g.light_prefix a b x y _ (bounded B μ h)
  simp only [Mean.sub,Avg.sub] at d
  exact (sub_le_iff_le_add.mp d).trans (add_le_add le_rfl
    (Avg.le fun _ => Mean.le a b fun _ _ => count B a h _ _ _))

variable {B}

theorem shift {K : SeedMap p} (w : KeyLaw (p := p) K h)
    (a : Source μ 0) (b : Source ν 0)
    (x : entropy (p := p) μ (6*h)) (y : entropy (p := p) ν (6*h))
    (e : p.r+p.a ≤ 3*h) (s : Word p.d) :
    mean μ ν (fun i j => if K i j = s then alarm B μ h s i j else 0) -
      (1/(2:ℝ)^p.d) * mean μ ν (alarm B μ h s) ≤ 6*(1/(2:ℝ)^p.a) := by
  have w' : Budget (fun (_ : p.State) y => B.indexAt s y) p.r p.r :=
    (Budget.right (Budget.labels (B.indexAt s) (TV.card _).le)).relax (Nat.zero_le _) le_rfl
  have l : LeafTest (fun (_ : p.State) y => B.indexAt s y) (alarm B μ h s) := by
    intro j
    left
    refine ⟨fun i => marked B μ h s (B.indexAt s i) j (window (3*h) 0 (B.H j i.1)),
      fun _ => bounded _ _ _ _ _ _ _,?_⟩
    intro i y eq
    subst j
    rfl
  have t := w.leaf a b x y id id s none (alarm B μ h s) (fun _ _ => bounded B μ h s _ _ _) w'
    (by omega) l
  simpa only [strike,keyReport,id_eq,and_self,↓reduceIte,Mean.sub,Mean.smul] using t

end Reject
end Machine

end PolylogExtractors.SplitState

end

/-! ## When neither answer is common the independent check pays -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

namespace Reject
open Budget
variable (B : Machine p)

@[expose] def unseen (μ ν : p.State → ℝ) (h : ℕ) (s : Word p.d) (i j : Word p.r)
    (x y : p.State) :=
  if x ∈ Heavy.rest (localLaw B μ s i j) (Separation.read B j) (2*h) ∧
      y ∈ Heavy.rest (localLaw B ν s j i) (Separation.read B i) (2*h) then
    B.pass (Separation.read B j x) (Separation.read B i y)
  else 0

@[expose] def residue (μ ν : p.State → ℝ) (h : ℕ) (s : Word p.d) (x y : p.State) :=
  unseen B μ ν h s (B.indexAt s x) (B.indexAt s y) x y

theorem double (a : Source μ 0) (b : Source ν 0) (u : B.CheckLaw h) (e : 3*p.a ≤ h)
    (s : Word p.d) : mean μ ν (residue B μ ν h s) ≤ 4*(1/(2:ℝ)^p.a) := by
  apply (seen B s).each a b
  rintro ⟨i,j⟩
  refine ⟨unseen B μ ν h s i j,?_,?_⟩
  · intro x y w
    obtain ⟨r,t⟩ := Prod.mk.inj w
    subst i j
    rfl
  rw [reversed]
  have w := u.rare (inside_source a (fibre (record B s) (i,j)))
    (inside_source b (fibre (record B s) (j,i)))
    (Heavy.light _ (Separation.read B j) (2*h)) (Heavy.light _ (Separation.read B i) (2*h))
    (by omega)
  refine (Mean.congr _ _ ?_).le.trans w
  intro x y
  unfold unseen localLaw
  congr 1

theorem triggered (μ : p.State → ℝ) (h : ℕ) (s : Word p.d) (x y : p.State)
    (r : x ∉ Heavy.rest (localLaw B μ s (B.indexAt s x) (B.indexAt s y))
      (Separation.read B (B.indexAt s y)) (2*h)) :
    alarm B μ h s x y = 1 := by
  rw [alarm,marked]
  apply ite_eq_left
  refine mem_image.mpr ⟨Separation.read B (B.indexAt s y) x,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
  by_contra e
  apply r
  rw [Heavy.skip,Heavy.label,ite_eq_right e]

theorem pay (μ ν : p.State → ℝ) (h : ℕ) (s : Word p.d) (x y : p.State) :
    B.pass (B.answerAt s x y) (B.answerAt s y x) ≤
      alarm B μ h s x y + alarm B ν h s y x + residue B μ ν h s x y := by
  have a : 0 ≤ alarm B μ h s x y := (bounded B μ h s _ _ _).1
  have b : 0 ≤ alarm B ν h s y x := (bounded B ν h s _ _ _).1
  rw [residue,unseen]
  split
  · exact le_add_of_nonneg_left (add_nonneg a b)
  next e =>
    rw [add_zero]
    refine (B.pass_le _ _).trans ?_
    rcases not_and_or.mp e with e|e
    · rw [triggered B μ h s x y e]
      exact le_add_of_nonneg_right b
    rw [triggered B ν h s y x e]
    exact le_add_of_nonneg_left a

end Reject
end Machine

end PolylogExtractors.SplitState

end

/-! ## Summing over numerical values of the actual key -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

namespace Reject
open Budget
variable (B : Machine p)

theorem actual (μ ν : p.State → ℝ) (K : SeedMap p) (F : Probe p) :
    mean μ ν (fun i j => F (K i j) i j) =
      ∑ s, mean μ ν (fun i j => if K i j = s then F s i j else 0) := by
  rw [← Mean.fin _ _ (fun s i j => if K i j = s then F s i j else 0)]
  refine Mean.congr _ _ fun i j => ?_
  simp

theorem alarm_sum (g : B.Clean h v) {K : SeedMap p} (w : KeyLaw (p := p) K h)
    (a : Source μ 0) (b : Source ν 0)
    (x : entropy (p := p) μ (6*h)) (y : entropy (p := p) ν (6*h)) (e : p.r+p.a ≤ 3*h) :
    mean μ ν (fun i j => alarm B μ h (K i j) i j) ≤
      (2:ℝ)^p.d * (6*(1/2^p.a)) + (1/2^v+1/2^h) := by
  rw [actual μ ν K (alarm B μ h)]
  refine (sum_le_sum fun s _ => sub_le_iff_le_add.mp (shift (B := B) w a b x y e s)).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,TV.card_real]
  refine add_le_add le_rfl ?_
  have t := clean B g a b x y
  rw [← Bit.fair_avg] at t
  exact t

theorem residue_sum (a : Source μ 0) (b : Source ν 0) (u : B.CheckLaw h) (e : 3*p.a ≤ h) :
    mean μ ν (fun i j => residue B μ ν h (B.key i j) i j) ≤
      (2:ℝ)^p.d * (4*(1/2^p.a)) := by
  rw [actual μ ν B.key (residue B μ ν h)]
  have step (s : Word p.d) : mean μ ν
      (fun i j => if B.key i j = s then residue B μ ν h s i j else 0) ≤ 4*(1/(2:ℝ)^p.a) := by
    refine (Mean.mono a b ?_).trans (double B a b u e s)
    intro i j
    split
    · exact le_rfl
    rw [residue,unseen]
    split <;> first | exact B.pass_nonneg _ _ | exact le_rfl
  refine (sum_le_sum (s := univ) fun s _ => step s).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,TV.card_real]

end Reject
end Machine

end PolylogExtractors.SplitState

end

/-! ## Charging the pair seed to the original entropy gap -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Charge
open JointCells

variable {A n g V W : ℕ}

theorem reduce (hg : 200 ≤ g) (hb : (3200+200*400^A)*V ≤ W)
    (h : sufficient A n g 0 W) : sufficient A (n+n) (g/100) 0 V := by
  have h₁ : g ≤ 200*(g/100) := by omega
  refine ⟨by omega,?_⟩
  rcases h.2 with e|e
  · left
    have hx : 0+scale (n+n)^2 ≤ 4*(0+scale n^2) := by
      have hs := Nat.pow_le_pow_left (Bill.stretch (n := n) (n' := n+n) le_rfl) 2
      rw [mul_pow] at hs
      omega
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 100),mul_comm _ 100]
    calc
      _ ≤ 100*(V*(4*(0+scale n^2))^2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _))
      _ = 1600*V*(0+scale n^2)^2 := by ring
      _ ≤ W*(0+scale n^2)^2 := Nat.mul_le_mul_right _
        ((Nat.mul_le_mul_right V (by omega : 1600 ≤ 3200+200*400^A)).trans hb)
      _ ≤ g := e
  · right
    refine Nat.le_of_mul_le_mul_left (c := 200*200^A) ?_ (by positivity)
    calc
      _ = 200*400^A*V*(0+1)^2*n^A := by
        rw [show 400=200*2 by decide,mul_pow,← two_mul n,mul_pow]
        ring
      _ ≤ W*(0+1)^2*n^A := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        ((Nat.mul_le_mul_right V (Nat.le_add_left _ 3200)).trans hb))
      _ ≤ g*g^A := e
      _ ≤ 200*(g/100)*(200*(g/100))^A := Nat.mul_le_mul h₁ (Nat.pow_le_pow_left h₁ A)
      _ = 200*200^A*(g/100*(g/100)^A) := by rw [mul_pow]; ring

end Charge

end PolylogExtractors.SplitState

end

/-! ## Lengths of the code and the common threshold constant -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Spec
open JointCells Tower
variable {A : ℕ} (kit : Kit A) (p : Params)

@[expose] def cost := 2^180 + ((3200*kit.C)^2*2 + (3200+200*400^A)*kit.J*2^170)

@[expose] def gap := p.n-(p.m+p.ℓ)
@[expose] def h := gap p / 100
@[expose] def v := p.b+scale p.n
@[expose] def d := 2^150*(v p+7)
@[expose] def a := 8*d p
@[expose] def j := level (a p)
@[expose] def e := deg (j p)
@[expose] def q := p.ℓ + 24*h p
@[expose] def m := p.m + 4*h p
@[expose] def x := p.n - (q p + e p)
@[expose] def r := 2*(kit.C*(v p+7)*readRatio (v p+7) p.n)

@[expose] def request : Seed :=
  ⟨p.n+p.n,h p,16*a p,e p+(e p+e p),1,0⟩

theorem twenty : 20 ≤ v p := by unfold v scale; omega
theorem dpos : 1 ≤ d p := by unfold d; omega
theorem field : 2*a p ≤ e p ∧ e p ≤ 6*(a p+1) := ⟨large _,small _⟩
theorem gap_le : gap p ≤ p.n := Nat.sub_le _ _

theorem price : (request p).price ≤ 2^170*v p := by
  have s := Bill.stretch (n := p.n) (n' := p.n+p.n) le_rfl
  have t : scale p.n ≤ v p := Nat.le_add_left _ _
  have e₀ := (field p).2
  have w := twenty p
  have z : Nat.clog 2 (2*(1+1)) = 2 := by decide
  change (scale (p.n+p.n)+16*a p+(e p+(e p+e p)))*(1+1)^4*
    Nat.clog 2 (2*(1+1)) ≤ _
  rw [z]
  unfold a d at e₀ ⊢
  omega

theorem cost_pos : 1 ≤ cost kit := by unfold cost; omega

end Spec

end PolylogExtractors.SplitState

end

/-! ## Paying for the pair seed and the shared long index -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Spec
open JointCells
variable {A : ℕ} {kit : Kit A} {p : Params} (w : Room A (cost kit) p)
include w

theorem dominates : 2^180 * v p ≤ gap p := by
  have b := Bill.base w.2.2.2 (gap_le p)
  exact (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans b

theorem enough : 1000*a p ≤ h p := by
  have x := dominates w
  have y := twenty p
  unfold h a d
  omega

theorem index (ha : 1 ≤ A) : 16*r kit p ≤ h p := by
  have w₁ : 10 ≤ 3200 * kit.C := by have := kit.hc; omega
  have w₂ : (3200*kit.C)^2*(v p+7) ≤ cost kit*v p := by
    calc
      _ ≤ (3200*kit.C)^2*(2*v p) := Nat.mul_le_mul_left _ (by have := twenty p; omega)
      _ = (3200*kit.C)^2*2*v p := by rw [mul_assoc _ 2]
      _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _))
  have t := Bill.ratio ha w.2.2.2 (gap_le p) (by omega : 1 ≤ v p+7) w₁ w₂
  rw [h,Nat.le_div_iff_mul_le (by decide : 0 < 100)]
  refine le_trans ?_ t
  unfold r
  exact le_of_eq (by ring)

theorem budget : sufficient A (request p).n (request p).k (request p).ρ
    (kit.J * (request p).price) := by
  have u : 200 ≤ gap p := by have := dominates w; have := twenty p; omega
  refine Charge.reduce u ?_ w.2.2.2
  calc
    _ ≤ (3200+200*400^A)*(kit.J*(2^170*v p)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (price p))
    _ = (3200+200*400^A)*kit.J*2^170*v p := by rw [mul_assoc,mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))

@[expose] def seed (w : Room A (cost kit) p) : JointCases A kit.J :=
  ⟨request p,by
    have := (field p).1
    have := dpos p
    have := gap_le p
    have b := budget w
    have hn := w.2.2.1
    refine ⟨?_,?_,?_,?_,b⟩
    all_goals dsimp only [request,h,a] at *; omega⟩

end Spec

end PolylogExtractors.SplitState

end
