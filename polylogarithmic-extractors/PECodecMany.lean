module

public import PECodecObserve
import PEArcProof

public section
noncomputable section

/-! # The list estimate in terms of a single request -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Code
variable {n m t c h : ℕ} {δ : ℝ} {D : Decoder n m} {E : Encoder n m t}
    {T : Type} [Fintype T] {H : Word n → Word n → T}

variable {ℓ j : ℕ} {L : Table n (WordPair ℓ)} {f : Request n m ℓ}
    {d : Bool}

theorem list_event (s : Screen E D c δ) (q : Simulate D c h δ) (hm : 1 ≤ m)
    (l : Budget L ℓ ℓ) (b : Permitted d f) (e : price d ℓ m h j + 1 ≤ c)
    (U : WordPair ℓ × Replies m j → ℝ) (u : Binary U) (z : Word m) :
    let W := fun x y => U (L x y,collected D f L j x y)
    sample E z W - ambient W ≤ δ+j*(3*δ) := by
  obtain ⟨I,i,J,w,R,P,A,o,V,g,x⟩ := recover (build (j := j) s q hm l b (by omega)) hm
  have h := s.held A e V (fun t r => (w t,r)) U u z
  simp only [o] at h
  exact (transfer (g.change (fun x y r => U (L x y,r)) (fun _ _ _ => u.unit _)) z).trans
    (add_le_add h (x z))

theorem lists (p : Params) {E : Encoder p.n p.m t} {D : Decoder p.n p.m}
    (a : Exact E D) (s : Screen E D c δ) (q : Simulate D c h δ) (hm : 1 ≤ p.m)
    (e : price d p.ℓ p.m h j + 1 ≤ c) (g : δ+j*(3*δ) ≤ 1/(2:ℝ)^p.b) :
    ManyWorks p d j E D := by
  refine ⟨a.correct,a.uniform,?_⟩
  intro L l f b z W
  change tv (marginalLaw (marginalLaw (fair t) (E z)) W) _ ≤ _
  rw [Machine.marginal_again]
  refine tv_view (E := E) (R := W) z ?_
  intro U u
  exact (list_event s q hm (Budget.protocol l) b e U u z).trans g

end Code

end PolylogExtractors.SplitState

end

/-! ## Choosing one code to pay for all requests -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Many
variable {A C : ℕ} {d : Bool} {p : Params} {t : ℕ}

/-- Increase the single-report threshold constant to cover slack shared among requests. -/
@[expose] def constant (A C : ℕ) := 400 + 4 * 4^A * (2*C)
/-- Number of reports charged per side, t−1 with feedback and ⌊t/2⌋ in a batch. -/
@[expose] def group (d : Bool) (t : ℕ) := if d then t-1 else t/2
/-- Share length remaining after communication, message storage and the per-side report
allowance. -/
@[expose] def deficit (d : Bool) (p : Params) (t : ℕ) :=
  p.n - (p.ℓ + (group d t + 1)*p.m)
/-- Per-request slack obtained by dividing the remaining bits by 2t and rounding down. -/
@[expose] def cut (d : Bool) (p : Params) (t : ℕ) := deficit d p t / (2*t)

/-- Single-report parameters with the allocated slack and an increased accuracy exponent. -/
@[expose] def inner (d : Bool) (p : Params) (t : ℕ) : Params :=
  ⟨p.n,p.m,p.n - (p.m+cut d p t),p.b + scale p.n⟩

theorem low (m : ManyRoom A C d p t) :
    C*t*Spec.v p ≤ deficit d p t := by
  rcases m.2.2.2.2 with a|a
  · exact le_trans (Nat.le_mul_of_pos_right _
      (by have g : 20 ≤ scale p.n := by unfold scale; omega
          exact pow_pos (by omega) _)) a
  have w : deficit d p t ≤ t*p.n := (Nat.sub_le _ _).trans
    (Nat.le_mul_of_pos_left _ m.2.2.1)
  have v := Nat.mul_le_mul_left (C*t*Spec.v p) (Nat.pow_le_pow_left w A)
  exact Nat.le_of_mul_le_mul_right (v.trans a) (pow_pos m.2.2.2.1 _)

variable (b : ManyRoom A (constant A C) d p t)
include b

theorem ample : 400*t ≤ deficit d p t := by
  refine le_trans ?_ (low b)
  exact (Nat.mul_le_mul_right t (Nat.le_add_right 400 _)).trans
    (Nat.le_mul_of_pos_right _ (by have := Spec.twenty p; omega))

theorem info : p.m ≤ p.n ∧ p.ℓ ≤ p.n ∧ p.b ≤ p.n ∧ t ≤ p.n := by
  have g : p.ℓ + (group d t + 1)*p.m < p.n := Nat.sub_pos_iff_lt.mp b.2.2.2.1
  have e := Nat.le_mul_of_pos_left p.m (show 0 < group d t+1 by omega)
  have t₀ := b.2.2.1
  have t₁ : 1 ≤ constant A C * t := Nat.mul_pos (by unfold constant; omega) t₀
  have z := (Nat.le_mul_of_pos_left _ t₁).trans (low b)
  have w := ample b
  have y : deficit d p t ≤ p.n := Nat.sub_le _ _
  unfold Spec.v at z
  omega

theorem halves : 2*t*cut d p t ≤ deficit d p t ∧ deficit d p t ≤ 4*t*cut d p t := by
  have tt := b.2.2.1
  have g := ample b
  have h := Nat.mod_lt (deficit d p t) (show 0 < 2*t by omega)
  have s := Nat.mod_add_div (deficit d p t) (2*t)
  rw [show 4*t = 2*(2*t) by omega,Nat.mul_assoc 2 (2*t)]
  unfold cut
  omega

end Many

end PolylogExtractors.SplitState

end

/-! ## The threshold after dividing the slack among the requests -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Many
variable {A C : ℕ} {d : Bool} {p : Params} {t : ℕ}

variable (b : ManyRoom A (constant A C) d p t)
include b

theorem gap_id : Spec.gap (inner d p t) = cut d p t := by
  have g : p.ℓ + (group d t + 1)*p.m < p.n := Nat.sub_pos_iff_lt.mp b.2.2.2.1
  have e := Nat.le_mul_of_pos_left p.m (show 0 < group d t+1 by omega)
  have h : cut d p t ≤ p.n - (p.ℓ + (group d t + 1)*p.m) := Nat.div_le_self _ _
  unfold Spec.gap inner
  dsimp only
  omega

theorem cut_pos : 1 ≤ cut d p t := by
  have t₀ := b.2.2.1
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*t)).mpr
  have := ample b
  omega

omit b in
theorem cost_le :
    4*t*4^A*(C*Spec.v (inner d p t)) ≤ constant A C*t*Spec.v p := by
  calc
    _ ≤ 4*t*4^A*(C*(2*Spec.v p)) := by
      gcongr
      unfold Spec.v inner
      dsimp
      omega
    _ = 4*4^A*(2*C)*t*Spec.v p := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

theorem scaled : sufficient A p.n (cut d p t) 0 (C*Spec.v (inner d p t)) := by
  have t₀ := b.2.2.1
  have w := cost_le (A := A) (C := C) (d := d) (p := p) (t := t)
  have g := (halves b).2
  refine ⟨cut_pos b,?_⟩
  rcases b.2.2.2.2 with u|u
  · left
    have y := ((Nat.mul_le_mul_right (scale p.n ^ 4) w).trans u).trans g
    have r : 1 ≤ 4^A := Nat.one_le_pow _ _ (by decide)
    rw [Nat.zero_add,← pow_mul]
    have z := Nat.mul_le_mul_right (scale p.n ^ 4)
      (Nat.mul_le_mul_right (C*Spec.v (inner d p t)) (Nat.le_mul_of_pos_right (4*t) r))
    rw [Nat.mul_assoc] at z
    exact Nat.le_of_mul_le_mul_left (z.trans y) (by omega)
  right
  simp only [Nat.zero_add,one_pow,mul_one]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*t*(4*t)^A by positivity)
  calc
    _ = 4*t*4^A*(C*Spec.v (inner d p t))*(t*p.n)^A := by rw [mul_pow,mul_pow]; ring
    _ ≤ deficit d p t * deficit d p t^A := (Nat.mul_le_mul_right _ w).trans u
    _ ≤ (4*t*cut d p t)*(4*t*cut d p t)^A := Nat.mul_le_mul g (Nat.pow_le_pow_left g _)
    _ = _ := by rw [mul_pow]; ring

end Many

end PolylogExtractors.SplitState

end

/-! ## Room for all exchanges including the final test -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Many
variable {A C : ℕ} {d : Bool} {p : Params} {t : ℕ}

variable (b : ManyRoom A (constant A C) d p t)
include b

theorem room : Room A C (inner d p t) := by
  refine ⟨b.1,b.2.1.trans (Nat.le_add_right _ _),?_,?_⟩
  · exact Nat.sub_pos_iff_lt.mp (show 0 < Spec.gap (inner d p t) by
      rw [gap_id b]
      exact cut_pos b)
  change sufficient A p.n (Spec.gap (inner d p t)) 0 _
  rw [gap_id b]
  exact scaled b

theorem budget :
    Code.price d p.ℓ p.m (Spec.h (inner d p t)) t + 1 ≤ (inner d p t).ℓ := by
  have a : group d t ≤ t := by unfold group; split <;> omega
  have h := ample b
  have s := (halves b).1
  have t₀ := b.2.2.1
  have r := Nat.le_mul_of_pos_left (cut d p t) t₀
  have u : 100 * Spec.h (inner d p t) ≤ cut d p t := by
    unfold Spec.h
    rw [gap_id b]
    exact Nat.mul_div_le _ _
  have z : 2*(t*(13*Spec.h (inner d p t))) ≤ t*cut d p t := by
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have w : p.ℓ + (group d t + 1)*p.m + deficit d p t = p.n :=
    Nat.add_sub_of_le (Nat.sub_pos_iff_lt.mp b.2.2.2.1).le
  rw [Nat.mul_assoc] at s
  rw [Nat.add_mul,one_mul] at w
  change p.ℓ + group d t * (p.m+1) + t*(13*Spec.h (inner d p t)) + 1 ≤
    p.n-(p.m+cut d p t)
  rw [Nat.mul_add,mul_one]
  omega

theorem precision :
    let δ := 105*(1/(2:ℝ)^Spec.v (inner d p t))
    δ + (t:ℝ)*(3*δ) ≤ 1/(2:ℝ)^p.b := by
  have n₀ := (info b).2.2.2
  have e : 105*(1+3*t) ≤ 2^(scale p.n + scale p.n) := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_add_right (scale p.n) _))
    unfold scale
    rw [pow_add]
    have := Nat.le_pow_clog (by decide : 1 < 2) (2*p.n)
    have := b.2.2.1
    omega
  have u : Spec.v (inner d p t) = p.b+(scale p.n + scale p.n) := Nat.add_assoc _ _ _
  dsimp only
  rw [u,pow_add]
  field_simp
  have g : (105:ℝ)*(1+3*t) ≤ 2^(scale p.n + scale p.n) := by exact_mod_cast e
  linarith only [g]

end Many

end PolylogExtractors.SplitState

end

/-! ## Computing all code lengths from the five input registers -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Many
variable {A C : ℕ} {d : Bool} {p : Params} {t : ℕ}

theorem grouped {I : Type} {N : I → ℕ} {V : I → ℕ → ℕ} {j : I → ℕ}
    (d : Bool) (e : Small N V j) : Small N V (fun y => group d (j y)) := by
  cases d
  · exact e.div (.const 2)
  exact e.sub (.const 1)

theorem loads (A C : ℕ) (d : Bool) :
    Spec.Loads (fun i : ManyCases A (constant A C) d => inner d i.val.1 i.val.2)
      (fun i => i.val.1.args ++ [i.val.2]) := by
  intro Y f extra
  let p := fun y => (f y).val.1
  let t := fun y => (f y).val.2
  let N := fun y => (p y).n
  let V := fun y => registers ((p y).args ++ [t y] ++ extra y)
  have e := Bounded.self N
  have n : Small N V N := Small.reg 0 (fun _ => rfl) e
  have m : Small N V (fun y => (p y).m) :=
    Small.reg 1 (fun _ => rfl) (e.of_le fun y => (info (f y).property).1)
  have l : Small N V (fun y => (p y).ℓ) :=
    Small.reg 2 (fun _ => rfl) (e.of_le fun y => (info (f y).property).2.1)
  have b : Small N V (fun y => (p y).b) :=
    Small.reg 3 (fun _ => rfl) (e.of_le fun y => (info (f y).property).2.2.1)
  have r : Small N V t :=
    Small.reg 4 (fun _ => rfl) (e.of_le fun y => (info (f y).property).2.2.2)
  have u := n.sub (l.add (((grouped d r).add (.const 1)).mul m))
  have w := u.div ((Small.const 2).mul r)
  exact ⟨n,m,n.sub (m.add w),b.add n.scale⟩

end Many

end PolylogExtractors.SplitState

end

/-! ## A uniform code family for ordered lists with or without feedback -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Many
variable {A C : ℕ} {d : Bool} {p : Params} {t : ℕ}

open JointCells

theorem certified {kit : Kit A} (ha : 1 ≤ A)
    (b : ManyRoom A (constant A (Spec.cost kit)) d p t) :
    ManyWorks p d t (Spec.encoder (t := inner d p t) (kit := kit)
      (room b) ha) (Spec.decoder (t := inner d p t) (kit := kit) (room b) ha) := by
  have w := room b
  have e : (100:ℝ)*(1/2^Spec.v (inner d p t)) ≤ 105*(1/2^Spec.v (inner d p t)) :=
    mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  exact Code.lists p (Spec.exact_tape (t := inner d p t) w ha)
    (Spec.screened (p := inner d p t) w ha)
    (Code.Simulate.weaken (Spec.simulate (p := inner d p t) w ha) e) b.1 (budget b) (precision b)

theorem families (kit : Kit A) (ha : 1 ≤ A) : ManyExplicit A := by
  refine ⟨constant A (Spec.cost kit),by unfold constant; omega,?_⟩
  intro d
  exact Spec.family (kit := kit) (c := 5)
    (p := fun i : ManyCases A (constant A (Spec.cost kit)) d => inner d i.val.1 i.val.2)
    (goal := fun i => ManyWorks i.val.1 d i.val.2)
    ha (fun i => room i.property) (loads _ _ _) (fun _ => rfl)
      (fun i => certified (kit := kit) ha i.property)

end Many

end PolylogExtractors.SplitState

end

/-! ## The one-report and list constructions at the same absolute exponent -/

section

namespace PolylogExtractors.SplitState

theorem manyExplicit {A : ℕ} (a : 1 ≤ A) (j : JointSeed A) : ManyExplicit A := by
  obtain ⟨kit⟩ := JointCells.kit_of j staggered_reads
  exact Many.families kit a

theorem all_programs :
    ∃ A, 1 ≤ A ∧ JointSeed A ∧ OneReport A ∧ ManyExplicit A := by
  obtain ⟨A,a,j⟩ := Headline.seed
  exact ⟨A,a,j,oneReport a j,manyExplicit a j⟩

end PolylogExtractors.SplitState

end
