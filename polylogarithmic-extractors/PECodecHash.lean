module

public import PECodecSpecBounds

public section
noncomputable section

/-! # Room in each block after the auxiliary message bits -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Spec
open JointCells
variable {A : ℕ} {kit : Kit A} {p : Params} (w : Room A (cost kit) p)
include w

theorem space :
    m p + a p + 70*h p ≤ x p ∧ x p + q p + e p = p.n := by
  have b := enough w
  have t := (field p).2
  have c := w.2.2.1
  have u : 1 ≤ a p := by have := dpos p; unfold a; omega
  unfold x q m
  unfold h gap at *
  omega

theorem payload : m p ≤ p.n ∧ q p ≤ p.n ∧ 16*(v p+7) ≤ h p := by
  obtain ⟨u,b⟩ := space w
  have t := enough w
  unfold a d at t
  omega

@[expose] def format (w : Room A (cost kit) p) : Format where
  x := x p
  q := q p
  e := e p
  d := d p
  r := r kit p
  m := m p
  a := a p
  head := by have := (space w).1; have := w.1; unfold m at *; omega
  fits := (Nat.le_add_right _ _).trans (space w).1
  seed := by have := (field p).1; unfold a at *; omega

theorem ambient : p.n = (format w).n := (space w).2.symm

theorem valid (ha : 1 ≤ A) : Index.Valid kit (format w) (h p) (v p) := by
  have l : x p + q p ≤ p.n := by have := (space w).2; omega
  have sc : scale (x p+q p) ≤ scale p.n :=
    Nat.add_le_add_left (Nat.clog_mono_right 2 (Nat.mul_le_mul_left 2 l)) 20
  refine ⟨?_,(payload w).2.2,?_,?_,?_,le_rfl,?_,index w ha⟩
  · exact sc.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  · change 3*h p ≤ q p
    unfold q
    omega
  · change 3*h p ≤ m p+a p
    unfold m
    omega
  · change m p+a p+h p ≤ x p
    have := (space w).1
    omega
  · change kit.C*(v p+7)*readRatio (v p+7) (x p+q p) ≤ r kit p / 2
    rw [r,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact Nat.mul_le_mul_left _ (Admit.mono_ratio l)

end Spec

end PolylogExtractors.SplitState

end

/-! ## The field size and the two calls to the same pair program -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

theorem Salt.build_check {p : Format} {j A h v : ℕ} {a : JointCells.Kit A}
    (c : p.e = Tower.deg j) (G : Salt.Kit p) (b : Index.Valid a p h v) (Φ : Salt.Check p)
    (x y : Word p.m) : (Salt.build c G b Φ).check x y = Φ x y := rfl

namespace Spec
open JointCells
variable {A : ℕ} {kit : Kit A} {p : Params} (w : Room A (cost kit) p)
include w

theorem salt_room : Salt.Room (format w) (j p) (h p) := by
  have b := enough w
  obtain ⟨u,t⟩ := field p
  have ap : 8 ≤ a p := by have := dpos p; unfold a; omega
  refine ⟨?_,?_,?_⟩
  · change 2*e p+2 ≤ 15*a p
    omega
  · change 2*e p+1+16*a p ≤ 2*h p
    omega
  change (2*(x p:ℝ)+3)/2^e p ≤ 1/(2:ℝ)^a p
  have g : 2*x p+3 ≤ 2^a p := by
    have n := (space w).2
    have z := w.2.2.1
    have i : 2 + Nat.clog 2 (2*p.n) ≤ a p := by unfold a d v scale; omega
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) i)
    rw [pow_add]
    have := Nat.le_pow_clog (by decide : 1 < 2) (2*p.n)
    omega
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right (show 2*(x p:ℝ)+3 ≤ 2^a p by exact_mod_cast g)
    (by positivity)).trans (by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega))

@[expose] def padded (w : Room A (cost kit) p) {l : ℕ} (u v : Word l) : Word
    ((format w).e+((format w).e+(format w).e)) :=
  kit.G (seed w) (window (p.n+p.n) 0 (Fin.append (window p.n 0 u) (window p.n 0 v)))

theorem pair {l : ℕ} (hl : l ≤ p.n) :
    Exposed.Pair (padded w (l := l)) (h p) (16*(format w).a) :=
  Exposed.pair_pad (seed w).val (n := p.n) rfl (kit.law _) le_rfl hl

@[expose] def check (w : Room A (cost kit) p) (u v : Word (format w).m) :=
  window (format w).a 0 (padded w u v)

@[expose] def box (w : Room A (cost kit) p) (ha : 1 ≤ A) :
    Machine (format w) := Salt.build (j := j p) rfl (padded w) (valid w ha) (check w)

theorem salt_law (ha : 1 ≤ A) :
    KeyLaw (p := format w) (box w ha).key (h p) :=
  Salt.machine_security (j := j p) (p := format w) (G := padded w
    (l := (format w).q)) (valid w ha) rfl (salt_room w)
    (pair w (payload w).2.1) (check w)

theorem check_law (ha : 1 ≤ A) : (box w ha).CheckLaw (h p) := by
  have c (x y : Word (format w).m) : (box w ha).check x y = check w x y := by
    exact Salt.build_check (p := format w) (j := j p) (Eq.refl (e p))
      (padded w) (valid w ha) (check w) x y
  refine Machine.check_ok (B := box w ha) (F := padded w (l := (format w).m))
    (pair w (payload w).1).right ?_ ?_ ?_
  · change 1 ≤ a p
    have := dpos p
    unfold a
    omega
  · change a p ≤ e p+(e p+e p)
    have := (field p).1
    omega
  intro x y
  rw [c,check]

end Spec

end PolylogExtractors.SplitState

end

/-! ## Space for the message and for the comparison transcripts -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

structure Primed (B : Machine p) (h v c : ℕ) : Prop where
  regular : B.Regular
  clean : B.Clean h v
  key : KeyLaw (p := p) B.key h
  check : B.CheckLaw h
  depth : 1000*p.a ≤ h
  prec : p.d+p.d+5+v ≤ p.a
  narrow : p.e ≤ 6*(p.a+1)
  spare : 16*p.r ≤ h
  long : p.M+70*h ≤ p.x
  room : c+24*h ≤ p.q

namespace Primed
variable {c : ℕ} (z : B.Primed h v c)
include z

theorem fine : v ≤ p.a := by have := z.prec; omega
theorem deep : 3*p.a ≤ h := by have := z.depth; omega
theorem level : 16*(v+3) ≤ h := by have := z.depth; have := z.prec; omega

theorem ready : Views z.regular (c+20*h) (2*(1/(2:ℝ)^v) + 2*(1/(2:ℝ)^p.a)) := by
  have := z.depth
  have := z.long
  have := z.room
  intro T _ H F L W x
  exact z.clean.views (c := c+20*h) z.regular (by omega) (by omega) L W x

end Primed
end Machine

namespace Spec
open JointCells

theorem primed {A : ℕ} {kit : Kit A} {p : Params} (w : Room A (cost kit) p) (ha : 1 ≤ A) :
    (box w ha).Primed (h p) (v p) p.ℓ := by
  have V := valid w ha
  have i := V.spare
  have e := V.entropy
  have r : (box w ha).Regular := ⟨by have := V.wide; omega, by omega, V.T_ok.1, V.T_onto⟩
  exact ⟨r,Machine.clean_of_valid V rfl rfl,salt_law w ha,check_law w ha,
    enough w,by change d p + d p + 5 + v p ≤ a p; unfold a d; omega,
    (field p).2,i,(space w).1,le_rfl⟩

end Spec

end PolylogExtractors.SplitState

end

/-! ## An arbitrary pair of independent high-entropy blocks almost always rejects -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

variable {c : ℕ}

@[expose] def success (B : Machine p) (i j : p.State) :=
  B.pass (B.answerAt (B.key i j) i j) (B.answerAt (B.key i j) j i)

theorem success_le (B : Machine p) (i j : p.State) : B.success i j ≤ 1 := B.pass_le _ _
theorem success_nonneg (B : Machine p) (i j : p.State) : 0 ≤ B.success i j := B.pass_nonneg _ _

namespace Primed
variable (z : B.Primed h v c)
include z

theorem price : (2:ℝ)^p.d * (1/(2:ℝ)^p.a) ≤ 1/(2:ℝ)^v := by
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by have := z.prec; omega)

theorem reject
    (a : Source μ 0) (b : Source ν 0)
    (x : entropy (p := p) μ (6*h)) (y : entropy (p := p) ν (6*h)) :
    mean μ ν B.success ≤ 20*(1/(2:ℝ)^v) := by
  have e : p.r+p.a ≤ 3*h := by have := z.spare; have := z.depth; omega
  have left := Reject.alarm_sum B z.clean z.key a b x y e
  have f : KeyLaw (p := p) (fun i j => B.key j i) h := ⟨z.key.left,z.key.right⟩
  have right := Reject.alarm_sum B z.clean f b a y x e
  rw [Mean.swap] at right
  have t := add_le_add (add_le_add left right) (Reject.residue_sum B a b z.check z.deep)
  rw [← Mean.add,← Mean.add] at t
  refine (Mean.mono a b (fun i j => Reject.pay B μ ν h (B.key i j) i j)).trans (t.trans ?_)
  linarith only [z.price,Vary.cheaper (a := v) (b := h) (by have := z.level; omega)]

end Primed
end Machine

end PolylogExtractors.SplitState

end

/-! ## Pairwise sampling in a random table -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

variable {n m a b ℓ : ℕ}

variable {I G : Type} [Fintype I] [Fintype G] [AddCommGroup G]

/-- Resampling one coordinate independently is measure preserving. -/
theorem resample (i : I) (f : (I → G) → ℝ) :
    avg f = avg fun w : I → G => avg fun z => f (Function.update w i z) := by
  let δ := fun z : G => Function.update (0 : I → G) i z
  have eq (z : G) (w : I → G) :
      (Equiv.addRight (δ z)) w = Function.update w i (w i + z) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [δ]
    · simp [δ, h]
  calc
    _ = avg (fun _ : G => avg f) := (Avg.const _).symm
    _ = avg (fun z : G => avg fun w => f ((Equiv.addRight (δ z)) w)) :=
      Avg.cong fun z => (Avg.reindex (Equiv.addRight (δ z)) f).symm
    _ = _ := by
      rw [Avg.interchange]
      apply Avg.cong
      intro w
      simp only [eq]
      exact Avg.reindex (Equiv.addLeft (w i)) (fun z => f (Function.update w i z))

theorem eval_one (i : I) (f : G → ℝ) :
    avg (fun w : I → G => f (w i)) = avg f := by
  rw [resample i]
  simp only [Function.update_self, Avg.const]

theorem eval_two {i j : I} (h : i ≠ j) (f : G → G → ℝ) :
    avg (fun w : I → G => f (w i) (w j)) = avg (fun x => avg (f x)) := by
  rw [resample j]
  simp only [Function.update_self, Function.update_of_ne h]
  exact eval_one i (fun x => avg (f x))

/-- A fixed set captures its fraction of the messages. -/
theorem avg_hit (A : Finset (Word m)) :
    avg (fun z => if z ∈ A then (1:ℝ) else 0) = (A.card : ℝ) / 2^m := by
  rw [avg, TV.card, Nat.cast_pow, Nat.cast_ofNat, ← sum_filter]
  simp

theorem collision (i j : I) :
    avg (fun w : I → Word m => if w i = w j then (1:ℝ) else 0) ≤
      (if i = j then 1 else 0) + 1 / 2^m := by
  by_cases h : i = j
  · subst j
    simp only [↓reduceIte, Avg.const]
    exact le_add_of_nonneg_right (by positivity)
  rw [eval_two h (fun x y : Word m => if x = y then 1 else 0), ite_eq_right h, zero_add]
  apply le_of_eq
  calc
    _ = avg (fun _ : Word m => (1:ℝ) / 2^m) := by
      apply Avg.cong
      intro x
      simpa [eq_comm] using avg_hit ({x} : Finset (Word m))
    _ = _ := Avg.const _

end PolylogExtractors.SplitState

end

/-! ## A short label for testing a list of unlikely values -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Bucket
variable {X : Type} [Fintype X] {μ : X → ℝ} {m k z : ℕ} {P : X → Word m}

abbrev Key (m z : ℕ) := Word m → Word z

@[expose] def token (μ : X → ℝ) (P : X → Word m) (g : Key m z) (x : X) :=
  if x ∈ Heavy.rest μ P z then some (g (P x)) else none

@[expose] def hit (μ : X → ℝ) (P : X → Word m) (g : Key m z) (V : Finset (Word m))
    (x : X) : ℝ :=
  if token μ P g x ∈ V.image (some ∘ g) then 1 else 0

theorem signal (μ : X → ℝ) (P : X → Word m) (g : Key m z) (V : Finset (Word m)) :
    unitTest (hit μ P g V) := by
  intro x
  rw [hit]
  split <;> norm_num

theorem found (μ : X → ℝ) (P : X → Word m) (g : Key m z) {V : Finset (Word m)}
    {x : X} (a : x ∈ Heavy.rest μ P z) (b : P x ∈ V) : hit μ P g V x = 1 := by
  rw [hit,token,ite_eq_left a]
  exact ite_eq_left (mem_image.mpr ⟨_,b,rfl⟩)

theorem one (μ : X → ℝ) (P : X → Word m) (g : Key m z) (V : Finset (Word m)) (x : X) :
    hit μ P g V x ≤ ∑ u ∈ V, if x ∈ Heavy.rest μ P z then
      (if g (P x) = g u then (1:ℝ) else 0) else 0 := by
  have h (u : Word m) (_ : u ∈ V) : (0:ℝ) ≤
      if x ∈ Heavy.rest μ P z then (if g (P x) = g u then (1:ℝ) else 0) else 0 :=
    by split_ifs <;> norm_num
  rw [hit]
  split
  · next e =>
    obtain ⟨u,hu,e⟩ := mem_image.mp e
    rw [Function.comp_apply,token] at e
    split at e
    · next j =>
      refine le_trans ?_ (single_le_sum h hu)
      rw [ite_eq_left j,ite_eq_left (Option.some.inj e).symm]
    contradiction
  exact sum_nonneg h

end Bucket

end PolylogExtractors.SplitState

end
