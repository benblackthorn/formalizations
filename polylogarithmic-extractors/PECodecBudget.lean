module

public import PECodecDouble

public section
noncomputable section

/-! # The three linear read requests in a crossed pair -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Index
open JointCells

structure Valid {A : ℕ} (a : Kit A) (p : Format) (h v : ℕ) : Prop where
  scale_core : scale (p.x+p.q) ≤ v+7
  wide : 16*(v+7) ≤ h
  entropy : 3*h ≤ p.q
  first : 3*h ≤ p.M
  slack : p.M+h ≤ p.x
  short : 2^150*(v+7) ≤ p.d
  long : a.C*(v+7)*readRatio (v+7) (p.x+p.q) ≤ p.r/2
  spare : 16*p.r ≤ h

namespace Valid
variable {A h v : ℕ} {a : Kit A} {p : Format} (b : Valid a p h v)

include b in
theorem scale_q : scale p.q ≤ v+7 := by
  refine le_trans ?_ b.scale_core
  exact Nat.add_le_add_left (Nat.clog_mono_right 2 (Nat.mul_le_mul_left 2
    (Nat.le_add_left p.q p.x))) 20

@[expose] def shortRequest : Comparison.Request :=
  ⟨(⟨p.q,3*h,v+7,by have := b.wide; have := b.entropy; omega,b.entropy,by omega⟩,
    p.r),b.scale_q,by dsimp; have := b.wide; have := b.spare; omega⟩

@[expose] def longRequest (j : ℕ) (l : j ≤ p.M) : LongRequest :=
  ⟨⟨p.x+p.q,j+8*(v+7),v+7,by have := p.head; omega,
    by have := b.slack; have := b.wide; omega,by omega⟩,
    b.scale_core,by dsimp; omega⟩

@[expose] def early (z : Word p.d) (x : Word p.q) : Word p.r :=
  a.early.padded b.shortRequest p.d z x

@[expose] def late (j : ℕ) (l : j ≤ p.M) (z : Word (p.r/2)) (x : Word (p.x+p.q)) : Word j :=
  window j 0 (a.late.padded (b.longRequest j l) (p.r/2) z x)

@[expose] def T : Word p.d → Word p.q → Word p.r := fix p.q b.early

@[expose] def raw (r : Word p.r) :=
  both p.M (b.late (3*h) b.first) (b.late (p.M-3*h) (Nat.sub_le _ _))
    (window (p.r/2 + p.r/2) 0 r)

@[expose] def longRead : Word p.r → Word (p.x+p.q) → Word p.M := fix p.x b.raw

@[expose] def H (r : Word p.r) (x : p.Core) := b.longRead r (Fin.append x.1 x.2)

end Valid
end Index

end PolylogExtractors.SplitState

end

/-! ## The error guarantees supplied by the read families -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Index.Valid
open JointCells Readout
variable {A h v : ℕ} {a : Kit A} {p : Format} (b : Valid a p h v)

theorem early_ok : Strong b.early (3*h) (v+7) :=
  a.early.padded_law (i := b.shortRequest) b.short

theorem T_ok : Strong b.T (3*h) (v+2) := by
  have w := full (l := p.q) (u := v+4) b.early_ok b.entropy le_rfl
  refine ⟨w.1,fun μ hμ => (w.2 μ hμ).trans ?_⟩
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

theorem T_onto (s : Word p.d) : Function.Surjective (b.T s) := by
  have hq : p.r ≤ p.q := by have := b.spare; have := b.entropy; omega
  intro z
  obtain ⟨x,hx⟩ := onto le_rfl hq b.early s z
  exact ⟨_,hx⟩

theorem late_ok (j : ℕ) (l : j ≤ p.M) : Strong (b.late j l) (j+8*(v+7)) (v+7) := by
  have t := a.late.padded_law (i := b.longRequest j l) (d := p.r/2)
    ((Nat.mul_le_mul_left _ (Admit.mono_ratio (b.longRequest j l).val.hk)).trans b.long)
  refine ⟨fun r x y => ?_,prefix_sound t.2 ?_⟩
  · exact (congrArg (window j 0) (t.1 r x y)).trans (Window.add _ _ _ _)
  change j ≤ j+8*(v+7)-8*(v+7)
  omega

theorem head_ok : Strong (b.late (3*h) b.first) (4*h) (v+7) := by
  have t := b.late_ok _ b.first
  exact ⟨t.1,Sound.mono t.2 (by have := b.wide; omega) le_rfl⟩

end Index.Valid

end PolylogExtractors.SplitState

end

/-! ## Retaining unused bits of a split seed -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Index
open Readout

theorem padded_part {n s t j h δ : ℕ} {ε : ℝ}
    {E : Word s → Word n → Word t}
    (g : Sound (fun r x => window j 0 (E r x)) h ε) (he : s ≤ δ) :
    Sound (fun (r : Word δ) x => window j 0 (E (window s 0 r) x)) h ε := by
  exact pad_sound (E := fun r x => window j 0 (E r x)) g he

theorem padded_first {n s j m h u r : ℕ} {A : Word s → Word n → Word j}
    {E : Word s → Word n → Word (m-j)}
    (hj : j ≤ m) (hs : s+s ≤ r) (ha : Strong A h (u+5)) :
    Sound (fun (z : Word r) x => window j 0 (both m A E (window (s+s) 0 z) x)) h
      (1 / (2:ℝ)^(u+3)) :=
  padded_part (E := both m A E) (both_prefix (u := u) hj ha) hs

end Index

end PolylogExtractors.SplitState

end

/-! ## The corrected long map and its short and long guarantees -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Index.Valid
open JointCells Readout
variable {A h v : ℕ} {a : Kit A} {p : Format} (b : Valid a p h v)

theorem raw_ok : Strong b.raw (p.M+h) (v+5) := by
  have g := both_strong (u := v+2) (k := p.M+h) b.first b.head_ok
    (b.late_ok (p.M-3*h) (Nat.sub_le _ _))
    (by have := b.first; omega) (by have := b.wide; have := b.first; omega)
  exact ⟨fun _ => g.1 _,pad_sound g.2 (by omega)⟩

theorem long_ok : Strong b.longRead (p.M+h) (v+2) :=
  full b.raw_ok b.slack (Nat.le_add_right _ _)

theorem long_first :
    Sound (fun r x => window (3*h) 0 (b.longRead r x)) (4*h) (1 / (2:ℝ)^(v+2)) := by
  exact truncated (d := 3*h) (u := v+2) (l := p.x) (a := 4*h) b.raw_ok b.slack
    (Nat.le_add_right p.x p.q) (padded_first (r := p.r) (u := v+2)
      (E := b.late (p.M-3*h) (Nat.sub_le _ _)) b.first (by omega) b.head_ok)

theorem H_add (i : Word p.r) (x y : p.Core) : b.H i (x+y) = b.H i x + b.H i y := by
  show b.longRead i (Fin.append (x.1+y.1) (x.2+y.2)) = _
  rw [Net.plus,b.long_ok.1]
  rfl

theorem H_onto (i : Word p.r) : Function.Surjective (fun x => b.H i (x,0)) := by
  intro z
  obtain ⟨x,hx⟩ := onto (Nat.le_add_right p.x p.q) p.fits b.raw i z
  refine ⟨x,?_⟩
  rw [Function.comp_apply,append_zero] at hx
  exact hx

end Index.Valid

end PolylogExtractors.SplitState

end

/-! ## Combining the field part and the crossed reads -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Salt
open Tower
variable {j : ℕ} {p : Format}

variable (c : p.e = deg j) (G : Kit p)

theorem right (X : p.State) (y : p.Core) (t : Word p.e) :
    whole (p := p) c G X (y,peel (p := p) c G X y t) = t := by
  simp only [whole,atDraw,peel,line,Equiv.apply_symm_apply,restored,Equiv.symm_apply_apply]

theorem left (X : p.State) (y : p.Core) (B : Word p.e) :
    peel (p := p) c G X y (whole (p := p) c G X (y,B)) = B := by
  simp only [peel,whole,atDraw,Equiv.apply_symm_apply]
  exact (congrArg (word c).symm (solved (line (p := p) c X) (line (p := p) c (y,B))
    (triple c (G X.1.2 y.2)))).trans ((word c).symm_apply_apply B)

@[expose] def build {A h v : ℕ} {a : JointCells.Kit A} (b : Index.Valid a p h v)
    (Φ : Check p) : Machine p where
  whole := whole (p := p) c G
  peel := peel (p := p) c G
  right := right c G
  left := left c G
  T := b.T
  H := b.H
  add := b.H_add
  onto := b.H_onto
  check := Φ

end Salt

end PolylogExtractors.SplitState

end

/-! ## Averages over two independent inputs -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

variable {X Y Z : Type} [Fintype X] [Fintype Y]
    {μ : X → ℝ} {ν : Y → ℝ} {k l : ℕ}

@[expose] def mean (μ : X → ℝ) (ν : Y → ℝ) (f : X → Y → ℝ) :=
  ∑ x, ∑ y, μ x * ν y * f x y

namespace Mean
variable {f g : X → Y → ℝ}

theorem swap (μ : X → ℝ) (ν : Y → ℝ) (f : X → Y → ℝ) :
    mean μ ν f = mean ν μ (fun y x => f x y) := by
  rw [mean,mean,sum_comm]
  simp only [mul_comm (μ _)]

theorem outer (μ : X → ℝ) (ν : Y → ℝ) (f : X → Y → ℝ) :
    mean μ ν f = ∑ x, μ x * ∑ y, ν y * f x y := by
  simp only [mean,mul_sum,mul_assoc]

theorem mono (a : Source μ k) (b : Source ν l) (h : ∀ x y, f x y ≤ g x y) :
    mean μ ν f ≤ mean μ ν g :=
  sum_le_sum fun x _ => sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (h x y) (mul_nonneg (a.1 x) (b.1 y))

theorem const (a : Source μ k) (b : Source ν l) (c : ℝ) :
    mean μ ν (fun _ _ => c) = c := by
  simp only [outer,← sum_mul,b.2.1,one_mul,a.2.1]

theorem le (a : Source μ k) (b : Source ν l) {c : ℝ} (h : ∀ x y, f x y ≤ c) :
    mean μ ν f ≤ c :=
  (mono a b h).trans_eq (const a b c)

theorem add (μ : X → ℝ) (ν : Y → ℝ) (f g : X → Y → ℝ) :
    mean μ ν (fun x y => f x y + g x y) = mean μ ν f + mean μ ν g := by
  simp only [mean,mul_add,sum_add_distrib]

theorem sub (μ : X → ℝ) (ν : Y → ℝ) (f g : X → Y → ℝ) :
    mean μ ν (fun x y => f x y - g x y) = mean μ ν f - mean μ ν g := by
  simp only [mean,mul_sub,sum_sub_distrib]

theorem smul (μ : X → ℝ) (ν : Y → ℝ) (c : ℝ) (f : X → Y → ℝ) :
    mean μ ν (fun x y => c * f x y) = c * mean μ ν f := by
  simp only [mean,mul_sum,mul_left_comm c]

theorem congr (μ : X → ℝ) (ν : Y → ℝ) (h : ∀ x y, f x y = g x y) :
    mean μ ν f = mean μ ν g := congrArg (mean μ ν) (funext fun x => funext (h x))

theorem move [Fintype Z] (μ : X → ℝ) (ν : Y → ℝ) (U : X → Z) (f : Z → Y → ℝ) :
    mean μ ν (fun x y => f (U x) y) = mean (marginalLaw μ U) ν f := by
  rw [outer,outer]
  exact Compression.moved μ U (fun z => ∑ y, ν y * f z y)

theorem pull [Fintype Z] (μ : X → ℝ) (ν : Y → ℝ) (f : X → Y → Z → ℝ) :
    mean μ ν (fun x y => avg (f x y)) = avg fun z => mean μ ν (fun x y => f x y z) := by
  simp only [mean,← Avg.cmul,Avg.sum]

theorem fin [Fintype Z] (μ : X → ℝ) (ν : Y → ℝ) (f : Z → X → Y → ℝ) :
    mean μ ν (fun x y => ∑ z, f z x y) = ∑ z, mean μ ν (f z) := by
  simp only [mean,mul_sum]
  rw [sum_comm_cycle]

end Mean

end PolylogExtractors.SplitState

end

/-! ## Rectangular transcripts with a separate budget on each side -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

variable {X Y T U : Type} [Fintype X] [Fintype Y]
  {a b c d : ℕ} {H : X → Y → T}

@[expose] def names (f : X → T) := univ.image f

omit [Fintype Y] in
theorem named {f : X → T} {z : T} : z ∈ names f ↔ ∃ x, f x = z := by
  simp [names]

structure Budget (H : X → Y → T) (a b : ℕ) : Prop where
  cross : ∀ x y u v, H x y = H u v → H x v = H x y
  first : ∀ y, (names fun x => H x y).card ≤ 2^a
  last : ∀ x, (names (H x)).card ≤ 2^b

namespace Budget

theorem turn (L : Budget H a b) : Budget (fun y x => H x y) b a :=
  ⟨fun y x v u e => (L.cross u v x y e.symm).trans e.symm,L.last,L.first⟩

theorem relax (L : Budget H a b) (ha : a ≤ c) (hb : b ≤ d) : Budget H c d :=
  ⟨L.cross,fun y => (L.first y).trans (Nat.pow_le_pow_right (by decide) ha),
    fun x => (L.last x).trans (Nat.pow_le_pow_right (by decide) hb)⟩

omit [Fintype Y] in
theorem count (f : X → T) (g : T → X → U)
    (u : (names f).card ≤ 2^a) (v : ∀ z, (names (g z)).card ≤ 2^b) :
    (names (fun x => (f x,g (f x) x))).card ≤ 2^(a+b) := by
  let full := fun t => (names (g t)).image fun r => (t,r)
  have le : names (fun x => (f x,g (f x) x)) ⊆ (names f).biUnion full := by
    intro z hz
    obtain ⟨x,rfl⟩ := named.mp hz
    exact mem_biUnion.mpr ⟨f x,named.mpr ⟨x,rfl⟩,
      mem_image.mpr ⟨_,named.mpr ⟨x,rfl⟩,rfl⟩⟩
  refine (card_le_card le).trans (card_biUnion_le.trans ?_)
  rw [pow_add]
  exact (sum_le_sum fun t _ => card_image_le.trans (v t)).trans
    (by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ u)

theorem thenRead (L : Budget H a b) {g : T → X → Y → U}
    (V : ∀ t, Budget (g t) c d) :
    Budget (fun x y => (H x y,g (H x y) x y)) (a+c) (b+d) := by
  refine ⟨?_,fun y => count _ (fun t x => g t x y) (L.first y) (fun t => (V t).first y),
    fun x => count _ (fun t => g t x) (L.last x) (fun t => (V t).last x)⟩
  intro x y u v e
  obtain ⟨h,k⟩ := Prod.mk.inj e
  rw [L.cross x y u v h]
  rw [← h] at k
  exact Prod.ext rfl ((V _).cross x y u v k)

end Budget

end PolylogExtractors.SplitState

end
