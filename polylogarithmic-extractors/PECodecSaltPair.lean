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

/-- Width and entropy conditions supporting the index hash and both response hashes. -/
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

/-- Request r index bits from a q-bit block with min-entropy 3h. -/
@[expose] def shortRequest : Comparison.Request :=
  ⟨(⟨p.q,3*h,v+7,by have := b.wide; have := b.entropy; omega,b.entropy,by omega⟩,
    p.r),b.scale_q,by dsimp; have := b.wide; have := b.spare; omega⟩

/-- Hash parameters for j response bits with 8(v+7) bits of entropy slack. -/
@[expose] def longRequest (j : ℕ) (l : j ≤ p.M) : LongRequest :=
  ⟨⟨p.x+p.q,j+8*(v+7),v+7,by have := p.head; omega,
    by have := b.slack; have := b.wide; omega,by omega⟩,
    b.scale_core,by dsimp; omega⟩

/-- Extract an r-bit index from the local block using the d-bit seed. -/
@[expose] def early (z : Word p.d) (x : Word p.q) : Word p.r :=
  a.early.padded b.shortRequest p.d z x

/-- Read j response bits from the core using half the index as seed. -/
@[expose] def late (j : ℕ) (l : j ≤ p.M) (z : Word (p.r/2)) (x : Word (p.x+p.q)) : Word j :=
  window j 0 (a.late.padded (b.longRequest j l) (p.r/2) z x)

/-- Repair the block hash so every seed yields a surjective index map. -/
@[expose] def T : Word p.d → Word p.q → Word p.r := fix p.q b.early

/-- Read a 3h-bit prefix and the remaining response bits using separate index halves. -/
@[expose] def raw (r : Word p.r) :=
  both p.M (b.late (3*h) b.first) (b.late (p.M-3*h) (Nat.sub_le _ _))
    (window (p.r/2 + p.r/2) 0 r)

/-- Repair the combined hash to be onto when only the first block varies. -/
@[expose] def longRead : Word p.r → Word (p.x+p.q) → Word p.M := fix p.x b.raw

/-- Apply the repaired response map to the concatenated core blocks. -/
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

/-- Combine an invertible field pad calculation with crossed hashes and a prescribed tag check. -/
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

/-- Sum a function against product weights μ(x)ν(y). -/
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

/-- Finite set of distinct values attained by f. -/
@[expose] def names (f : X → T) := univ.image f

omit [Fintype Y] in
theorem named {f : X → T} {z : T} : z ∈ names f ↔ ∃ x, f x = z := by
  simp [names]

/-- Rectangular transcript fibers with at most 2^a labels per column and 2^b per row. -/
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

/-! # Exchanging local labels and relabelling a transcript -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

variable {X Y T U : Type} [Fintype X] [Fintype Y]
  {a b c d : ℕ} {H : X → Y → T}

namespace Budget
omit [Fintype Y] in
theorem names_comp (f : X → T) (g : T → U) :
    (names (fun x => g (f x))).card ≤ (names f).card := by
  refine le_trans (card_le_card ?_) (card_image_le (s := names f) (f := g))
  intro z hz
  obtain ⟨x,rfl⟩ := named.mp hz
  exact mem_image.mpr ⟨_,named.mpr ⟨x,rfl⟩,rfl⟩

omit [Fintype Y] in
theorem singleton (t : T) : (names (fun _ : X => t)).card ≤ 2^0 := by
  rw [pow_zero]
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨_,rfl⟩ := named.mp hx
  obtain ⟨_,rfl⟩ := named.mp hy
  rfl

theorem relabel (L : Budget H a b) {g : T → U} (e : Function.Injective g) :
    Budget (fun x y => g (H x y)) a b :=
  ⟨fun x y u v h => congrArg g (L.cross x y u v (e h)),
    fun y => (names_comp _ _).trans (L.first y),
    fun x => (names_comp _ _).trans (L.last x)⟩

theorem left {f : X → T} (e : (names f).card ≤ 2^a) :
    Budget (fun x (_ : Y) => f x) a 0 :=
  ⟨fun _ _ _ _ _ => rfl,fun _ => e,fun _ => singleton _⟩

theorem right {g : Y → T} (e : (names g).card ≤ 2^b) :
    Budget (fun (_ : X) y => g y) 0 b := (left e).turn

theorem exchange {f : X → T} {g : Y → U} (e : (names f).card ≤ 2^a)
    (h : (names g).card ≤ 2^b) : Budget (fun x y => (f x,g y)) a b :=
  ⟨fun _ _ _ _ l => Prod.ext rfl (Prod.mk.inj l).2.symm,
    fun y => (names_comp f (fun t => (t,g y))).trans e,
    fun x => (names_comp g (fun t => (f x,t))).trans h⟩

omit [Fintype Y] in
theorem labels [Fintype T] (f : X → T) (h : Fintype.card T ≤ 2^a) :
    (names f).card ≤ 2^a := (card_le_univ _).trans h

theorem local_words (f : X → Word a) (g : Y → Word b) :
    Budget (fun x y => (f x,g y)) a b :=
  exchange (labels f (TV.card _).le) (labels g (TV.card _).le)

end Budget

end PolylogExtractors.SplitState

end

/-! ## Integration over the rectangles of a transcript -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

open Boxes
namespace Budget
variable {X Y T : Type} [Fintype X] [Fintype Y] [Fintype T]
  {a b k l : ℕ} {μ : X → ℝ} {ν : Y → ℝ} {H : X → Y → T}

/-- First inputs compatible with transcript t for some second input. -/
@[expose] def fibre (H : X → Y → T) (t : T) := univ.filter fun x => ∃ y, H x y = t
/-- Both coordinate projections of the fiber over transcript t. -/
@[expose] def row (H : X → Y → T) (t : T) := (fibre H t,fibre (fun y x => H x y) t)

omit [Fintype T] in
theorem mem (L : Budget H a b) (x : X) (y : Y) (t : T) :
    x ∈ (row H t).1 ∧ y ∈ (row H t).2 ↔ H x y = t := by
  constructor
  · rintro ⟨u,v⟩
    obtain ⟨z,e⟩ := (mem_filter.mp u).2
    obtain ⟨w,g⟩ := (mem_filter.mp v).2
    exact (L.cross _ _ _ _ (e.trans g.symm)).trans e
  exact fun h => ⟨mem_filter.mpr ⟨mem_univ _,y,h⟩,mem_filter.mpr ⟨mem_univ _,x,h⟩⟩

theorem integrate (L : Budget H a b) (μ : X → ℝ) (ν : Y → ℝ) (f : X → Y → ℝ) :
    mean μ ν f = ∑ t, onBox μ ν (row H t) f := by
  have e (t : T) :
      onBox μ ν (row H t) f = ∑ x, ∑ y, if H x y = t then μ x * ν y * f x y else 0 := by
    rw [Replace.integral,← sum_product']
    have u : (row H t).1 ×ˢ (row H t).2 =
        (univ ×ˢ univ).filter fun z => H z.1 z.2 = t := by
      ext z
      rw [mem_product,L.mem,mem_filter,mem_product]
      simp
    rw [u,sum_filter]
  simp_rw [e]
  rw [← sum_comm_cycle]
  simp [mean]

theorem total (L : Budget H a b) (u : Source μ k) (v : Source ν l) :
    ∑ t, wt μ (row H t).1 * wt ν (row H t).2 = 1 := by
  simp only [← side_product,Prod.mk.eta,boxMass]
  exact (L.integrate μ ν (fun _ _ => 1)).symm.trans (Mean.const u v 1)

end Budget

end PolylogExtractors.SplitState

end

/-! ## Two bounds on the masses of transcript sides -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

open Boxes
namespace Budget
variable {X Y T : Type} [Fintype X] [Fintype Y] [Fintype T]
  {a b k l : ℕ} {μ : X → ℝ} {ν : Y → ℝ} {H : X → Y → T}

theorem charges (L : Budget H a b) (v : Source ν l) :
    ∑ t, wt ν (row H t).2 ≤ (2:ℝ)^a := by
  have c (y : Y) : ∑ t, (if ∃ x, H x y = t then ν y else 0) ≤ (2:ℝ)^a * ν y := by
    have g : univ.filter (fun t => ∃ x, H x y = t) = names (fun x => H x y) := by
      ext
      simp [named]
    rw [← sum_filter,g,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast L.first y) (v.1 y)
  simp only [row,fibre,wt,sum_filter]
  rw [sum_comm]
  refine (sum_le_sum fun y _ => c y).trans ?_
  rw [← mul_sum,v.2.1,mul_one]

omit [Fintype T] in
theorem paid {f : X → Y → ℝ} (u : Source μ k) (v : Source ν l) (s : Finset X) (t : Finset Y) :
    onBox μ ν (s,t) f =
    wt μ s * wt ν t * mean (Boxes.cond μ s) (Boxes.cond ν t) f := by
  rw [mean,restrict_box]
  by_cases e : wt μ s * wt ν t = 0
  · rw [e,zero_mul]
    apply sum_eq_zero
    intro x hx
    apply sum_eq_zero
    intro y hy
    have h : μ x * ν y ≤ wt μ s * wt ν t :=
      mul_le_mul (single_le_sum (fun i _ => u.1 i) hx)
        (single_le_sum (fun i _ => v.1 i) hy) (v.1 y) (nn u.1 _)
    rw [le_antisymm (h.trans_eq e) (mul_nonneg (u.1 _) (v.1 _)),zero_mul]
  exact (mul_div_cancel₀ _ e).symm

theorem disintegrate (L : Budget H a b) (u : Source μ k) (v : Source ν l) (f : X → Y → ℝ) :
    mean μ ν f = ∑ t,
      wt μ (row H t).1 * wt ν (row H t).2 *
      mean (Boxes.cond μ (row H t).1) (Boxes.cond ν (row H t).2) f := by
  rw [L.integrate]
  exact sum_congr rfl fun t _ => paid u v _ _

end Budget

end PolylogExtractors.SplitState

end

/-! ## Paying for small sides only on leaves with small mass -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

open Boxes
namespace Budget
variable {X Y T : Type} [Fintype X] [Fintype Y] [Fintype T]
  {a b k l : ℕ} {μ : X → ℝ} {ν : Y → ℝ} {H : X → Y → T}

private theorem bill {w z α β δ u : ℝ} (hw : 0 ≤ w) (hz : 0 ≤ z)
    (ha : 0 < α) (hb : 0 < β) (hd : 0 ≤ δ)
    (small : 0 < w → 0 < z → u ≤ 1) (good : α ≤ w → β ≤ z → u ≤ δ) :
    w*z*u ≤ w*z*δ + α*z + β*w := by
  have h := mul_nonneg hw hz
  have e := mul_nonneg h hd
  have r := mul_nonneg ha.le hz
  have s := mul_nonneg hb.le hw
  rcases hw.eq_or_lt with h₁|h₁
  · rw [← h₁,zero_mul,zero_mul,zero_mul,mul_zero,add_zero,zero_add]
    exact r
  rcases hz.eq_or_lt with h₂|h₂
  · rw [← h₂,mul_zero,zero_mul,zero_mul,mul_zero,add_zero,zero_add]
    exact s
  have h₃ := mul_le_of_le_one_right h (small h₁ h₂)
  rcases le_total α w with x|x
  · rcases le_total β z with y|y
    · exact (mul_le_mul_of_nonneg_left (good x y) h).trans
        ((le_add_of_nonneg_right r).trans (le_add_of_nonneg_right s))
    exact h₃.trans (((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right y hw)).trans
      (le_add_of_nonneg_left (add_nonneg e r)))
  exact h₃.trans ((mul_le_mul_of_nonneg_right x hz).trans
    ((le_add_of_nonneg_left e).trans (le_add_of_nonneg_right s)))

theorem bound (L : Budget H a b) (u : Source μ k) (v : Source ν l) (r : ℕ)
    {f : X → Y → ℝ} {δ : ℝ} (hd : 0 ≤ δ) (hf : ∀ x y, f x y ≤ 1)
    (good : ∀ t, 1 / (2:ℝ)^(a+r) ≤ wt μ (row H t).1 →
      1 / (2:ℝ)^(b+r) ≤ wt ν (row H t).2 →
      mean (Boxes.cond μ (row H t).1) (Boxes.cond ν (row H t).2) f ≤ δ) :
    mean μ ν f ≤ δ + 2 * (1/(2:ℝ)^r) := by
  rw [L.disintegrate u v]
  refine (sum_le_sum fun t _ =>
    bill (nn u.1 _) (nn v.1 _) (by positivity : 0 < 1 / (2:ℝ)^(a+r))
      (by positivity : 0 < 1 / (2:ℝ)^(b+r)) hd
      (fun x y => Mean.le (is_source u.1 x) (is_source v.1 y) hf) (good t)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,L.total u v,one_mul,← mul_sum,← mul_sum]
  refine (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (L.charges v) (by positivity)))
    (mul_le_mul_of_nonneg_left (L.turn.charges u) (by positivity))).trans ?_
  rw [pow_add,pow_add]
  field_simp
  exact le_of_eq (by ring)

end Budget

end PolylogExtractors.SplitState

end

/-! ## Entropy retained by any function of one side -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

open Boxes
namespace Budget
variable {X Y T : Type} [Fintype X] [Fintype Y]
  {a b k l s : ℕ} {μ : X → ℝ} {ν : Y → ℝ} {H : X → Y → T}

omit [Fintype Y] [Fintype X] in
theorem positive {S : Finset X} (b : 1 / (2:ℝ)^s ≤ wt μ S) : 0 < wt μ S :=
  lt_of_lt_of_le (by positivity) b

omit [Fintype Y] in
theorem loss {m : ℕ} {U : X → Word m} (u : Source μ 0)
    (h : Source (marginalLaw μ U) k) {S : Finset X}
    (p : 1 / (2:ℝ)^s ≤ wt μ S) (e : l+s ≤ k) :
    Source (marginalLaw (Boxes.cond μ S) U) l :=
  Folded.label_source u p (fun _ _ => h.2.2 _) (by omega)

end Budget
end PolylogExtractors.SplitState

end

/-! ## Agreement on a positive transcript -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
open Boxes
namespace Budget
variable {X Y T : Type} [Fintype X] [Fintype Y]
  {a b k l s : ℕ} {μ : X → ℝ} {ν : Y → ℝ} {H : X → Y → T}

theorem on_leaf (L : Budget H a b) (μ : X → ℝ) (ν : Y → ℝ) (t : T)
    {f g : X → Y → ℝ} (e : ∀ x y, H x y = t → f x y = g x y) :
    mean (Boxes.cond μ (row H t).1) (Boxes.cond ν (row H t).2) f =
      mean (Boxes.cond μ (row H t).1) (Boxes.cond ν (row H t).2) g := by
  rw [mean,mean,restrict_box,restrict_box]
  apply congrArg (· / (wt μ (row H t).1 * wt ν (row H t).2))
  unfold onBox
  exact sum_congr rfl fun x hx => sum_congr rfl fun y hy =>
    congrArg (μ x * ν y * ·) (e x y ((L.mem _ _ _).mp ⟨hx,hy⟩))

end Budget

end PolylogExtractors.SplitState

end

/-! ## One-sided tests retaining a changed evaluation -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Exposed
variable {p : Seed} {G : Word p.n → Word p.d} {μ ν : Word p.n → ℝ}
  (hg : p.joint G) (a : Source μ p.k) (b : Source ν p.k)

theorem constant (s P t : ℕ) : ProductTest (X := Word p.n) (Y := Word p.n)
    (fun _ _ => 1) s P t :=
  ⟨0,Nat.zero_le _,fun _ _ _ => 1,fun i => Fin.elim0 i,fun _ _ => by simp⟩

include hg a b

theorem fair_test (l : Word p.n → Prop) (T : Word p.n → Word p.d → ℝ)
    (ht : ∀ y z, 0 ≤ T y z ∧ T y z ≤ 1) :
    mean μ ν (fun x y => if l x then T y (G (x+y)) - avg (T y) else 0) ≤ 1/(2:ℝ)^p.a := by
  let w (x : Word p.n) : ℝ := if l x then 1 else 0
  have hw : Weight w := fun x => by unfold w; split <;> norm_num
  let f : Changes p.n 0 := fun _ => id
  have d (x y) : distinct f f x y := fun i => Fin.elim0 i
  have t : TV.score μ ν
      (fun x y => (if distinct f f x y then 1 else 0) * w x)
      (fun x y => (y,other G f f x y)) (fun x y => G (x+y))
      (fun u z => T u.1 z) ≤ 1/(2:ℝ)^p.a :=
    (TV.bounded (fun u z => ht u.1 z)).trans
      (hg μ ν a b 0 (Nat.zero_le _) f f _ w (constant (p := p) _ _ _) hw).1
  simpa only [mean,TV.score,ite_eq_left (d _ _),one_mul,w,mul_ite,ite_mul,mul_one,
    mul_zero,zero_mul] using t

theorem changed_test (hr : 1 ≤ p.R) (L R : Word p.n → Word p.n)
    (T : Word p.n → Word p.d → Word p.d → ℝ)
    (ht : ∀ y u z, 0 ≤ T y u z ∧ T y u z ≤ 1) :
    mean μ ν (fun x y => if L x + R y ≠ x+y then
      T y (G (L x + R y)) (G (x+y)) - avg (T y (G (L x + R y))) else 0) ≤ 1/(2:ℝ)^p.a := by
  let f : Changes p.n 1 := fun _ => L
  let g : Changes p.n 1 := fun _ => R
  have d (x y) : distinct f g x y ↔ L x + R y ≠ x+y := ⟨fun h => h 0,fun h _ => h⟩
  have hw : Weight (fun _ : Word p.n => 1) := fun _ => by norm_num
  have t : TV.score μ ν
      (fun x y => (if distinct f g x y then 1 else 0) * 1)
      (fun x y => (y,other G f g x y)) (fun x y => G (x+y))
      (fun u z => T u.1 (u.2 0) z) ≤ 1/(2:ℝ)^p.a :=
    (TV.bounded (fun u z => ht u.1 (u.2 0) z)).trans
      (hg μ ν a b 1 hr f g _ _ (constant (p := p) _ _ _) hw).1
  simpa only [mean,TV.score,d,mul_ite,ite_mul,mul_one,mul_zero,zero_mul,other,changed,f,g] using t

end Exposed

end PolylogExtractors.SplitState

end

/-! ## The unchanged marker in a pair of disjoint coordinate blocks -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Exposed
variable {p : Seed} {G : Word p.n → Word p.d} {q : ℕ}
  {μ ν : Word q → ℝ} {L R : Word q → Word p.n}

theorem transported
    (f : Word p.n → Word p.n → ℝ) {ε : ℝ}
    (h : mean (marginalLaw μ L) (marginalLaw ν R) f ≤ ε) :
    mean μ ν (fun x y => f (L x) (R y)) ≤ ε := by
  rw [Mean.move μ ν L (fun u y => f u (R y)),Mean.swap,Mean.move ν _ R (fun v u => f u v),
    Mean.swap]
  exact h

/-- Report H on the transformed blocks, marking pairs fixed by both transformations. -/
@[expose] def mark {m : ℕ} (H : Word q → Word q → Word m)
    (f g : Word q → Word q) (x y : Word q) :=
  if f x = x ∧ g y = y then none else some (H (f x) (g y))

theorem marker (hg : p.joint G) (hr : 1 ≤ p.R) (a : Source μ p.k) (b : Source ν p.k)
    (i : Function.Injective L) (j : Function.Injective R)
    (h : ∀ x y z t, L x + R y = L z + R t → x = z ∧ y = t)
    (f g : Word q → Word q)
    (T : Word q → Option (Word p.d) → Word p.d → ℝ)
    (ht : ∀ y d z, 0 ≤ T y d z ∧ T y d z ≤ 1) :
    let F := fun x y => G (L x + R y)
    mean μ ν (fun x y => T y (mark F f g x y) (F x y) - avg (T y (mark F f g x y))) ≤
      2*(1/(2:ℝ)^p.a) := by
  have a' := Lengths.forward a i
  have b' := Lengths.forward b j
  let l := Function.invFun L
  let r := Function.invFun R
  have li (x) : l (L x) = x := Function.leftInverse_invFun i x
  have ri (y) : r (R y) = y := Function.leftInverse_invFun j y
  let t₀ (y : Word p.n) (z : Word p.d) := if g (r y) = r y then T (r y) none z else 0
  have e₀ : ∀ y z, 0 ≤ t₀ y z ∧ t₀ y z ≤ 1 := by
    intro y z
    unfold t₀
    split
    · exact ht _ _ _
    norm_num
  have d₀ := fair_test hg a' b' (fun x => f (l x) = l x) t₀ e₀
  have d₁ := changed_test hg a' b' hr (fun x => L (f (l x))) (fun y => R (g (r y)))
    (fun y u z => T (r y) (some u) z) (fun _ _ _ => ht _ _ _)
  have t := add_le_add d₀ d₁
  rw [← Mean.add,← two_mul] at t
  refine le_trans (le_of_eq ?_) (transported _ t)
  refine Mean.congr _ _ fun x y => ?_
  simp only [mark,t₀,li,ri]
  by_cases s : f x = x ∧ g y = y
  · simp [s.1,s.2]
  have g₁ : L (f x) + R (g y) ≠ L x + R y := fun e => s (h _ _ _ _ e)
  rw [ite_eq_right s,ite_eq_left g₁]
  by_cases u : f x = x
  · have v : g y ≠ y := fun e => s ⟨u,e⟩
    simp [u,v,Avg.czero]
  simp [u]

end Exposed

end PolylogExtractors.SplitState

end

/-! # Replacing a many-to-one local label by a representative -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

variable {X Y Z : Type} [Fintype X] [Fintype Y]
    {μ : X → ℝ} {ν : Y → ℝ} {k l : ℕ}

namespace Mean

theorem representative [Fintype Z] (a : Source μ k) (ν : Y → ℝ)
    (U : X → Z) (hu : Function.Surjective U) (f : X → Y → ℝ) :
    ∃ r : Z → X, (∀ z, U (r z) = z) ∧
      mean μ ν f ≤ mean (marginalLaw μ U) ν (fun z y => f (r z) y) := by
  let w (x : X) := ∑ y, ν y * f x y
  have best (z : Z) : ∃ x, U x = z ∧ ∀ y, U y = z → w y ≤ w x := by
    obtain ⟨x,hx⟩ := hu z
    have h : (univ.filter fun y => U y = z).Nonempty :=
      ⟨x,mem_filter.mpr ⟨mem_univ x,hx⟩⟩
    obtain ⟨r,hr,e⟩ := exists_max_image _ w h
    exact ⟨r,(mem_filter.mp hr).2,fun y hy => e y (mem_filter.mpr ⟨mem_univ _,hy⟩)⟩
  choose r hr u using best
  refine ⟨r,hr,?_⟩
  rw [← move,outer,outer]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (u _ x rfl) (a.1 x)

theorem lift [Fintype Z] {W : Type} [Fintype W] (a : Source μ k) (b : Source ν l)
    (U : X → Z) (V : Y → W) (hu : Function.Surjective U) (hv : Function.Surjective V)
    (f : X → Y → ℝ) {ε : ℝ}
    (bound : ∀ r : Z → X, (∀ z, U (r z) = z) → ∀ s : W → Y, (∀ w, V (s w) = w) →
      mean (marginalLaw μ U) (marginalLaw ν V) (fun z w => f (r z) (s w)) ≤ ε) :
    mean μ ν f ≤ ε := by
  obtain ⟨r,hr,e⟩ := representative a ν U hu f
  obtain ⟨s,hs,g⟩ := representative b (marginalLaw μ U) V hv (fun y z => f (r z) y)
  refine e.trans ?_
  rw [swap]
  refine g.trans ?_
  rw [swap]
  exact bound r hr s hs

end Mean

end PolylogExtractors.SplitState

end

/-! ## Uniform comparison for a pair and for its transpose -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Exposed
variable {p : Seed} {G : Word p.n → Word p.d} {q d h a : ℕ}

/-- Original and changed labels have one common rule for the marker. -/
@[expose] def Holds (F : Word q → Word q → Word d) (h a : ℕ) :=
  ∀ μ ν : Word q → ℝ, Source μ h → Source ν h →
  ∀ (f g : Word q → Word q) (T : Word q → Option (Word d) → Word d → ℝ),
    (∀ y u z, 0 ≤ T y u z ∧ T y u z ≤ 1) →
    mean μ ν (fun x y => T y (mark F f g x y) (F x y) - avg (T y (mark F f g x y))) ≤
      2 * (1/(2:ℝ)^a)

/-- For independent blocks of min-entropy at least `h`, test advantage is at most `2·2⁻ᵃ` given
either block and the marked changed output. -/
structure Pair (F : Word q → Word q → Word d) (h a : ℕ) : Prop where
  right : Holds F h a
  left : Holds (fun y x => F x y) h a

theorem both (hg : p.joint G) (hr : 1 ≤ p.R)
    {L R : Word q → Word p.n} (i : Function.Injective L) (j : Function.Injective R)
    (h : ∀ x y z t, L x + R y = L z + R t → x = z ∧ y = t) :
    Pair (fun x y => G (L x + R y)) p.k p.a := by
  constructor
  · exact fun _ _ a b => marker hg hr a b i j h
  have h' (x y z t) (e : R x + L y = R z + L t) : x = z ∧ y = t :=
    (h y x t z ((add_comm _ _).trans (e.trans (add_comm _ _)))).symm
  show Holds (fun y x => G (L x + R y)) _ _
  simp_rw [add_comm (L _) (R _)]
  exact fun _ _ a b => marker hg hr a b j i h'

theorem pair_pad {n : ℕ} (c : Seed) (e : c.n = n+n) {G : Word c.n → Word c.d}
    (hg : c.joint G) (hr : 1 ≤ c.R) (l : q ≤ n) :
    Pair (fun x y : Word q => G (window c.n 0 (Fin.append (window n 0 x) (window n 0 y))))
      c.k c.a := by
  let f := window (n := n+n) c.n 0
  let g := window (n := q) n 0
  have i : Function.Injective f := Compression.pad (le_of_eq e.symm)
  have j : Function.Injective g := Compression.pad l
  let L x := f (Fin.append (g x) (0 : Word n))
  let R y := f (Fin.append (0 : Word n) (g y))
  have sum (x y) : L x + R y = f (Fin.append (g x) (g y)) := by
    unfold L R f
    rw [← Window.add,← Net.plus,add_zero,zero_add]
  have h (x y z t) (u : L x + R y = L z + R t) : x = z ∧ y = t := by
    rw [sum,sum] at u
    obtain ⟨a,b⟩ := Net.joined (i u)
    exact ⟨j a,j b⟩
  have v := both hg hr (L := L) (R := R)
    (fun _ _ d => j (Net.joined (i d)).1) (fun _ _ d => j (Net.joined (i d)).2) h
  simp_rw [sum] at v
  exact v

end Exposed

end PolylogExtractors.SplitState

end

/-! ## Reading a full state on the retained side -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

variable {X Y Z : Type} [Fintype X] [Fintype Y]
    {μ : X → ℝ} {ν : Y → ℝ} {k l : ℕ}

namespace Exposed
variable {q d h a : ℕ} {F : Word q → Word q → Word d}
  {U : X → Word q} {V : Y → Word q}

/-- Mark identical block pairs and otherwise return F on the supplied second pair. -/
@[expose] def tag (F : Word q → Word q → Word d) (x y x' y' : Word q) :=
  if x' = x ∧ y' = y then none else some (F x' y')

theorem Holds.lift (ok : Holds F h a) (s : Source μ k) (t : Source ν l)
    (hu : Function.Surjective U) (hv : Function.Surjective V)
    (u : Source (marginalLaw μ U) h) (v : Source (marginalLaw ν V) h)
    (f : X → Word q) (g : Y → Word q) (T : Y → Option (Word d) → Word d → ℝ)
    (ht : ∀ y r z, 0 ≤ T y r z ∧ T y r z ≤ 1) :
    mean μ ν (fun x y =>
      let d' := tag F (U x) (V y) (f x) (g y)
      T y d' (F (U x) (V y)) - avg (T y d')) ≤ 2 * (1 / (2:ℝ)^a) := by
  apply Mean.lift s t U V hu hv
  intro r hr w hw
  simp only [hr,hw]
  exact ok _ _ u v (fun i => f (r i)) (fun j => g (w j))
    (fun j => T (w j)) (fun _ _ _ => ht _ _ _)

end Exposed

end PolylogExtractors.SplitState

end

/-! ## Replacing a seed after a short protocol -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Exposed
open Boxes
variable {X Y T : Type} [Fintype X] [Fintype Y] [Fintype T]
  {μ : X → ℝ} {ν : Y → ℝ} {a b q d h l r k : ℕ}
  {F : Word q → Word q → Word d} {U : X → Word q} {V : Y → Word q}
  {H : X → Y → T}

theorem Holds.after (ok : Holds F h k) (p : Source μ 0) (s : Source ν 0)
    (hu : Function.Surjective U) (hv : Function.Surjective V)
    (u : Source (marginalLaw μ U) l) (v : Source (marginalLaw ν V) r)
    (L : Budget H a b) (hl : h+(a+k) ≤ l) (hr : h+(b+k) ≤ r)
    (f : X → Word q) (g : Y → Word q) (J : T → Y → Option (Word d) → Word d → ℝ)
    (hj : ∀ t y u z, 0 ≤ J t y u z ∧ J t y u z ≤ 1) :
    mean μ ν (fun x y =>
      let M := tag F (U x) (V y) (f x) (g y)
      J (H x y) y M (F (U x) (V y)) - avg (J (H x y) y M)) ≤ 4 * (1 / (2:ℝ)^k) := by
  rw [show (4:ℝ) = 2 + 2 by norm_num,add_mul]
  apply L.bound p s k (by positivity)
  · intro x y
    exact (sub_le_self _ (Avg.nonneg fun _ => (hj _ _ _ _).1)).trans (hj _ _ _ _).2
  intro t e₁ e₂
  have p₁ := is_source p.1 (Budget.positive e₁)
  have p₂ := is_source s.1 (Budget.positive e₂)
  refine (L.on_leaf _ _ t ?_).le.trans
    (ok.lift p₁ p₂ hu hv (Budget.loss p u e₁ hl) (Budget.loss s v e₂ hr) f g (J t) (hj t))
  intro x y h
  dsimp only
  rw [h]

end Exposed

end PolylogExtractors.SplitState

end

/-! ## Summing a disjoint decomposition of the seed test -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Exposed
variable {X Y T I : Type} [Fintype X] [Fintype Y] [Fintype T] [Fintype I]
  {μ : X → ℝ} {ν : Y → ℝ} {a b q d h l r k : ℕ}
  {F : Word q → Word q → Word d} {U : X → Word q} {V : Y → Word q}

theorem Holds.slices (ok : Holds F h k) (p : Source μ 0) (s : Source ν 0)
    (hu : Function.Surjective U) (hv : Function.Surjective V)
    (u : Source (marginalLaw μ U) l) (v : Source (marginalLaw ν V) r)
    (H : I → X → Y → T) (L : ∀ i, Budget (H i) a b) (hl : h+(a+k) ≤ l) (hr : h+(b+k) ≤ r)
    (f : X → Word q) (g : Y → Word q) (J : I → T → Y → Option (Word d) → Word d → ℝ)
    (hj : ∀ i t y u z, 0 ≤ J i t y u z ∧ J i t y u z ≤ 1)
    (test : X → Y → Option (Word d) → Word d → ℝ)
    (split : ∀ x y m z, (∑ i, J i (H i x y) y m z) = test x y m z) :
    mean μ ν (fun x y =>
      let M := tag F (U x) (V y) (f x) (g y)
      test x y M (F (U x) (V y)) - avg (test x y M)) ≤
        Fintype.card I * (4 * (1 / (2:ℝ)^k)) := by
  let C i x y :=
    let M := tag F (U x) (V y) (f x) (g y)
    J i (H i x y) y M (F (U x) (V y)) - avg (J i (H i x y) y M)
  have w : (∑ i, mean μ ν (C i)) ≤ Fintype.card I * (4 * (1 / (2:ℝ)^k)) :=
    (sum_le_sum fun i _ =>
      ok.after p s hu hv u v (L i) hl hr f g (J i) (hj i)).trans_eq (by
        rw [sum_const,card_univ,nsmul_eq_mul])
  rw [← Mean.fin] at w
  refine (Mean.congr _ _ ?_).le.trans w
  intro x y
  simp only [C,sum_sub_distrib,split]
  congr 1
  exact (Avg.cong fun z => (split x y _ z).symm).trans (Avg.sum _ _)

end Exposed

end PolylogExtractors.SplitState

end

/-! ## Disjoint tests for the guessed honest and changed evaluation points -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Forecast
open Tower Salt
variable {X Y : Type} {j d : ℕ}

/-- Guessed field points for the original and changed evaluations. -/
abbrev Pair (j : ℕ) := K j × K j
/-- Local contributions before and after transformation, with a bit marking unchanged input. -/
abbrev Sent (j : ℕ) := K j × K j × Bool
/-- The two local reports for a common pair of guessed points. -/
abbrev Both (j : ℕ) := Sent j × Sent j

/-- Extract both field points, reusing the original draw for an absent report. -/
@[expose] def project (e : Word d ≃ Draw j) (m : Option (Word d)) (z : Word d) : Pair j :=
  ((e z).1, (e (m.getD z)).1)

/-- Evaluate both local contributions at nonzero points and mark unchanged inputs. -/
@[expose] def sent (f : X → X) (u : X → K j → K j) (i : Pair j) (x : X) : Sent j :=
  (u x (nz i.1),u (f x) (nz i.2),decide (f x = x))

/-- Collect both sides' evaluations and equality bits at the same guessed points. -/
@[expose] def board (f : X → X) (g : Y → Y)
    (u : X → K j → K j) (v : Y → K j → K j) (i : Pair j) (x : X) (y : Y) : Both j :=
  (sent f u i x,sent g v i y)

/-- Apply the encoded offset and nonzero multiplier to the sum of two contributions. -/
@[expose] def value (e : Word d ≃ Draw j) (z : Word d) (a b : K j) :=
  (e z).2.1 + nz (e z).2.2 * (a+b)

/-- Test the reconstructed original value given the right input and marked changed value. -/
@[expose] def observed (e : Word d ≃ Draw j) (T : Y → Option (K j) → K j → ℝ)
    (b : Both j) (y : Y) (m : Option (Word d)) (z : Word d) :=
  let state := if b.1.2.2 && b.2.2.2 then none
    else some (value e (m.getD z) b.1.2.1 b.2.2.1)
  T y state (value e z b.1.1 b.2.1)

/-- Restrict the reconstructed test to draws matching the guessed pair of field points. -/
@[expose] def sectionTest (e : Word d ≃ Draw j) (T : Y → Option (K j) → K j → ℝ)
    (i : Pair j) (b : Both j) (y : Y) (m : Option (Word d)) (z : Word d) :=
  if project e m z = i then observed e T b y m z else 0

theorem sum_sections (e : Word d ≃ Draw j) (T : Y → Option (K j) → K j → ℝ)
    (H : Pair j → X → Y → Both j) (x : X) (y : Y) (m : Option (Word d)) (z : Word d) :
    (∑ i, sectionTest e T i (H i x y) y m z) =
    observed e T (H (project e m z) x y) y m z := by
  simp [sectionTest]

theorem section_bounds (e : Word d ≃ Draw j) (T : Y → Option (K j) → K j → ℝ)
    (ht : ∀ y m z, 0 ≤ T y m z ∧ T y m z ≤ 1) (i : Pair j) (b : Both j)
    (y : Y) (m : Option (Word d)) (z : Word d) :
    0 ≤ sectionTest e T i b y m z ∧ sectionTest e T i b y m z ≤ 1 := by
  rw [sectionTest]
  split
  · exact ht _ _ _
  norm_num

end Forecast

end PolylogExtractors.SplitState

end

/-! ## The error charge for replacing the three field elements -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Forecast
open Tower Salt Exposed
variable {X Y : Type} {j d q h a : ℕ}
  {F : Word q → Word q → Word d} {U : X → Word q} {V : Y → Word q}

variable [Fintype X] [Fintype Y] {μ : X → ℝ} {ν : Y → ℝ}

theorem card : Fintype.card (Sent j) ≤ 2^(2*deg j+1) := by
  simp only [Sent,Fintype.card_prod,Tower.card,Fintype.card_bool]
  rw [← mul_assoc,← pow_add,← two_mul,pow_succ]

theorem cost (l : 2 * deg j + 2 ≤ 15*a) :
    (Fintype.card (Pair j):ℝ) * (4 * (1/(2:ℝ)^(16*a))) ≤ 1/(2:ℝ)^a := by
  simp only [Pair,Fintype.card_prod,Tower.card,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [← pow_add,← two_mul,← mul_assoc,show (4:ℝ) = 2^2 by norm_num,← pow_add,
    mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem cut (ok : Holds F h (16*a)) (p : Source μ 0) (s : Source ν 0)
    (hu : Function.Surjective U) (hv : Function.Surjective V)
    (u : Source (marginalLaw μ U) (3*h)) (v : Source (marginalLaw ν V) (3*h))
    (w : 2*deg j + 2 ≤ 15*a) (l : 2*deg j + 1 + 16*a ≤ 2*h)
    (f : X → X) (g : Y → Y) (A : X → K j → K j) (B : Y → K j → K j)
    (e : Word d ≃ Draw j) (T : Y → Option (K j) → K j → ℝ)
    (ht : ∀ y m z, 0 ≤ T y m z ∧ T y m z ≤ 1) :
    let C := fun x y m z => observed e T (board f g A B (project e m z) x y) y m z
    mean μ ν (fun x y =>
      let M := tag F (U x) (V y) (U (f x)) (V (g y))
      C x y M (F (U x) (V y)) - avg (C x y M)) ≤ 1/(2:ℝ)^a := by
  have c (i : Pair j) : Budget (board f g A B i) (2*deg j+1) (2*deg j+1) :=
    Budget.exchange (Budget.labels (sent f A i) card) (Budget.labels (sent g B i) card)
  exact (ok.slices p s hu hv u v _ c (by omega) (by omega)
    (fun x => U (f x)) (fun y => V (g y)) _ (section_bounds e T ht) _
    (sum_sections e T (board f g A B))).trans (cost w)

end Forecast

end PolylogExtractors.SplitState

end

/-! ## The two field answers at a separating evaluation point -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Salt
open Tower
variable {j n : ℕ}

variable {u v : K j}

theorem pair_injective (h : u ≠ v) :
    Function.Injective (fun x : K j × K j => (x.1+x.2*u,x.1+x.2*v)) := by
  rintro ⟨r,f⟩ ⟨s,g⟩ hz
  obtain ⟨a,b⟩ : r+f*u = s+g*u ∧ r+f*v = s+g*v := Prod.mk.inj hz
  have t : f = g := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr h)
    rw [mul_sub,mul_sub]
    exact (add_sub_add_left_eq_sub _ _ r).symm.trans
      ((congrArg₂ (· - ·) a b).trans (add_sub_add_left_eq_sub _ _ s))
  subst g
  exact Prod.ext (add_right_cancel a) rfl

theorem pair_uniform (h : u ≠ v) (T : K j → K j → ℝ) :
    (avg fun w : K j × K j => T (w.1+w.2*u) (w.1+w.2*v)) = avg fun y => avg (T y) := by
  let e := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (pair_injective h))
  exact (Avg.reindex e (fun w => T w.1 w.2)).trans (Avg.product _)

theorem affine_uniform (u : K j) (T : K j → ℝ) :
    (avg fun w : K j × K j => T (w.1+nz w.2*u)) = avg T := by
  rw [Avg.product,Avg.interchange]
  exact (Avg.cong (fun f => Avg.reindex (Equiv.addRight (nz f*u)) T)).trans (Avg.const _)

theorem pair_close (h : u ≠ v) (T : K j → K j → ℝ) (ht : ∀ y z, 0 ≤ T y z ∧ T y z ≤ 1) :
    (avg fun w : K j × K j => T (w.1+nz w.2*u) (w.1+nz w.2*v)) ≤
      (avg fun y => avg (T y)) + 1 / (2:ℝ)^deg j := by
  have t : (avg fun w : K j × K j => if w.2 = 0 then (1:ℝ) else 0) = 1 / (2:ℝ)^deg j := by
    rw [Avg.product]
    let f : K j → ℝ := fun y => if y = 0 then 1 else 0
    exact (Avg.const (X := K j) (avg f)).trans (by simp [f,avg,Tower.card])
  rw [← pair_uniform h T,← t,← Avg.add]
  refine Avg.mono fun w => ?_
  by_cases g : w.2 = 0
  · rw [ite_eq_left g]
    exact (ht _ _).2.trans (le_add_of_nonneg_left (ht _ _).1)
  simp [nz,g]

end Salt

end PolylogExtractors.SplitState

end
