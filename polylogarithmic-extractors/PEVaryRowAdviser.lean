module

public import PEVaryRowPiece

public section
noncomputable section

/-! # A single good projection is enough, with no hypothesis on the other first-side words -/

section

open Classical Finset
namespace PolylogExtractors.Vary

open Thick Tower Compression Lift
local notation "𝔽" => ZMod 2
variable {X Y : Type} [Fintype X] [Fintype Y]
  {r l n d i j h J s t g k T L K e : ℕ}
  {μ : X → ℝ} {ν : Y → ℝ} {ω : X → ℝ}
  {u : X → Word s} {v : Y → Word t}
  {P : Word s →ₗ[𝔽] Word (deg i+deg i)}
  {R : Word t →ₗ[𝔽] Word (width r (deg i+deg i))}
  {c : Word (deg i+deg i)} {z : Word (width r (deg i+deg i))}
  {f : Marks r → X → Word (deg i+deg i)} {w : Marks r → Y → Word (deg i+deg i)}
  {M A : X → Y → ℝ} {a : X → Bundle r n} {b : Y → Bundle r n}
  {C : Word l → Word (deg j+deg j) → Word d}

theorem original_gap (hμ : Source μ 0) (hc : Cosets μ u k g)
    (hf : ∀ x, 0 < μ x → f none x = c + P (u x))
    (rank : ∀ ξ : Word l, ξ ≠ 0 → k ≤ Thick.rank
      (cross i l r (copies r P) R (Flat.transpose (original r l) ξ))) :
    RowGap (r := r) (l := l) μ (packed f) (cross i l r LinearMap.id R) g := by
  intro ξ hξ y
  exact fiber hμ hc _ (rank ξ hξ) _
    (fun x z hx hz => same_label R ξ x z (hf x hx) (hf z hz)) y

theorem projected_piece (room : Room (width r l) t J g h T L K e)
    (hμ : Source μ 0) (hν : Source ν 0) (hu : Cosets μ u k g)
    (hv : Spread ν v (1/(20*(T:ℝ))))
    (hf : ∀ x, 0 < μ x → f none x = c + P (u x))
    (hw : ∀ y, 0 < ν y → packed w y = z + R (v y))
    (rank : ∀ ξ : Word l, ξ ≠ 0 → k ≤ Thick.rank
      (cross i l r (copies r P) R (Flat.transpose (original r l) ξ)))
    (hc : Comparison.Controls r l (deg j) d h J C) (hJ : 1 ≤ J) (hp : deg j ≤ l)
    (hA : Profile A h L) (hM : Profile M h L) (hω : Weight ω)
    (dom : ∀ x y, |A x y| ≤ M x y)
    (dist : ∀ x y, 0 < M x y → ∀ i, (a x+b y) (some i) ≠ (a x+b y) none)
    (D : Y → Event r d) :
    (∑ x, ∑ y, μ x*ν y*(ω x*A x y *
      score j C (D y) (a x+b y) (products i l f w x y) - M x y * price r n j)) ≤
    localCost r j h + 1/2^h := by
  have ht (x) (_ : 0 < μ x) : packed f x = 0 + (LinearMap.id (R := 𝔽)) (packed f x) :=
    (zero_add _).symm
  exact piece room hμ hν hv (chart ht hw) (original_gap hμ hu hf rank) hc hJ hp
    hA hM hω dom dist D

end PolylogExtractors.Vary

end

/-! ## The score on a fixed unmarked rectangle -/

section

open Classical Finset
namespace PolylogExtractors.Vary

open Thick Tower Compression Lift
local notation "𝔽" => ZMod 2

/-- All numerical requirements of one unmarked selector tuple. -/
structure Shape (i j l r T J h L K e g a b k : ℕ) : Prop where
  room : Room (width r l) (width r (deg i + deg i)) J g h T L K e
  count : r+1 ≤ T
  nonzero : 1 ≤ J
  segment : deg j ≤ l
  output : l ≤ deg i
  left : h+a ≤ b
  right : h+((deg i+deg i)/20+1)+k ≤ b
  cross : deg i+deg i+g ≤ k+a

@[expose] def pieceCost (r j h : ℕ) : ℝ := localCost r j h + 1/2^h + 1/2^h + 1/2^h

variable {X Y : Type} [Fintype X] [Fintype Y]
  {r l n d i j h J b g k T L K e u N : ℕ}
  {μ : X → ℝ} {ν : Y → ℝ} {ω : X → ℝ}
  {f : Marks r → X → Word (deg i+deg i)} {w : Marks r → Y → Word (deg i+deg i)}
  {M A : X → Y → ℝ} {a : X → Bundle r n} {z : Y → Bundle r n}
  {C : Word l → Word (deg j+deg j) → Word d}

theorem compare_box (shape : Shape i j l r T J h L K e g u b k)
    (p : Source μ N) (q : Source ν N)
    {S : Finset X} {V : Finset Y}
    (hf : Replace.Light μ S (f none) b) (hg : Replace.Light ν V (w none) b)
    (hc : Comparison.Controls r l (deg j) d h J C)
    (hA : Profile A h L) (hM : Profile M h L) (hω : Weight ω)
    (dom : ∀ x y, |A x y| ≤ M x y)
    (dist : ∀ x y, 0 < M x y → ∀ i, (a x+z y) (some i) ≠ (a x+z y) none)
    (D : Y → Event r d) :
    onBox μ ν (S,V) (fun x y => ω x*A x y *
      score j C (D y) (a x+z y) (products i l f w x y) - M x y * price r n j) ≤
    pieceCost r j h := by
  unfold pieceCost
  refine peel_right p q shape.count shape.left shape.right hf hg
    (by unfold localCost; positivity) _ ?_ ?_
  · intro x y
    have nn := (abs_nonneg _).trans (dom x y)
    refine (sub_le_self _ (mul_nonneg nn (by unfold price; positivity))).trans ?_
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul]
    exact (mul_le_of_le_one_right (by positivity) (Compression.bounded _ _)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) (hA.1 x y)).trans (hω x))
  intro P Q hP atoms hQ
  obtain ⟨hq,t,ht,R,y,v,eq,sv,big⟩ := hQ
  have caps := cosets_of_atoms hP atoms shape.cross
  have aff (x) (_ : 0 < P x) : f none x = 0 + (LinearMap.id (R := 𝔽)) (f none x) :=
    (zero_add _).symm
  have room : Room (width r l) t J g h T L K e :=
    {shape.room with ratio := (Nat.mul_le_mul_left 2 ht).trans shape.room.ratio}
  refine projected_piece room hP hq caps sv aff eq ?_ hc shape.nonzero shape.segment
    hA hM hω dom dist D
  intro ξ hξ
  have hb := rank_cross (copies r (LinearMap.id (R := 𝔽))) R hξ shape.output
  rw [copy_original,LinearMap.range_id,finrank_top,
    show Module.finrank 𝔽 (Word (deg i+deg i)) = deg i+deg i by simp [Word]] at hb
  exact big.trans (Nat.le_of_add_le_add_left hb)

end PolylogExtractors.Vary

end

/-! ## A single budget for both choices of directions -/

section

namespace PolylogExtractors.Vary

open Thick Tower

structure Bounds (c t p l h J : ℕ) : Prop where
  initial : p ≤ l
  last : l ≤ allowance c t*p
  start : 100*t*p ≤ h
  finish : h ≤ allowance c t*p
  one : 1 ≤ J
  size : J ≤ allowance c t

variable {c u P t D L m k n p r l h J : ℕ}

structure Numeric (c u P t D L m k p : ℕ) : Prop where
  quality : 1 ≤ c
  count : 1 ≤ t
  slope : 1 ≤ D
  rank : 1 ≤ L
  precision : 1 ≤ p
  bits : p ≤ u*P
  label : budget c u P t D L ≤ m
  input : budget c u P t D L ≤ k

namespace Numeric

variable (a : Numeric c u P t D L m k p)
include a

theorem room_in : 8192*(allowance c t*p) ≤ k :=
  (margin c a.count a.slope a.rank a.bits).1.trans a.input

theorem room_out : 8192*(allowance c t*p) ≤ m :=
  (margin c a.count a.slope a.rank a.bits).1.trans a.label

theorem size : t ≤ k := by
  have h₁ := Nat.le_mul_of_pos_left t a.quality
  have h₂ := Nat.le_mul_of_pos_right (c*t) (Nat.succ_pos t.sqrt)
  exact (h₁.trans h₂).trans ((Nat.le_mul_of_pos_right _ a.precision).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 8192)).trans a.room_in))

theorem lower : t*(allowance c t*p) ≤ threshold c t D m :=
  (margin c a.count a.slope a.rank a.bits).2.trans
    (threshold_high a.quality a.count a.slope a.bits a.label)

theorem small : allowance c t*p ≤ threshold c t D m :=
  (Nat.le_mul_of_pos_left _ a.count).trans a.lower

theorem bits_in : 8192*p ≤ k :=
  (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (allowance_pos a.quality a.count))).trans
    a.room_in

theorem bits_out : 8192*p ≤ m :=
  (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (allowance_pos a.quality a.count))).trans
    a.room_out

theorem make_room (b : Bounds c t p l h J) (hr : r+1 ≤ t) (hn : n ≤ t*D*m) :
    Room (width r l) n J (gapSize c t D m) h (t*D) L (threshold c t D m) (exponent c t D) := by
  let K := threshold c t D m
  have hk : 1 ≤ K := (show 1 ≤ allowance c t*p from
    Nat.mul_pos (allowance_pos a.quality a.count) a.precision).trans a.small
  have hh := b.finish.trans a.small
  have hw : width r l ≤ K := by
    rw [width,Compression.count]
    exact (Nat.mul_le_mul hr b.last).trans a.lower
  refine ⟨?_, le_trans (Nat.mul_pos (Nat.mul_pos (by decide) a.count) a.precision) b.start,
    Nat.mul_pos a.count a.slope,hk,a.rank,exp_fits a.quality a.count a.slope hk hn, ?_⟩
  · have z := Nat.le_mul_of_pos_left K (allowance_pos a.quality a.count)
    have d : width r l+(h+K) ≤ 3*K := by omega
    refine (Nat.add_le_add (Nat.mul_le_mul b.size d) (hh.trans z)).trans_eq ?_
    unfold K gapSize
    ring
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ b.finish)))).trans
      (threshold_high a.quality a.count a.slope a.bits a.label)

end Numeric
end PolylogExtractors.Vary

end

/-! ## Using the same comparison program in the two branches -/

section

namespace PolylogExtractors.Vary

open Comparison Tower

structure Adviser where
  c : ℕ
  pos : 1 ≤ c
  l : Cases → ℕ
  h : Cases → ℕ
  J : Cases → ℕ
  sizes : ∀ i, Bounds c i.val.T i.val.p (l i) (h i) (J i)
  length : Program (fun i : Cases => i.val.T+i.val.p)
    (fun i => registers i.val.args) l
  G : (i : Cases) → Word (l i) → Word (i.val.p+i.val.p) → Word i.val.d
  law : ∀ i, ∀ r : ℕ, r+1 ≤ i.val.T →
    Controls r (l i) i.val.p i.val.d (h i) (J i) (G i)
  run : Program (fun z : (i : Cases) × Word (l i) × Word (i.val.p+i.val.p) =>
    z.1.val.T+z.1.val.p) (fun z => registers (z.1.val.args ++ [number z.2.1,number z.2.2]))
    (fun z => number (G z.1 z.2.1 z.2.2))

theorem adviser (h : WeightedAdvice) : Nonempty Adviser := by
  obtain ⟨c,hc,l,h,J,b,pl,G,test,pg⟩ := h
  refine ⟨c,hc,l,h,J,?_,pl,G,test,pg⟩
  intro i
  obtain ⟨u,v,x,y,z,w⟩ := b i
  exact ⟨u,v,x,y,z,w⟩

namespace Adviser

variable {X : Type} {N : X → ℕ} {F : X → ℕ → ℕ} (u : Adviser)
  (w : X → Cases) (hn : Small N F (fun x => (w x).val.n))
  (ht : Small N F (fun x => (w x).val.T)) (hp : Small N F (fun x => (w x).val.p))
  (hd : Small N F (fun x => (w x).val.d))

include hn ht hp hd

theorem small : Small N F (fun x => u.l (w x)) := by
  constructor
  · refine u.length.runComputed w (ht.add hp).b 4 ?_ ?_
    · intro i
      match i with
      | 0 => exact hn.p
      | 1 => exact ht.p
      | 2 => exact hp.p
      | 3 => exact hd.p
      | _+4 => exact .const 0
    · intro x i hi
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hi
      rfl
  · refine (((Small.const u.c).mul ht).mul (ht.add (.const 1)) |>.mul hp).b.of_le ?_
    intro x
    exact (u.sizes (w x)).last.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.sqrt_le_self _))))

theorem program {a : (x : X) → Word (u.l (w x))}
    {b : (x : X) → Word ((w x).val.p+(w x).val.p)}
    (ha : Program N F (fun x => number (a x))) (hb : Program N F (fun x => number (b x))) :
    Program N F (fun x => number (u.G (w x) (a x) (b x))) := by
  refine u.run.runComputed (fun x => ⟨w x,a x,b x⟩) (ht.add hp).b 6 ?_ ?_
  · intro i
    match i with
    | 0 => exact hn.p
    | 1 => exact ht.p
    | 2 => exact hp.p
    | 3 => exact hd.p
    | 4 => exact ha
    | 5 => exact hb
    | _+6 => exact .const 0
  · intro x i hi
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hi
    rfl

end Adviser
end PolylogExtractors.Vary

end
