module

public import PEDensityLength

public section
noncomputable section

/-! # A worst flat second law inside the true support -/

section

namespace PolylogExtractors.Density
open Classical Finset PolylogExtractors.Dense JointCells Maximum

variable {n k l m : ℕ}

theorem on_support (ν W : Word n → ℝ) :
    (∑ z : ↥(support ν), ν z.val * W z.val) = ∑ y, ν y * W y := by
  refine (Finset.sum_attach (support ν) (fun y => ν y * W y)).trans ?_
  refine sum_subset (subset_univ _) ?_
  intro y _ hy
  have e : ν y = 0 := by simpa [support] using hy
  rw [e,zero_mul]

theorem capacity {X : Type} [Fintype X] {p : X → ℝ} (hp : Source p k) :
    2^k ≤ Fintype.card X := by
  have s := sum_le_sum (s:=univ) (f:=p) (g:=fun _ => (1:ℝ)/2^k) (fun x _ => hp.2.2 x)
  rw [hp.2.1,sum_const,card_univ,nsmul_eq_mul,mul_one_div,le_div_iff₀ (by positivity),one_mul] at s
  exact_mod_cast s

theorem restricted {R : Type} [Fintype R] {p q : Word n → ℝ}
    (hp : Source p k) (hq : Source q l)
    (K : Word n → Word n → R) (F : Word n → Word n → Word m) :
    ∃ (X : Word k ↪ Word n) (Y : Word l ↪ Word n), (∀ y, Y y ∈ support q) ∧
      distance p q (fun _ _ => 1) K F ≤
        distance (fair k) (fair l) (fun _ _ => 1)
          (fun x y => K (X x) (Y y)) (fun x y => F (X x) (Y y)) := by
  let w : ↥(support q) → ℝ := fun z => q z.val
  have hw : Source w l := by
    refine ⟨fun z => hq.1 z.val,?_,fun z => hq.2.2 z.val⟩
    simpa [w,hq.2.1] using on_support q (fun _ => 1)
  obtain ⟨T,hT,he⟩ := TV.optimal p q (fun _ _ => 1) K F
  let V x y := T (K x y) (F x y) - avg (T (K x y))
  obtain ⟨X,Y,hX,hY,h⟩ := Supports.select2 p w hp hw
    (capacity hp) (capacity hw) (fun x y => V x y.val)
  refine ⟨⟨X,hX⟩,⟨fun y => (Y y).val,fun _ _ e => hY (Subtype.ext e)⟩,fun y => (Y y).property,?_⟩
  rw [← he]
  refine le_trans ?_ (TV.bounded hT)
  simp only [TV.score,mul_one,mul_assoc,← mul_sum,Bit.fair_avg]
  simp only [w,mul_assoc,← mul_sum] at h
  simp_rw [on_support q] at h
  exact h

end PolylogExtractors.Density

end

/-! ## The dense hash on arbitrary source laws -/

section

namespace PolylogExtractors.Density
open Classical Finset PolylogExtractors.Dense JointCells Maximum

open scoped Pointwise
variable {γ : ℝ} {p : HashJob} {m : Mode}

theorem shrink {ν : Word p.n → ℝ} (hl : Large γ p ν)
    {Y : Word p.k₂ ↪ Word p.n} (hY : ∀ y, Y y ∈ support ν) : p.large γ Y := by
  rcases hl with v|⟨Δ,_,e,t⟩
  · exact .inl v
  have h : univ.image Y ⊆ support ν := by
    intro y hy
    obtain ⟨z,_,rfl⟩ := mem_image.mp hy
    exact hY z
  exact .inr ⟨Δ,e,(card_le_card (add_subset_add (add_subset_add h h) h)).trans t⟩

theorem retains {F : Output p.rev m} (w : hashWorks γ p m F) : Retains γ p m F := by
  intro μ ν hμ hν hl c A hA ε he hs
  cases m with
  | false =>
    obtain ⟨X,Y,hY,e⟩ := restricted hμ hν A (fun x y => F (read .pair x y))
    let B := fun x y => A (X x) (Y y)
    have o : OnParts (c ∘ Y) B p.ρ := fun i j => (hA i j).pull X Y (fun _ a => a)
    refine e.trans (le_trans ?_ (w.2 X Y B (c ∘ Y) (shrink hl hY) o ε he hs))
    exact Highest.coarsen _ _ (fun x y => (p.rev.tag .pair x,B x y)) _ Prod.snd
  | true =>
    obtain ⟨X,Y,hY,e⟩ := restricted hμ hν (fun x y => (x,A x y))
      (fun x y => F (read .sum x y))
    let B := fun x y => A (X x) (Y y)
    have o : OnParts (c ∘ Y) B p.ρ := fun i j => (hA i j).pull X Y (fun _ a => a)
    refine e.trans (le_trans ?_ (w.2 X Y B (c ∘ Y) (shrink hl hY) o ε he hs))
    exact Highest.coarsen _ _ (fun x y => (p.rev.tag .sum x,B x y)) _ (fun z => (X z.1,z.2))

end PolylogExtractors.Density

end

/-! ## Sources on a prescribed low-dimensional coordinate subspace -/

section

namespace PolylogExtractors.Density
open Classical Finset

open scoped Pointwise

variable {n d k : ℕ}

theorem crop_pad (a : d ≤ n) (x : Word d) : window d 0 (window n 0 x) = x := by
  have h : window n 0 x = fun i : Fin n => digit x (i.val - 0) := by
    funext i
    rw [window,zero_add,Nat.sub_zero]
  rw [h]
  exact Window.slice a x

theorem pad_source {μ : Word d → ℝ} (hμ : Source μ k) (a : d ≤ n) :
    Source (marginalLaw μ (window n 0)) k := by
  have hi : Function.Injective (window (n:=d) n 0) :=
    Function.LeftInverse.injective (g:=window d 0) (crop_pad a)
  refine ⟨Net.marg_pos hμ.1 _,(Net.marg_sum _ _).trans hμ.2.1,?_⟩
  intro y
  by_cases h : ∃ x : Word d, window n 0 x = y
  · obtain ⟨x,rfl⟩ := h
    simp only [marginalLaw,hi.eq_iff,sum_ite_eq',mem_univ,↓reduceIte]
    exact hμ.2.2 x
  push Not at h
  simp only [marginalLaw,h,↓reduceIte,sum_const_zero]
  positivity

theorem pad_triple (ν : Word d → ℝ) (a : d ≤ k+4) :
    Triple (marginalLaw ν (window n 0)) k 4 := by
  let S := support (marginalLaw ν (window n 0))
  let E := univ.image (window (n:=d) n 0)
  have s : S ⊆ E := by
    intro y hy
    have hy' := (mem_filter.mp hy).2
    by_contra h
    have z (x : Word d) : window n 0 x ≠ y := fun e => h (mem_image.mpr ⟨x,mem_univ _,e⟩)
    exact hy' (by simp only [marginalLaw,z,↓reduceIte,sum_const_zero])
  have e : E + E ⊆ E := by
    intro y hy
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hu
    obtain ⟨z,_,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨x+z,mem_univ _,Window.add x z _ _⟩
  have b : S + S + S ⊆ E := (add_subset_add ((add_subset_add s s).trans e) s).trans e
  refine (card_le_card b).trans (card_image_le.trans ?_)
  rw [card_univ,TV.card]
  exact Nat.pow_le_pow_right (by decide) a

end PolylogExtractors.Density

end

/-! ## Transport of competing tests along the coordinate embedding -/

section

namespace PolylogExtractors.Density
open Classical Finset

variable {n d u l : ℕ}

theorem transport {R : Type} [Fintype R] (μ ν : Word d → ℝ) (e : Word d → Word n)
    (K : Word n → Word n → R) (F : Word n → Word n → Word l) :
    distance μ ν (fun _ _ => 1) (fun x y => K (e x) (e y)) (fun x y => F (e x) (e y)) ≤
      distance (marginalLaw μ e) (marginalLaw ν e) (fun _ _ => 1) K F := by
  obtain ⟨T,hT,he⟩ := TV.optimal μ ν (fun _ _ => 1)
    (fun x y => K (e x) (e y)) (fun x y => F (e x) (e y))
  rw [← he]
  refine le_trans ?_ (TV.bounded hT)
  simp only [TV.score,mul_one,mul_assoc,← mul_sum]
  simp_rw [← Compression.moved]
  exact le_rfl

theorem pad_advantage (m : Mode) (a : d ≤ n) (μ ν : Word d → ℝ)
    (f : Word d → Word u) (F : Word n → Word n → Word l) :
    Shortfall.adv m μ ν (fun x _ => f x) (fun x y => F (window n 0 x) (window n 0 y)) ≤
      Shortfall.adv m (marginalLaw μ (window n 0)) (marginalLaw ν (window n 0))
        (fun x _ => f (window d 0 x)) F := by
  cases m with
  | false =>
    simpa only [crop_pad a] using! transport μ ν (window n 0) (fun x _ => f (window d 0 x)) F
  | true =>
    refine le_trans ?_ (Highest.coarsen _ _ (fun x y => (y,f (window d 0 x))) F
      (fun z => (window d 0 z.1,z.2)))
    simpa only [crop_pad a] using!
      transport μ ν (window n 0) (fun x y => (window d 0 y,f (window d 0 x))) F

end PolylogExtractors.Density

end

/-! ## Lower witnesses with the dense law on a small coordinate subspace -/

section

namespace PolylogExtractors.Density
open Classical Finset PolylogExtractors.Dense JointCells Maximum

variable {γ : ℝ} {p : HashJob}

/-- Second entropy reaches (3/4+γ)n or clears (1/2+γ)n by at least four bits. -/
abbrev rates (γ : ℝ) (p : HashJob) :=
  (3/4+γ)*p.n ≤ p.k₂ ∨ (1/2+γ)*p.n + 4 ≤ p.k₂

theorem large_four (b : rates γ p) {ν : Word p.n → ℝ} (v : Triple ν p.k₂ 4) :
    Large γ p ν := by
  rcases b with e|e
  · exact .inl e
  exact .inr ⟨4,le_rfl,by simpa using e,v⟩

theorem tight (m : Mode) (a : 2*p.k₁ ≤ p.n) (b : p.k₂ ≤ p.n)
    (o : p.k₁ ≤ p.k₂) (u : rates γ p) (v : p.u+p.r+24 ≤ p.small) :
    Tight γ p m := by
  intro deficit l ε _ hs hm F
  let d := min p.n (p.k₂+4)
  have i : d ≤ p.n := min_le_left _ _
  have j : d ≤ p.k₂+4 := min_le_right _ _
  have k : p.k₂ ≤ d := le_min b (by omega)
  have h := o.trans k
  unfold Context.small at v
  cases m with
  | false =>
    let q : Context := ⟨d,p.k₁,p.k₂,p.u,p.ρ⟩
    have loss : 4 ≤ q.lack .pair := by
      change 4 ≤ d+d - (p.k₁+p.k₂) + p.u
      unfold d
      omega
    rw [p.lengths] at hm
    obtain ⟨μ,ν,f,hμ,hν,w⟩ := obstruction (p:=q) (m:=.pair) h k v loss hs hm
      (fun x y => F (window p.n 0 x) (window p.n 0 y))
    have t := pad_triple (n:=p.n) ν j
    refine ⟨_,_,fun x => f (window d 0 x),pad_source hμ i,pad_source hν i,t,
      large_four u t,?_⟩
    simpa only [excess, Shortfall.adv, Mode.pair, Bool.cond_false, ite_true] using
      w.trans_le (pad_advantage .pair i μ ν f F)
  | true =>
    let q : Context := ⟨d,p.k₂,p.k₁,p.u,p.ρ⟩
    have loss : 4 ≤ q.lack .sum := by
      change 4 ≤ d - p.k₂ + p.u
      have := deficit rfl
      unfold d
      omega
    have fit : q.u+p.r+24 ≤ q.small := by
      change p.u+p.r+24 ≤ min p.k₂ p.k₁
      rw [min_comm]
      exact v
    obtain ⟨ν,μ,f,hν,hμ,w⟩ := obstruction (p:=q) (m:=.sum) k h fit loss hs hm
      (fun x y => F (window p.n 0 y) (window p.n 0 x))
    have t := pad_triple (n:=p.n) ν j
    refine ⟨_,_,fun x => f (window d 0 x),pad_source hμ i,pad_source hν i,t,
      large_four u t,?_⟩
    have z := w.trans_le (pad_advantage .sum i ν μ f (fun y x => F x y))
    rw [Shortfall.adv, Mode.sum, Bool.cond_true, TV.flip] at z
    simpa only [excess, Mode.pair, Bool.cond_true, Bool.true_eq_false, ite_false] using z

end PolylogExtractors.Density

end

/-! ## Two linear reads following one tilted name -/

section

namespace PolylogExtractors.Dense.Hashing
open Classical Finset JointCells

/-- In the cell indexing, k₁ is the dense entropy and k₂ is the short entropy. -/
structure Reads (p : CellCase) (m : Mode) where
  /-- Length of the tilted key shared by both reads. -/
  d : ℕ
  /-- Output bits assigned to the dense source read. -/
  y : ℕ
  /-- Output bits from the short source, zero in sum mode. -/
  x : ℕ
  /-- Keyed linear map applied to the dense source or the sum. -/
  L : Word d → Word p.n → Word y
  /-- Keyed linear map extracting the short source's contribution. -/
  T : Word d → Word p.n → Word x
  len : d+(y+x) = p.length m p.r
  missing : m = .sum → x = 0
  dense : Strong L (y+8*(20*p.precision)) (20*p.precision)
  short : Strong T (x+8*(20*p.precision)) (20*p.precision)
  free : y+8*(20*p.precision) ≤ p.k₁-p.u-20*p.precision
  room : x+8*(20*p.precision) ≤ p.k₂-p.u-20*p.precision

namespace Reads
variable {p : CellCase} {m : Mode} (r : Reads p m)

/-- Concatenate the key, dense read and short read at the prescribed output length. -/
@[expose] def join : Word r.d × Word r.y × Word r.x ≃ Answer p m :=
  ((Equiv.refl _).prodCongr (Fin.appendEquiv r.y r.x)).trans
    ((Fin.appendEquiv r.d _).trans (sameBits r.len))

/-- At fixed key, read both inputs separately for pairs and their sum for sums. -/
@[expose] def atKey (s : Word r.d) (y x : Word p.n) : Answer p m :=
  r.join (s, r.L s y + (if m = .sum then r.L s x else 0), r.T s x)

theorem same (s : Word r.d) (Y : Word p.k₁ → Word p.n) (X : Word p.k₂ → Word p.n)
    (y x y' x') :
    (p.tag m x' = p.tag m x ∧ r.atKey s (Y y') (X x') = r.atKey s (Y y) (X x)) ↔
      r.L s (Y y') = r.L s (Y y) ∧
      p.tag m x' = p.tag m x ∧ r.T s (X x') = r.T s (X x) := by
  simp only [atKey,r.join.injective.eq_iff,Prod.mk.injEq,true_and]
  cases m
  · simp [CellCase.tag]
  simp only [CellCase.tag,ite_true]
  constructor
  · rintro ⟨rfl,h,e⟩
    exact ⟨add_right_cancel h,rfl,e⟩
  rintro ⟨h,rfl,e⟩
  exact ⟨rfl,congrArg (·+_) h,e⟩

end Reads

end PolylogExtractors.Dense.Hashing

end

/-! ## Splitting the loss between the two seeded reads -/

section

namespace PolylogExtractors.Dense.Hashing
open JointCells JointCells.Layout

variable (p : CellCase) (C : ℕ) (m : Mode)

/-- Common key length padded for long reads at precision `V`. -/
abbrev nameBits := (C+100)*V p*readRatio (V p) p.n
/-- Total bits reserved for key, observation and prescribed loss. -/
abbrev slack := nameBits p C + p.u + p.r
/-- Dense read length after deducting all slack for sums or ⌊slack/2⌋ for pairs. -/
abbrev yBits := p.k₁ - (if m = .sum then slack p C else slack p C/2)
/-- Short output length after the remaining pair loss, zero for sums. -/
abbrev xBits := if m = .sum then 0 else p.k₂ - (slack p C - slack p C/2)
/-- Dense read entropy requirement including the 8V extraction loss. -/
abbrev yEnt := yBits p C m + 8*V p
/-- Short read entropy requirement including the 8V extraction loss. -/
abbrev xEnt := xBits p C m + 8*V p

/-- Four-moment parameters with feasible source dimensions and slack within both entropies. -/
structure Sized (p : CellCase) (C : ℕ) : Prop where
  hn : 1 ≤ p.n
  y : p.k₁ ≤ p.n
  x : p.k₂ ≤ p.n
  four : p.H = 4
  small : slack p C ≤ p.small

namespace Sized
variable {p C} (h : Sized p C)

include h

theorem exactV : V p = 10240 * base p := by
  unfold V L CellCase.precision
  rw [h.four,← mul_assoc]
  rfl

theorem high : 1 ≤ V p ∧ scale p.n ≤ V p ∧ p.u+p.r ≤ V p := by
  rw [h.exactV]
  unfold base JointCells.height scale
  omega

omit h in
theorem long : (C+100)*V p ≤ nameBits p C :=
  Nat.le_mul_of_pos_right _ (show 0 < readRatio (V p) p.n by unfold readRatio; omega)

omit h in
theorem wide : 100*V p ≤ nameBits p C :=
  (Nat.mul_le_mul_right _ (by omega : 100 ≤ C+100)).trans long

theorem free : yEnt p C m ≤ p.k₁-p.u-V p ∧ xEnt p C m ≤ p.k₂-p.u-V p := by
  have s := h.small
  have v := h.high
  have d : 100*V p ≤ nameBits p C := wide
  unfold Context.small slack at s
  unfold yEnt xEnt yBits xBits slack
  split <;> omega

theorem length : nameBits p C + (yBits p C m + xBits p C m) = p.length m p.r := by
  have s := h.small
  unfold Context.small slack at s
  cases m <;> simp only [yBits,xBits,slack,Context.length,Context.available,cond] <;>
    split <;> first | contradiction | omega

omit h in
theorem shortfall : p.k₁ ≤ yBits p C m + slack p C := by
  unfold yBits
  split <;> omega

end Sized

end PolylogExtractors.Dense.Hashing

end
