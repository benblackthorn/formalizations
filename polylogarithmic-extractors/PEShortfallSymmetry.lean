module

public import PEPricedGuarantee
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

public section
noncomputable section

/-! # Uniform numerical program for the permutation branch -/

section

open Classical Finset

namespace PolylogExtractors.JointCells
open Real Border
variable {J R L H B : ℕ} {p : CellCase} {m : Mode} {A : Obs p} {a : ℝ}

theorem run {m : Mode} {X : Type} (p : X → CellCase)
    (h : ∀ x, Permit (p x) m) (u w : (x : X) → Word (p x).n) :
    Program (fun x => (p x).n)
      (fun x => registers (((p x).args ++ [(p x).r,(p x).H]) ++ [number (u x), number (w x)]))
      (fun x => number (Sheet.formula m (h x) (u x,w x))) := by
  let N := fun x => (p x).n
  let v := fun x => registers (((p x).args ++ [(p x).r,(p x).H]) ++ [number (u x), number (w x)])
  have b := Bounded.self N
  have f : File N v p := by
    refine ⟨Small.reg 0 (fun _ => rfl) b, Small.reg 1 (fun _ => rfl) ?_,
      Small.reg 2 (fun _ => rfl) ?_, Small.reg 3 (fun _ => rfl) ?_,
      Small.reg 4 (fun _ => rfl) ?_, Small.reg 5 (fun _ => rfl) ?_,
      Small.reg 6 (fun _ => rfl) ?_⟩
    · exact b.of_le fun i => (h i).one
    · exact b.of_le fun i => (h i).two
    · exact b.of_le fun i => (h i).bounds.1
    · exact b.of_le fun i => (h i).bounds.2.1
    · exact b.of_le fun i => (h i).bounds.2.2.1
    exact b.of_le fun i => (h i).bounds.2.2.2
  have l : Program N v (fun x => number (u x)) := .reg 7 (fun _ => rfl) (b.word u)
  have r : Program N v (fun x => number (w x)) := .reg 8 (fun _ => rfl) (b.word w)
  exact f.evaluate h l r

end PolylogExtractors.JointCells

end

/-! ## A uniform bound for the cell law implies extraction for arbitrary sources -/

section

open Classical Finset

namespace PolylogExtractors.Highest
variable {n k l m u ρ : ℕ}

open JointCells
variable {p : CellCase} {mode : Mode} {ε : ℝ}

theorem lift {F : Output p mode} (h₁ : p.k₁ ≤ p.n) (h₂ : p.k₂ ≤ p.n)
    (h : Works p mode F)
    (price : ∀ (A : Obs p) (z : ℝ), Represents p mode A z → z ≤ ε) :
    secure p.toContext mode ε F := by
  intro μ ν A hp hq hA
  cases mode
  · obtain ⟨X,Y,e⟩ := support hp hq h₁ h₂ A (fun x y => F (read .pair x y))
    let B := fun x y => A (X x) (Y y)
    have w := (h X Y B (retained hA X Y)).1
    refine e.trans (le_trans ?_ (price B _ w))
    exact coarsen _ _ (fun x y => (p.tag .pair y,B x y)) _ Prod.snd
  · let out := fun x y => F (read .sum x y)
    constructor
    · obtain ⟨X,Y,e⟩ := support hp hq h₁ h₂ (fun x y => (y,A x y)) out
      let B := fun x y => A (X x) (Y y)
      have w := (h X Y B (retained hA X Y)).1
      refine e.trans (le_trans ?_ (price B _ w))
      exact coarsen _ _ (fun x y => (p.tag .sum y,B x y)) _ (fun z => (Y z.1,z.2))
    · intro he
      obtain ⟨X,Y,e⟩ := support hp hq h₁ h₂ (fun x y => (x,A x y)) out
      let B := fun x y => A (X x) (Y y)
      have w := (h X Y B (retained hA X Y)).2 rfl he
      refine e.trans (le_trans ?_ (price _ _ w))
      exact coarsen _ _ (fun x y => (x,B x y)) _ (fun z => (X z.1,z.2))

end PolylogExtractors.Highest

end

/-! ## Domains for a single program attaining both profile bounds -/

section

open Classical Finset

namespace PolylogExtractors.JointCells
open Real Highest
variable {A C B n k ρ t s : ℕ} {m : Mode} {p : CellCase}

theorem cheaper (h : sufficient A n k ρ t) (hc : s ≤ t) :
    sufficient A n k ρ s := by
  refine ⟨h.1,h.2.imp (fun ht => le_trans ?_ ht) (fun ht => le_trans ?_ ht)⟩
  · exact Nat.mul_le_mul_right _ hc
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)

theorem needed (h : sufficient A n k ρ t) (hk : k ≤ n) :
    t*(ρ+1)^2 ≤ k := by
  rcases h.2 with ht|ht
  · have hv : 1 ≤ scale n := by unfold scale;omega
    exact le_trans (Nat.mul_le_mul_left t (Nat.pow_le_pow_left
      (Nat.add_le_add_left (one_le_pow₀ hv) _) _)) ht
  exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left hk A)).trans ht) (pow_pos h.1 _)

theorem need (h : sufficient A n k ρ t) (hk : k ≤ n) : t ≤ k :=
  (Nat.le_mul_of_pos_right _ (show 0 < (ρ+1)^2 by positivity)).trans (needed h hk)

end PolylogExtractors.JointCells

end

/-! ## In the low-deficit region the permutation fits whenever the seed does -/

section

open Classical Finset

namespace PolylogExtractors.JointCells
open Real Highest
variable {A C B n k ρ t s : ℕ} {m : Mode} {p : CellCase}

theorem room_powers (h : 4 ≤ p.H) :
    p.H * (scale p.n + p.u + p.r) ≤ generalCost p :=
  Nat.mul_le_mul_right _ ((Nat.le_self_pow (by decide : 6 ≠ 0) _).trans
    (Nat.le_mul_of_pos_right _ (Bill.log_pos h)))

theorem low_size (h : 4 ≤ p.H) (ht : p.toContext.lack m ≤ p.H) :
    size p m ≤ generalCost p := by
  let v := scale p.n + p.u + p.r
  let a := Nat.clog 2 (2*p.H)
  have hv : 1+p.r ≤ v := by unfold v scale;omega
  have hh : 1 ≤ p.H := by omega
  have hl : layers p m ≤ a := Nat.clog_mono_right 2 (by omega)
  have ha : 1 ≤ a := Bill.log_pos h
  have hb : bits p m ≤ 2*p.H*v := by
    have hx : p.H ≤ p.H*v := Nat.le_mul_of_pos_right _ (by omega)
    have hy : v ≤ p.H*v := Nat.le_mul_of_pos_left _ hh
    rw [Nat.mul_assoc]
    unfold bits suffix
    omega
  have hs : scale p.n ≤ p.H^2 * a * v :=
    (show scale p.n ≤ v by unfold v;omega).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  have hq := Nat.mul_le_mul (Nat.mul_le_mul_left p.H hb) hl
  unfold generalCost size
  change _ ≤ p.H^6*a*v
  calc
    _ ≤ p.H^2*a*v + p.H*(2*p.H*v)*a := Nat.add_le_add hs hq
    _ = (3*p.H^2)*a*v := by ring
    _ ≤ _ := by
      have he : 3*p.H^2 ≤ p.H^6 := by
        have h₁ : 3 ≤ p.H^4 := (show 3 ≤ p.H by omega).trans (Nat.le_self_pow (by decide) _)
        exact (Nat.mul_le_mul_right _ h₁).trans_eq (pow_add p.H 4 2).symm
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ he)

end PolylogExtractors.JointCells

end

/-! ## Selecting the less expensive theorem by numerical registers -/

section

open Classical Finset

namespace PolylogExtractors.JointCells
open Real Highest
variable {A C B n k ρ t s : ℕ} {m : Mode} {p : CellCase}

@[expose] def pickCost (p : CellCase) (m : Mode) := 2^72 * permCost p m

namespace Screen
variable (h : Screen A C p m)
include h

theorem pixel (he : pickCost p m ≤ p.small) : Permit p m :=
  ⟨h.len,h.one,h.two,h.four,h.dvd,he⟩

theorem upper : p.small ≤ p.n := (min_le_left _ _).trans h.one

theorem main (hc : 2^72 ≤ C) (he : ¬ pickCost p m ≤ p.small) :
    sufficient A p.n p.small p.ρ (C*generalCost p) :=
  h.fits.resolve_right fun ht => he ((Nat.mul_le_mul_right _ hc).trans ht)

theorem far (hc : 2^72 ≤ C) (he : ¬ pickCost p m ≤ p.small) :
    p.H < p.toContext.lack m := by
  by_contra! ht
  have hr := needed (h.main hc he) h.upper
  apply he
  unfold pickCost permCost
  rw [Nat.mul_comm ((p.ρ+1)^2),← Nat.mul_assoc]
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hc (low_size h.four ht))) hr

theorem bounds (hc : 2^72 ≤ C) :
    p.u ≤ p.n ∧ p.ρ ≤ p.n ∧ p.r ≤ p.n ∧ p.H ≤ p.n := by
  by_cases he : pickCost p m ≤ p.small
  · exact (h.pixel he).bounds
  have hv : 1 ≤ C := le_trans (by decide) hc
  have hs := (Nat.le_mul_of_pos_left (generalCost p) hv)
  have hp := (room_powers h.four).trans hs
  have hw : 1 ≤ scale p.n := by unfold scale;omega
  have hh := h.four
  have ht := needed (h.main hc he) h.upper
  have hz := (need (h.main hc he) h.upper).trans h.upper
  have hm := hp.trans hz
  have hl := (Nat.le_mul_of_pos_left (scale p.n+p.u+p.r)
    (show 0 < p.H by omega)).trans hm
  have hH := (Nat.le_mul_of_pos_right p.H (show 0 < scale p.n+p.u+p.r by omega)).trans hm
  have hx := (Nat.le_self_pow (by decide : 2 ≠ 0) (p.ρ+1)).trans
    ((Nat.le_mul_of_pos_left _ (show 0 < C * generalCost p by
      exact lt_of_lt_of_le (by positivity) hp)).trans (ht.trans h.upper))
  omega

end Screen

end PolylogExtractors.JointCells

end

/-! ## Computing the branch predicate from the calling registers -/

section

open Classical Finset

namespace PolylogExtractors.JointCells
open Real Highest
variable {A C B n k ρ t s : ℕ} {m : Mode} {p : CellCase}

namespace File
variable {X : Type} {N : X → ℕ} {v : X → ℕ → ℕ} {w : X → CellCase}

theorem estimate_cost (h : File N v w) (m : Mode) :
    Small N v (fun i => pickCost (w i) m) := by
  have hb := (Small.const 1).add ((h.suffix_cost m).sub (h.H.log (by decide : 1 < 2)))
  have hs := h.n.scale.add ((h.H.mul hb).mul (h.layers_cost m))
  have hr := h.rho.add (.const 1)
  have ht : Small N v (fun i => ((w i).ρ+1)^2) :=
    (hr.mul hr).agree fun _ => (sq _).symm
  exact (Small.const _).mul (ht.mul hs)

theorem sm (h : File N v w) : Small N v (fun i => (w i).small) :=
  (h.x.sub (h.x.sub h.y)).agree fun x => by unfold Context.small;omega
end File

theorem input_costs (hc : 2^72 ≤ C) {X : Type} (w : X → CellCase)
    (h : ∀ x, Screen A C (w x) m) (u v : (x : X) → Word (w x).n) :
    File (fun x => (w x).n)
      (fun x => registers (((w x).args ++ [(w x).r,(w x).H]) ++
        [number (u x),number (v x)])) w := by
  have b := PolylogExtractors.Bounded.self (fun x => (w x).n)
  refine ⟨Small.reg 0 (fun _ => rfl) b,Small.reg 1 (fun _ => rfl) ?_,
    Small.reg 2 (fun _ => rfl) ?_, Small.reg 3 (fun _ => rfl) ?_,
    Small.reg 4 (fun _ => rfl) ?_, Small.reg 5 (fun _ => rfl) ?_,
    Small.reg 6 (fun _ => rfl) ?_⟩
  · exact b.of_le fun i => (h i).one
  · exact b.of_le fun i => (h i).two
  · exact b.of_le fun i => ((h i).bounds hc).1
  · exact b.of_le fun i => ((h i).bounds hc).2.1
  · exact b.of_le fun i => ((h i).bounds hc).2.2.1
  exact b.of_le fun i => ((h i).bounds hc).2.2.2

end PolylogExtractors.JointCells

end

/-! ## One function attains both profile estimates for every admissible tuple -/

section

open Classical Finset

namespace PolylogExtractors.JointCells
open Real Highest
variable {A C B n k ρ t s : ℕ} {m : Mode} {p : CellCase}

abbrev Allowed (A C : ℕ) (m : Mode) := {p : CellCase // Screen A C p m}
abbrev Renderer (A B : ℕ) (m : Mode) := (i : Domain A B) → Output i.val m

variable (hc : 2^72 ≤ C) (hr : B ≤ C)

@[expose] def fallback (hc : 2^72 ≤ C) (hr : B ≤ C) (i : Allowed A C m)
    (e : ¬ pickCost i.val m ≤ i.val.small) : Domain A B :=
  ⟨i.val,i.property.len,i.property.one,i.property.two,i.property.four,i.property.dvd,
    cheaper (i.property.main hc e) (Nat.mul_le_mul_right _ hr)⟩

@[expose] def route (hc : 2^72 ≤ C) (hr : B ≤ C)
    (F : Renderer A B m) (i : Allowed A C m) : Output i.val m :=
  if h : pickCost i.val m ≤ i.val.small then Sheet.formula m (i.property.pixel h)
  else F (fallback hc hr i h)

theorem route_good (F : Renderer A B m)
    (hg : ∀ i : Domain A B, i.val.u+i.val.r ≤ i.val.small ∧ Works i.val m (F i))
    (i : Allowed A C m) :
    i.val.u+i.val.r ≤ i.val.small ∧
      ∀ b : Bool, (b = true → min (volume i.val m) (128*2^i.val.r) ≤ i.val.H) →
        secure i.val.toContext m (Profile i.val m + fee b i.val.H (load i.val))
          (route hc hr F i) := by
  unfold route
  by_cases h : pickCost i.val m ≤ i.val.small
  · simp only [h,↓reduceDIte]
    exact ⟨(i.property.pixel h).retained,Sheet.estimate (i.property.pixel h)⟩
  · simp only [h,↓reduceDIte]
    obtain ⟨ht,hg⟩ := hg (fallback hc hr i h)
    refine ⟨ht,?_⟩
    intro b hh
    exact Highest.lift (p:=i.val) i.property.one i.property.two hg
      (fun _ _ e => e.curve i.property.four i.property.dvd b hh (i.property.far hc h))

end PolylogExtractors.JointCells

end

/-! ## A uniform explicit map for the entire finite and limiting profile -/

section

open Classical Finset

namespace PolylogExtractors.JointCells
open Real Highest
variable {A C B n k ρ t s : ℕ} {m : Mode} {p : CellCase}

theorem curve_of (h : Construction A) : Curve A := by
  obtain ⟨B,_,f⟩ := h
  let C := 2^72 + B
  have hc : 2^72 ≤ C := Nat.le_add_right _ _
  have hr : B ≤ C := Nat.le_add_left _ _
  refine ⟨C,le_trans (by decide) hc,?_⟩
  intro m
  obtain ⟨F,hg,hf⟩ := f m
  refine ⟨route hc hr (m := m) F,route_good hc hr F hg,?_⟩
  let X := Calls (fun i : Allowed A C m => i.val.n)
  have file := input_costs hc (X:=X) (fun z => z.1.val) (fun z => z.1.property)
    (fun z => z.2.1) (fun z => z.2.2)
  apply Program.promisedLE (file.estimate_cost m).p file.sm.p
  · let Y := {z : X // pickCost z.1.val m ≤ z.1.val.small}
    refine Program.agree (run (X:=Y) (m:=m) (fun z => z.val.1.val)
      (fun z => z.val.1.property.pixel z.property)
      (fun z => z.val.2.1) (fun z => z.val.2.2)) ?_
    intro z
    simp only [route,z.property,↓reduceDIte]
  let Z := {z : X // ¬ pickCost z.1.val m ≤ z.1.val.small}
  refine Program.agree (hf.lift (fun z : Z => ⟨fallback hc hr z.val.1 z.property,z.val.2⟩)
    0 (PolylogExtractors.Bounded.self _) (fun _ _ => rfl)) ?_
  intro z
  simp only [route,z.property,↓reduceDIte]

  rfl

end PolylogExtractors.JointCells

end

/-! ## Symmetric logarithmic estimate around a half-integer -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

open Real

/-- The product on the two sides of the midpoint is at most its square. -/
theorem symmetric_log {x : ℝ} (h : 0 < x) :
    (x+1)*log (x+1)-x*log x ≤ 1+log (x+1/2) := by
  let m := x+1/2
  let f (t : ℝ) := (m+t)*log (m+t) - (m-t)*log (m-t) - 2*t*(1+log m)
  have hm : 0 < m := by dsimp [m]; positivity
  have d (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) (1/2)) :
      HasDerivAt f (log (m+t)+log (m-t)-2*log m) t := by
    have a : 0 < m+t := by linarith [ht.1]
    have b : 0 < m-t := by dsimp [m]; linarith [ht.2]
    have i := (hasDerivAt_id' t).const_add m
    have j := (hasDerivAt_id' t).const_sub m
    have z := ((i.mul (i.log a.ne')).sub (j.mul (j.log b.ne'))).sub
      (((hasDerivAt_id' t).const_mul 2).mul_const (1+log m))
    convert z using 1
    field_simp
    ring
  have r : AntitoneOn f (Set.Icc 0 (1/2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t ht => (d t ht).continuousAt.continuousWithinAt)
      (fun t ht => (d t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have v : t ∈ Set.Icc (0:ℝ) (1/2) := interior_subset ht
    have a : 0 < m+t := by linarith [v.1]
    have b : 0 < m-t := by dsimp [m]; linarith [v.2]
    rw [(d t v).deriv,sub_nonpos,← log_mul a.ne' b.ne',← Nat.cast_ofNat (R := ℝ) (n := 2),
      ← log_pow]
    exact log_le_log (by positivity) (by nlinarith [sq_nonneg t])
  have z := r (Set.left_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ 1/2))
    (Set.right_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ 1/2)) (by norm_num)
  simp only [f,m,show x+1/2+1/2 = x+1 by ring,add_sub_cancel_right,add_zero,sub_zero,
    sub_self,mul_zero,zero_mul] at z
  linarith

end PolylogExtractors.Shortfall

end
