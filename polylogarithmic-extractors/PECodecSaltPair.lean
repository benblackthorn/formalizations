module

public import PECodecJointMarker

public section
noncomputable section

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

abbrev Pair (j : ℕ) := K j × K j
abbrev Sent (j : ℕ) := K j × K j × Bool
abbrev Both (j : ℕ) := Sent j × Sent j

@[expose] def project (e : Word d ≃ Draw j) (m : Option (Word d)) (z : Word d) : Pair j :=
  ((e z).1, (e (m.getD z)).1)

@[expose] def sent (f : X → X) (u : X → K j → K j) (i : Pair j) (x : X) : Sent j :=
  (u x (nz i.1),u (f x) (nz i.2),decide (f x = x))

@[expose] def board (f : X → X) (g : Y → Y)
    (u : X → K j → K j) (v : Y → K j → K j) (i : Pair j) (x : X) (y : Y) : Both j :=
  (sent f u i x,sent g v i y)

@[expose] def value (e : Word d ≃ Draw j) (z : Word d) (a b : K j) :=
  (e z).2.1 + nz (e z).2.2 * (a+b)

@[expose] def observed (e : Word d ≃ Draw j) (T : Y → Option (K j) → K j → ℝ)
    (b : Both j) (y : Y) (m : Option (Word d)) (z : Word d) :=
  let state := if b.1.2.2 && b.2.2.2 then none
    else some (value e (m.getD z) b.1.2.1 b.2.2.1)
  T y state (value e z b.1.1 b.2.1)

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
