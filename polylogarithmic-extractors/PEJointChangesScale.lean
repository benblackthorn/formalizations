module

public import PEJointChangesWidths

public section
noncomputable section

/-! # Requests for the short seed and the long linear read -/

namespace PolylogExtractors.Disclosure

theorem ambient_bounds (mode : Mode) (n : ℕ) :
    n ≤ ambient mode n ∧ ambient mode n ≤ n + n := by
  cases mode <;> simp [ambient]

end PolylogExtractors.Disclosure

section

open Classical Finset
namespace PolylogExtractors.JointChanges

open Plan JointCells

variable {A : ℕ} {kit : Kit A} {p : Plan}

@[expose] def Fits (kit : Kit A) (p : Plan) : Prop :=
  p.Setup ∧ sufficient A p.n (p.m/4) p.ρ (kit.J * p.need.price) ∧
    kit.C*(p.u+3)*readRatio (p.u+3) (p.m-3*p.u) ≤ p.d

namespace Fits

theorem dim (h : Fits kit p) : 1 ≤ p.n ∧ p.k ≤ p.n := by
  have m : p.v.n ≤ p.n := (Disclosure.ambient_bounds p.mode p.v.n).1
  exact ⟨h.1.dim.trans m,h.1.cap.trans m⟩

@[expose] def request (h : Fits kit p) : JointCases A kit.J :=
  ⟨p.need,h.dim.1,by
    have := h.1.sizes
    change 1 ≤ p.a₀
    exact Nat.one_le_iff_ne_zero.mpr (by unfold a₀; have z : 0 < p.e := (by omega); positivity),
    by have := h.1.sizes; change 1 ≤ p.e; omega,
    by have := h.1.valid_m; have := h.dim; change p.m/4 ≤ p.n; omega,h.2.1⟩

@[expose] def long (h : Fits kit p) : LongRequest :=
  ⟨⟨p.n,p.m-3*p.u,p.u+3,h.dim.1,by have := h.dim; have := h.1.valid_m; omega,by omega⟩,
    by change scale p.n ≤ p.u+3; unfold Plan.u Plan.B; omega,
    by
      have := h.1.ordered
      have := h.1.width
      change 8*(p.u+3) ≤ p.m-3*p.u
      have := h.1.sizes
      omega⟩

@[expose] def prefixHash (h : Fits kit p) (a : Bool) (s : Word p.d) (x : Word p.n) :
    Word (p.m+a.toNat-p.d) := window _ 0 (kit.late.padded h.long p.d s x)

theorem prefix_strong (h : Fits kit p) (a : Bool) :
    Strong (h.prefixHash a) (p.m-3*p.u) (p.u+3) := by
  have j := kit.late.padded_law (i := h.long) (d := p.d) h.2.2
  refine ⟨fun s x y => ?_,Readout.prefix_sound j.2 ?_⟩
  · exact (congrArg (window (p.m+a.toNat-p.d) 0) (j.1 s x y)).trans (Window.add _ _ _ _)
  change p.m+a.toNat-p.d ≤ p.m-3*p.u-8*(p.u+3)
  have := h.1.width
  have := Bool.toNat_le a
  have u := p.basic
  unfold Plan.u at *
  omega

end Fits

end PolylogExtractors.JointChanges

end

/-! ## Retaining observation levels after separate substitutions -/

section

open Classical Finset
namespace PolylogExtractors.JointChanges.Compare

variable (p : Seed) {G : Word p.n → Word p.d} {I : Type} [Fintype I]
    {μ ν : Word p.n → ℝ}

@[expose] def Gate (B : Word p.n → Word p.n → Prop) : Prop :=
  ∃ j : ℕ, j ≤ p.R+1 ∧ ∃ C : Fin j → Word p.n → Word p.n → Prop,
    (∀ i, ∃ z, 4 ≤ z ∧ z ≤ scale p.n+p.a+p.d ∧
      LevelTest (fun x y => sign (C i x y)) p.ρ z) ∧
    ∀ x y, B x y ↔ ∀ i, C i x y

theorem single {z : ℕ} (B : Word p.n → Word p.n → Prop)
    (l : 4 ≤ z) (r : z ≤ scale p.n+p.a+p.d)
    (h : LevelTest (fun x y => sign (B x y)) p.ρ z) : Gate p B :=
  ⟨1,by omega,fun _ => B,fun _ => ⟨z,l,r,h⟩,fun _ _ => by simp⟩

open Tables

theorem test (h : p.joint G) (a : Source μ p.k) (b : Source ν p.k)
    (c : Fintype.card I ≤ p.R) (f g : I → Word p.n → Word p.n)
    {T : Word p.n → (I → Word p.d) → Word p.d → ℝ}
    (t : ∀ y w, Weight (T y w)) (B : Word p.n → Word p.n → Prop)
    [∀ x y, Decidable (B x y)] (rank : Gate p B) :
    Rect (fun x y => if B x y then μ x * ν y * changeView p G f g T x y else 0)
      (2*(1/2^p.a)) := by
  intro u v l r
  let e := Fintype.equivFin I
  let F := fun i => f (e.symm i)
  let H := fun i => g (e.symm i)
  let V := fun z : Word p.n × (Fin (Fintype.card I) → Word p.d) =>
    fun w => v z.1 * T z.1 (fun i => z.2 (e i)) w
  have tv (z w) : |V z w| ≤ 1 := by
    rw [show V z w = _ from rfl,abs_mul]
    exact (mul_le_mul (r _) (t _ _ _) (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
  have estimate (W : Word p.n → Word p.n → ℝ) (test : ProductTest W p.ρ
    (scale p.n+p.a+p.d) (p.R+1)) :
      |∑ x, ∑ y, u x * v y * (W x y * (μ x * ν y * changeView p G f g T x y))| ≤
        2*(1/2^p.a) := by
    have m := (Replace.signed _ _ _ _ _ (T := V) tv).trans
      (mul_le_mul_of_nonneg_left (h μ ν a b _ c F H W u test l).1 (show (0:ℝ) ≤ 2 by norm_num))
    refine (le_of_eq ?_).trans m
    congr 1
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have z : distinct F H x y ↔ ∀ i, f i x + g i y ≠ x+y := by
      constructor
      · exact fun j i => by simpa [changed,F,H] using j (e i)
      · exact fun j i => j _
    simp only [changeView, V, other, changed, F, H, Equiv.symm_apply_apply, Avg.cmul]
    change _ = μ x * ν y * ((if distinct F H x y then W x y else 0)*u x) * _
    rw [z]
    split <;> ring
  obtain ⟨j,card,C,tC,eq⟩ := rank
  apply le_trans _ (JointCells.conjunction C
    (fun x y => u x * v y * (μ x * ν y * changeView p G f g T x y))
    card tC (fun W w => by simpa only [mul_left_comm] using estimate W w))
  apply le_of_eq
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hB : B x y <;> simp [hB,← eq]

end PolylogExtractors.JointChanges.Compare

end

/-! ## Unnormalized comparison on a graph with several observation levels -/

section

open Classical Finset
namespace PolylogExtractors.JointChanges.Compare

open Tables
variable {A X Y I : Type} {n m k d : ℕ}

variable [Nonempty A] [Fintype I] {J U : Type} [Fintype U] [DecidableEq U]

/-- Use the full fibers for the entropy bound. Once a representative `σ` is chosen
    for each fiber, test the event `C` on that representative and the recovered row.
    Only the inequalities cost a factor of two each. -/
theorem graph (p : Seed) {G : Word p.n → Word p.d}
    (h : p.joint G) (Y : Word m → Word p.n) (hy : Function.Injective Y) (ycap : p.k ≤ m)
    (S : Finset A) (π : A → Word p.n) {B : ℝ} (b0 : 0 ≤ B)
    (b : ∀ x, ((S.filter (fun a => π a = x)).card:ℝ) ≤ B)
    (c : Fintype.card I ≤ p.R) (f : I → A → Word p.n) (g : I → Word m → Word p.n)
    (L : A → U) (R : Word m → U) (D : Finset J)
    (l : J → A → Word p.n) (r : J → Word m → Word p.n)
    (T : Word m → (I → Word p.d) → Word p.d → ℝ) (t : ∀ y w, Weight (T y w))
    (C : A → Word m → Prop) [∀ a y, Decidable (C a y)]
    (rank : ∀ (σ : Word p.n → A) (Z : Word p.n → Word m),
      Gate p (fun x y => C (σ x) (Z y)))
    (F : A → Word m → ℝ) (u : ∀ a ∈ S, ∀ y, |F a y| ≤ 1)
    (v : ∀ a ∈ S, ∀ y, F a y =
      if C a y ∧ L a = R y ∧ (∀ j ∈ D, l j a ≠ r j y) ∧
          ∀ i, f i a + g i y ≠ π a + Y y then
        let w := T y (fun i => G (f i a + g i y))
        w (G (π a + Y y)) - avg w
      else 0) :
    |∑ a ∈ S, avg (F a)| ≤ 2^p.k*B + S.card*(2^D.card*(2*(1/2^p.a))) := by
  refine bound (k := p.k) S π b0 (by positivity) (fun a => avg (F a)) b
    (fun a ha => (Avg.abs_le _).trans (Avg.le (u a ha))) ?_
  intro μ hm σ hs
  let Z := Function.invFun Y
  have zy : ∀ y, Z (Y y) = y := Function.leftInverse_invFun hy
  let P := fun i x => f i (σ x)
  let Q := fun i y => g i (Z y)
  let V := fun y => T (Z y)
  let ν := marginalLaw (fair m) Y
  have d := (Compare.test p h hm (Ordered.image_source _ hy ycap) c P Q (T := V)
    (fun _ => t _) (fun x y => C (σ x) (Z y)) (rank σ Z)).eq (L ∘ σ) (R ∘ Z)
  have a := (d.avoid D (fun j => l j ∘ σ) (fun j => r j ∘ Z)).plain
  refine (le_of_eq ?_).trans a
  congr 1
  apply sum_congr rfl
  intro x _
  let W := fun y => if C (σ x) (Z y) ∧ L (σ x) = R (Z y) ∧ (∀ j ∈ D, l j (σ x) ≠ r j (Z y))
    then changeView p G P Q V x y else 0
  trans ∑ y, μ x * (ν y * W y)
  · rw [← mul_sum,Ordered.uniform_pull]
    by_cases e : μ x = 0
    · rw [e,zero_mul,zero_mul]
    obtain ⟨f',x'⟩ := hs x e
    congr 1
    apply Avg.cong
    intro y
    rw [v _ f' y,x']
    simp only [W,changeView,P,Q,V,zy,ite_and]
  apply sum_congr rfl
  intro y _
  simp only [Function.comp_apply,W,ν]
  by_cases i : C (σ x) (Z y) <;> by_cases j : L (σ x) = R (Z y) <;>
    simp [i,j,mul_ite,mul_assoc]

end PolylogExtractors.JointChanges.Compare

end

section

open Classical Finset
namespace PolylogExtractors.JointChanges

abbrev Plan.width (p : Plan) (_s : p.Code) := p.d

end PolylogExtractors.JointChanges

end

/-! ## Uniform precision for lists of up to n changes -/

section

open Classical Finset
namespace PolylogExtractors.JointChanges.Plan.Setup

variable {v : Plan}

theorem count (h : v.Setup) : (v.t:ℝ)+1 ≤ 2^v.B := by
  have m := h.many.trans (show v.n ≤ 2*v.n by omega)
  exact_mod_cast m.trans ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) (show Nat.clog 2 (2*v.n) ≤ v.B by unfold B scale; omega)))

theorem roundoff (h : v.Setup) : v.δ * ((v.t:ℝ)+1) * 10^30 ≤ v.eps^2 := by
  have j := v.basic
  have u := v.precision
  apply le_trans (b := v.δ * 2^v.B * 2^100)
  · exact mul_le_mul (mul_le_mul_of_nonneg_left h.count u.le) (by norm_num)
      (by norm_num) (by positivity)
  change 1/2^v.u * 2^v.B * 2^100 ≤ (1/(2:ℝ)^v.b)^2
  field_simp
  simp only [← pow_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by unfold Plan.u; omega)

theorem small (h : v.Setup) : v.δ * ((v.t:ℝ)+1) ≤ 1/10^30 := by
  have a := h.roundoff.trans (pow_le_one₀ v.eps_pos.le v.eps_le_one)
  exact (le_div_iff₀ (by norm_num)).mpr a

theorem smaller (h : v.Setup) : v.δ ≤ 1/10^30 :=
  (le_mul_of_one_le_right v.precision.le (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans h.small

theorem deep (h : v.Setup) : (v.t:ℝ) / 2^v.m ≤ v.δ := by
  have i := h.sizes
  have j := v.basic
  have t := (le_add_of_nonneg_right zero_le_one).trans h.count
  rw [δ,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply le_trans (mul_le_mul_of_nonneg_right t (by positivity))
  rw [← pow_add]
  have := h.width
  unfold Plan.u at *
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem increment_pos (h : v.Setup) : 0 < v.increment := by
  have p : (0:ℝ) < v.t := by exact_mod_cast h.changes
  exact div_pos (by linarith [h.eps_bound]) p

theorem increment_mul (h : v.Setup) : v.increment * v.t = 1-v.eps := by
  have p : (0:ℝ) < v.t := by exact_mod_cast h.changes
  exact div_mul_cancel₀ _ p.ne'

theorem preferred_half (h : v.Setup) : 1/2 ≤ v.preferred := by
  unfold preferred ListCase.preferred
  linarith [h.eps_bound,h.increment_pos]

end PolylogExtractors.JointChanges.Plan.Setup

end
