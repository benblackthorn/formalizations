module

public import PEExpandedMass

public section
noncomputable section

/-! # Paying for the words and the observation levels just once -/

section

namespace PolylogExtractors.Expanded
open Classical Finset PolylogExtractors.Dense Dense.Binary
open JointChanges (Plan)

variable {p : Plan} {R G D m k t l : ℕ} {I J X Y : Type}
  [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I] [Fintype J]
  {μ : X → ℝ} {η : Y → ℝ} {P : J → X → Y → Prop}
  {a : X → Word p.n} {b : Y → Word p.n}
  {f : I → X → Word p.n} {g : I → Word p.n → Word p.n}
  {S : Set (Word p.n)} {T : Set Y}

theorem Budget.bias (h : Budget p R G D m k)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hg : ∀ i, Dense.Seed.RationalOn (menu p.n R) D S (g i))
    (ht : ∀ y ∈ T, b y ∈ S) (hy : ∀ y, η y ≠ 0 → y ∈ T)
    (hμ : Source μ (p.m/4)) (hη : Source η k)
    (hi : Fintype.card I ≤ p.need.R) (hj : Fintype.card J ≤ 2)
    (hp : ∀ j, Level (P j) T p.ρ) :
    let H := Dense.Seed.many R p.e D m
    Spectrum.Bias (fun x y => if ∀ j, P j x y then
      if ∀ i, f i x + g i (b y) ≠ a x+b y then μ x*η y else 0 else 0)
      (fun x y => Dense.Seed.pack (H (a x+b y)) (fun i => H (f i x+g i (b y))))
      none (1/2^((Fintype.card I+1)*p.e+p.a₀)) := by
  have raw := Dense.Seed.many_bias (F:=f) (a:=a) (b:=b) (g:=g) (D:=D) (R:=R)
    (h:=p.m/4) (k:=k) (S:=S) (d:=p.e) (m:=m) (A:=tested p+1) (G:=G)
    ha hb hg (fun y e => ht y (hy y e)) hμ hη
    h.power h.width h.room ((Nat.mul_le_mul_right _ hi).trans_lt h.points)
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right hi 1)))).trans h.degree)
  have v := (raw.mono (h.loss hi)).factors (by positivity) hp (by
    intro x y e
    have hz := not_not.mp (mt (hy y) e)
    simp [hz])
  apply v.mono
  apply History.Schedule.scaled_fee
  have j := Nat.mul_le_mul_right p.ρ hj
  have i := Nat.mul_le_mul_right p.e (Nat.add_le_add_right hi 1)
  unfold tested
  omega

end PolylogExtractors.Expanded

end

/-! ## Averaging signed comparisons over the original dense support -/

section

namespace PolylogExtractors.Expanded
open Classical Finset PolylogExtractors.Dense

variable {k l t a : ℕ} {d : ℝ}

/-- Tests bounded by two include a difference of two signed tests. -/
theorem blend (c : Word l → Word t) (F : Word l → ℝ)
    (hc : t+(k+(a+1)) ≤ l) (hw : ∀ y, |F y| ≤ 2) (hd : 1 ≤ d)
    (H : ∀ i η, Source η k → (∀ y, η y ≠ 0 → c y = i) →
      |∑ y, η y * F y| ≤ d*(1/2^a)) :
    |avg F| ≤ d*(2*(1/(2:ℝ)^a)) := by
  have h : Fintype.card (Word t) * 2^(k+(a+1)) ≤ 2^l := by
    simpa [Word,ZMod.card,pow_add] using (Nat.pow_le_pow_right (by decide : 0 < 2) hc)
  have e := by_part c (fun y => F y/2) h (fun y => by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hw y]) (show 0 ≤ d*(1/2^a)/2 by
      have : 0 ≤ d := by linarith
      positivity)
    (fun i η he hv => by
      simp only [← mul_div_assoc,← sum_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      rw [mul_div_assoc d]
      exact div_le_div_of_nonneg_right (H i η he hv) (by norm_num))
  rw [Avg.div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),pow_succ] at e
  have b := mul_le_mul_of_nonneg_right hd (show 0 ≤ 1/(2:ℝ)^a by positivity)
  rw [div_mul_eq_div_div] at e
  linarith only [e,b]

end PolylogExtractors.Expanded

end

/-! ## Dense tests on each class of the second input -/

section

namespace PolylogExtractors.Expanded.Experiment
open Classical Finset PolylogExtractors.Dense Dense.Binary Tables

structure Access (q : Experiment) (R G D m k : ℕ) {t : ℕ}
    (c : Word q.ky → Word t) : Prop extends Basic q where
  size : Budget q.p R G D m k
  ample : t+(k+(q.p.a₀+1)) ≤ q.ky
  levels : OnParts c q.A q.p.ρ
  maps : ∀ i j, Dense.Seed.RationalOn (menu q.p.n R) D (q.Y '' {y | c y = i}) (q.g j)
  seed : q.G = Dense.Seed.many R q.p.e D m

variable {q : Experiment} {R G D m k t : ℕ} {c : Word q.ky → Word t}
  {I J X : Type} [Fintype X] [Fintype I] [DecidableEq I] [Fintype J]

theorem Access.bias (h : Access q R G D m k c)
    {u : X → Word q.p.n} (hu : Function.Injective u)
    {μ : X → ℝ} {η : Word q.ky → ℝ} {i : Word t}
    (hx : Source μ (q.p.m/4)) (hy : Source η k) (hi : ∀ y, η y ≠ 0 → c y = i)
    {P : J → X → Word q.ky → Prop} (hp : ∀ j, Level (P j) {y | c y = i} q.p.ρ)
    (f : I → X → Word q.p.n) (g : I → Word q.p.n → Word q.p.n)
    (hg : ∀ j, g j = id ∨ ∃ l, g j = q.g l)
    (e : Fintype.card I ≤ q.p.need.R) (z : Fintype.card J ≤ 2) :
    Spectrum.Bias (fun x y => if ∀ j, P j x y then
      if ∀ j, f j x + g j (q.Y y) ≠ u x + q.Y y then μ x*η y else 0 else 0)
      (fun x y => Dense.Seed.pack (q.G (u x + q.Y y))
        (fun j => q.G (f j x + g j (q.Y y))))
      none (1/2^((Fintype.card I+1)*q.p.e+q.p.a₀)) := by
  rw [h.seed]
  refine h.size.bias (P:=P) (f:=f) (g:=g) (S:=q.Y '' {y | c y = i})
    hu h.injY ?_ (fun y hy => ⟨y,hy,rfl⟩) hi hx hy e z hp
  intro j
  rcases hg j with a|⟨l,a⟩
  · rw [a]
    exact Expanded.identity _ _ h.size.room.positive
  rw [a]
  exact h.maps i l

end PolylogExtractors.Expanded.Experiment

end

/-! ## Only the original right substitutions occur in every graph test -/

section

namespace PolylogExtractors.Expanded.Experiment
open Classical Finset PolylogExtractors.Dense Dense.Binary Tables

variable {q : Experiment} {R G D m k t : ℕ} {c : Word q.ky → Word t}
  {ι A : Type} [Fintype ι] [Nonempty A] (a : q.Label) (s : q.Ω) (P : ι → ι → Prop)
  (u : ι) (z : ∀ j, P u j) (l : Fintype.card ι ≤ 2)
  (F : Word q.ky → (Others u → Word q.p.e) → ℝ) (v : ∀ y, Weight (F y))

@[expose] def rivalFn (j : q.Raw a u) : Word q.p.n → Word q.p.n :=
  Sum.elim (fun _ => id) (fun j => q.g j.2.val) j

omit [Fintype ι] in
theorem rivals (j : q.Raw a u) :
    rivalFn a u j = id ∨ ∃ l, rivalFn a u j = q.g l := by
  rcases j with j|j
  · exact .inl rfl
  exact .inr ⟨_,rfl⟩

omit [Fintype ι] in
theorem rival_value (y : Word q.ky) (j : q.Raw a u) :
    q.recordR a u y j = rivalFn a u j (q.Y y) := by cases j <;> rfl

theorem rearrange (p q r s : Prop) [Decidable p] [Decidable q] [Decidable r] [Decidable s]
    (x y z : ℝ) :
    x * y * (if p ∧ q ∧ r ∧ s then z else 0) =
    if r then if q then (if p then (if s then x*y else 0) else 0)*z else 0 else 0 := by
  by_cases a : p <;> by_cases b : q <;> by_cases c : r <;> simp [a,b,c,ite_mul]

include z in
theorem weights (h : q.Basic) (x : ι → Word q.p.k) (ix : Function.Injective x)
    (y : Word q.ky) (μ η : ℝ) :
    μ * η * q.tap a s P u F x y =
      if ∀ j ∈ q.guards a P, q.guardL a x j ≠ q.guardR a y j then
        if q.markL a x = q.markR (ι := ι) a y then
          (if ∀ j, q.A (x j) y = a.1 then
            if ∀ j, q.recordL a u x j + rivalFn a u j (q.Y y) ≠ q.X (x u)+q.Y y
            then μ*η else 0 else 0) *
          let T := q.testAnswer a s u F y
            (fun j => q.G (q.recordL a u x j + rivalFn a u j (q.Y y)))
          T (q.G (q.X (x u)+q.Y y)) - avg T
        else 0 else 0 := by
  rw [transfer h a s P u z F x ix y]
  simp only [rival_value]
  rw [rearrange]

end PolylogExtractors.Expanded.Experiment

end
