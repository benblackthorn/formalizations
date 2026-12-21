module

public import PESharpBudget

public section
noncomputable section

/-! # The cost hypothesis leaves the requisite slack for the lower bound -/

section

open Classical Finset

namespace PolylogExtractors.Maximum
open Real JointCells Highest
variable {A C B : ℕ} {m : Mode} {p : Goal}

theorem factor (c : 1 ≤ C) : 2 ≤ C*rate precision :=
  (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ c)

theorem room (hc : 2 ≤ C) (h : p.standard A C m) :
    p.u+p.r+24 ≤ p.small ∧ p.ρ ≤ p.n := by
  have hb : p.small ≤ p.n := (min_le_left _ _).trans h.2.1
  have hw : 20 ≤ scale p.n := Nat.le_add_right _ _
  have he : C*(scale p.n+p.u+p.r)*(p.ρ+1)^2 ≤ p.small := by
    rcases h.2.2.2 with h|h
    · exact needed h hb
    rw [Nat.mul_assoc,Nat.mul_comm (scale p.n+p.u+p.r)]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.le_add_left _ _) _) _))).trans h
  have hr : C*(scale p.n+p.u+p.r) ≤ p.small :=
    (Nat.le_mul_of_pos_right _ (by positivity)).trans he
  have hv := (Nat.mul_le_mul_right (scale p.n+p.u+p.r) hc).trans hr
  have hy : p.ρ+1 ≤ p.small :=
    ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega)))).trans he
  omega

theorem minimum (h : p.u+p.r+24 ≤ p.small) :
    24 ≤ p.k₁ ∧ 24 ≤ p.k₂ ∧ p.u+p.r ≤ p.available m := by
  unfold Context.small at h
  cases m <;> simp only [Context.available] <;> omega

end PolylogExtractors.Maximum

end

/-! ## Families of constructions with a common input format -/

section

open Classical Finset

namespace PolylogExtractors.Maximum
open Highest
variable {A C : ℕ} {m : Mode} {T P Q : Goal → Prop} {L : Goal → ℕ}

abbrev Inputs (T : Goal → Prop) := Calls (fun i : Subtype T => i.val.n)
abbrev width (z : Inputs T) := z.1.val.n
abbrev tape (z : Inputs T) :=
  registers (z.1.val.data ++ [number z.2.1,number z.2.2])

abbrev Attain (T : Goal → Prop) (m : Mode) (L : Goal → ℕ) :=
  Construct (fun i : Subtype T => i.val.n) (fun i => L i.val) (fun i => i.val.data)
    (fun i F => i.val.u+i.val.r+24 ≤ i.val.small ∧ withError i.val m F)

theorem Attain.resize {M : Goal → ℕ} (h : Attain T m L)
    (he : ∀ p, T p → L p = M p) : Attain T m M := by
  obtain ⟨F,hg,hp⟩ := h
  refine ⟨fun i z => Strip.relabel (he i.val i.property) (F i z),?_,
    hp.relabel (fun z => he z.1.val z.1.property)⟩
  intro i
  refine ⟨(hg i).1,?_⟩
  exact (show ∀ {d} (e : L i.val = d), withError i.val m
      (fun z => Strip.relabel e (F i z)) from
    fun e => by cases e;exact (hg i).2) (he i.val i.property)

abbrev FitsOn (T : Goal → Prop) (f : Goal → ℕ) :=
  Program (fun z : Inputs T => width z) tape (fun z => f z.1.val)

@[expose] def Decides (T P : Goal → Prop) :=
  FitsOn T (fun p => if P p then 1 else 0)

end PolylogExtractors.Maximum

end

/-! ## A numerical decision between programs on complementary domains -/

section

open Classical Finset

namespace PolylogExtractors.Maximum
open Highest
variable {A C : ℕ} {m : Mode} {T P Q : Goal → Prop} {L : Goal → ℕ}

theorem Attain.toggle (d : Decides T P)
    (u : Attain (fun p => T p ∧ P p) m L)
    (w : Attain (fun p => T p ∧ ¬ P p) m L) :
    Attain T m L := by
  obtain ⟨F,hg,hp⟩ := u
  obtain ⟨G,gg,gp⟩ := w
  refine ⟨fun i => if h : P i.val then F ⟨i.val,i.property,h⟩ else
      G ⟨i.val,i.property,h⟩,?_,?_⟩
  · intro i
    by_cases h : P i.val
    · simp only [h,↓reduceDIte]
      exact hg ⟨i.val,i.property,h⟩
    simp only [h,↓reduceDIte]
    exact gg ⟨i.val,i.property,h⟩
  let b (z : Inputs T) := if P z.1.val then 1 else 0
  apply Program.promisedLE (.const 1) (show Program width tape b from d)
  · let Y := {z : Inputs T // 1 ≤ b z}
    have t (z : Y) : P z.val.1.val := by
      by_contra h
      have := z.property
      simp [b,h] at this
    refine Program.agree (hp.lift (fun z : Y =>
      ⟨⟨z.val.1.val,z.val.1.property,t z⟩,z.val.2⟩) 0 (Bounded.self _) (fun _ _ => rfl)) ?_
    intro z
    simp only [t z,↓reduceDIte]
  let Y := {z : Inputs T // ¬ 1 ≤ b z}
  have t (z : Y) : ¬ P z.val.1.val := by
    intro h
    have := z.property
    simp [b,h] at this
  refine Program.agree (gp.lift (fun z : Y =>
    ⟨⟨z.val.1.val,z.val.1.property,t z⟩,z.val.2⟩) 0 (Bounded.self _) (fun _ _ => rfl)) ?_
  intro z
  simp only [t z,↓reduceDIte]

end PolylogExtractors.Maximum

end

/-! ## Loading numerical parameters and the two source words -/

section

open Classical Finset

namespace PolylogExtractors.Maximum
open Highest
variable {A C : ℕ} {m : Mode} {T P Q : Goal → Prop} {L : Goal → ℕ}

structure Registers (T : Goal → Prop) : Prop where
  n : FitsOn T (fun p => p.n)
  x : FitsOn T (fun p => p.k₁)
  y : FitsOn T (fun p => p.k₂)
  u : FitsOn T (fun p => p.u)
  rho : FitsOn T (fun p => p.ρ)
  r : FitsOn T (fun p => p.r)

theorem inputs (hc : 2 ≤ C) (a : ∀ p, T p → p.standard A C m) : Registers T := by
  have b := Bounded.self (fun z : Inputs T => width z)
  have h (z : Inputs T) := a _ z.1.property
  have t (z : Inputs T) := room hc (h z)
  have hu (z : Inputs T) : z.1.val.u + z.1.val.r + 24 ≤ z.1.val.n :=
    (t z).1.trans ((min_le_left _ _).trans (h z).2.1)
  refine ⟨Program.reg 0 (fun _ => rfl) b.fits,Program.reg 1 (fun _ => rfl) ?_,
    Program.reg 2 (fun _ => rfl) ?_,Program.reg 3 (fun _ => rfl) ?_,
    Program.reg 4 (fun _ => rfl) ?_,Program.reg 5 (fun _ => rfl) ?_⟩
  · exact (b.of_le fun z => (h z).2.1).fits
  · exact (b.of_le fun z => (h z).2.2.1).fits
  · exact (b.of_le fun z => (Nat.le_add_right _ _).trans
      ((Nat.le_add_right _ _).trans (hu z))).fits
  · exact (b.of_le fun z => (t z).2).fits
  exact (b.of_le fun z => (Nat.le_add_left _ _).trans
    ((Nat.le_add_right _ _).trans (hu z))).fits

theorem word₁ : Program (fun z : Inputs T => width z) tape (fun z => number z.2.1) :=
  Program.reg 6 (fun _ => rfl) ((Bounded.self _).word _)

theorem word₂ : Program (fun z : Inputs T => width z) tape (fun z => number z.2.2) :=
  Program.reg 7 (fun _ => rfl) ((Bounded.self _).word _)

theorem Registers.lack (g : Registers T) (m : Mode) :
    FitsOn T (fun p => p.lack m) := by
  cases m
  · exact ((g.n.add g.n).sub (g.x.add g.y)).add g.u
  exact (g.n.sub g.x).add g.u

end PolylogExtractors.Maximum

end

/-! ## An injective output at half error -/

section

open Classical

namespace PolylogExtractors
namespace Boundary

open Finset

variable {n k l m u : ℕ} {X : Type} [Fintype X]

private theorem part (μ : X → ℝ) (s : Source μ k) (F : X → Word m)
    (i : Function.Injective F) (T : Word m → ℝ) (h : ∀ z, 0 ≤ T z ∧ T z ≤ 1)
    (S : Finset X) :
    ∑ x ∈ S, μ x * (T (F x) - avg T) ≤ (2:ℝ)^m / 2^k / 4 := by
  let r := avg T
  have a : 0 ≤ r := by
    unfold r avg
    exact div_nonneg (sum_nonneg fun z _ => (h z).1) (by positivity)
  have b : r ≤ 1 := by
    unfold r avg
    rw [TV.card_real,div_le_iff₀ (by positivity)]
    have t := sum_le_sum (s := univ) fun z _ => (h z).2
    simpa only [sum_const,nsmul_eq_mul,card_univ,TV.card_real,mul_one,one_mul] using t
  have c : ∑ x ∈ S, T (F x) ≤ ∑ z, T z := by
    rw [← sum_image (f := T) i.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => (h z).1
  have d : ∑ z, T z = r * 2^m := by
    unfold r avg
    rw [TV.card_real, div_mul_cancel₀ _ (by positivity)]
  calc
    _ ≤ ∑ x ∈ S, (1 / (2:ℝ)^k) * (T (F x) * (1-r)) := by
      refine sum_le_sum fun x _ => ?_
      exact (mul_le_mul_of_nonneg_left
        (show T (F x) - r ≤ T (F x) * (1-r) by nlinarith [(h (F x)).2]) (s.1 x)).trans
          (mul_le_mul_of_nonneg_right (s.2.2 x)
            (mul_nonneg (h (F x)).1 (sub_nonneg.mpr b)))
    _ = 1 / (2:ℝ)^k * ((∑ x ∈ S, T (F x)) * (1-r)) := by rw [← mul_sum,← sum_mul]
    _ ≤ 1 / (2:ℝ)^k * (r * 2^m * (1-r)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (c.trans_eq d) (sub_nonneg.mpr b)) (by positivity)
    _ = (2:ℝ)^m / 2^k * (r*(1-r)) := by ring
    _ ≤ _ := by
      rw [div_eq_mul_one_div _ 4]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (r-1/2)]) (by positivity)

theorem view (μ : X → ℝ) (s : Source μ k) (F : X → Word m)
    (i : Function.Injective F) (A : X → Word u) (v : m+u = k+1)
    (T : Word u → Word m → ℝ) (h : ∀ a z, 0 ≤ T a z ∧ T a z ≤ 1) :
    ∑ x, μ x * (T (A x) (F x) - avg (T (A x))) ≤ 1/2 := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := A) (fun _ _ => mem_univ _)]
  apply le_trans (b := ∑ _a : Word u, (2:ℝ)^m / 2^k / 4)
  · refine sum_le_sum fun a _ => ?_
    apply le_trans _ (part μ s F i _ (h a) (univ.filter fun x => A x = a))
    refine sum_le_sum fun x hx => ?_
    rw [(mem_filter.mp hx).2]
  rw [sum_const,card_univ,nsmul_eq_mul,TV.card_real]
  calc
    _ = (2:ℝ)^(m+u) / 2^k / 4 := by rw [pow_add]; ring
    _ ≤ 1/2 := by rw [v,pow_succ]; field_simp; norm_num

variable {μ ν : Word n → ℝ}

theorem pair (p : Source μ k) (q : Source ν l) (A : Word n → Word n → Word u)
    {F : Word n → Word n → Word m} (i : Function.Injective (Function.uncurry F))
    (w : m+u = k+l+1) :
    distance μ ν (fun _ _ => 1) A F ≤ 1/2 := by
  obtain ⟨T,h,e⟩ := TV.optimal μ ν (fun _ _ => 1) A F
  rw [← e]
  let z := fun r : Word n × Word n => μ r.1 * ν r.2
  have s : Source z (k+l) := by
    refine ⟨fun r => mul_nonneg (p.1 _) (q.1 _),?_,fun r => ?_⟩
    · simp only [z,Fintype.sum_prod_type,← mul_sum,q.2.1,mul_one,p.2.1]
    · exact (mul_le_mul (p.2.2 _) (q.2.2 _) (q.1 _) (by positivity)).trans_eq
        (by rw [pow_add,div_mul_div_comm,one_mul])
  simpa only [TV.score,z,Fintype.sum_prod_type,Function.uncurry,mul_one] using
    view z s _ i (Function.uncurry A) w T h

theorem rows (p : Source μ k) (q : Source ν l) (A : Word n → Word n → Word u)
    {F : Word n → Word n → Word m} (i : ∀ x, Function.Injective (F x))
    (w : m+u = l+1) :
    distance μ ν (fun _ _ => 1) (fun x y => (x,A x y)) F ≤ 1/2 := by
  obtain ⟨T,h,e⟩ := TV.optimal μ ν (fun _ _ => 1) (fun x y => (x,A x y)) F
  rw [← e]
  simp only [TV.score,mul_one,mul_assoc,← mul_sum]
  apply le_trans (b := ∑ x, μ x * (1/2))
  · exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (view ν q _ (i x) (A x) w (fun a => T (x,a)) (fun a => h _)) (p.1 x)
  rw [← sum_mul,p.2.1,one_mul]

end Boundary
end PolylogExtractors

end

/-! ## The exact and half-error bounds for an injective map -/

section

open Classical Finset

namespace PolylogExtractors.Maximum.Endpoints
open Highest
variable {X : Type} [Fintype X] {n k l b u : ℕ} {ε : ℝ}

@[expose] def Case (k u b : ℕ) (ε : ℝ) :=
  (b+u = k+1 ∧ 1/2 ≤ ε) ∨ (b = k ∧ u = 0 ∧ 0 ≤ ε)

theorem exact_view {μ : X → ℝ} (s : Source μ k) (F : X → Word k)
    (i : Function.Injective F) (T : Word k → ℝ) (h : ∀ z, 0 ≤ T z) :
    ∑ x, μ x * (T (F x) - avg T) ≤ 0 := by
  have c : ∑ x, T (F x) ≤ ∑ z, T z := by
    rw [← sum_image (f := T) i.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => h z
  simp only [mul_sub,sum_sub_distrib,← sum_mul,s.2.1,one_mul]
  apply sub_nonpos.mpr
  calc
    _ ≤ ∑ x, 1/(2:ℝ)^k * T (F x) := sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_right (s.2.2 x) (h _)
    _ = (∑ x, T (F x)) / (2:ℝ)^k := by rw [← mul_sum,one_div,inv_mul_eq_div]
    _ ≤ _ := by unfold avg;rw [TV.card_real];exact div_le_div_of_nonneg_right c (by positivity)

theorem endpoints (μ : X → ℝ) (s : Source μ k) (F : X → Word b)
    (i : Function.Injective F) (A : X → Word u) (v : Case k u b ε)
    (T : Word u → Word b → ℝ) (h : ∀ a z, 0 ≤ T a z ∧ T a z ≤ 1) :
    ∑ x, μ x * (T (A x) (F x) - avg (T (A x))) ≤ ε := by
  rcases v with ⟨v,hv⟩|⟨rfl,rfl,hv⟩
  · exact (Boundary.view μ s F i A v T h).trans hv
  have ha : A = fun _ => 0 := funext fun _ => Subsingleton.elim _ _
  rw [ha]
  exact (exact_view s F i (T 0) (fun z => (h 0 z).1)).trans hv

end PolylogExtractors.Maximum.Endpoints

end

/-! ## Revealing either variable at the endpoints -/

section

open Classical Finset

namespace PolylogExtractors.Maximum.Endpoints
open Highest
variable {X : Type} [Fintype X] {n k l b u : ℕ} {ε : ℝ}

variable {μ ν : Word n → ℝ}

theorem pair (p : Source μ k) (q : Source ν l) (A : Word n → Word n → Word u)
    {F : Word n → Word n → Word b} (i : Function.Injective (Function.uncurry F))
    (w : Case (k+l) u b ε) :
    distance μ ν (fun _ _ => 1) A F ≤ ε := by
  obtain ⟨T,h,e⟩ := TV.optimal μ ν (fun _ _ => 1) A F
  rw [← e]
  let z := fun r : Word n × Word n => μ r.1 * ν r.2
  have s : Source z (k+l) := by
    refine ⟨fun r => mul_nonneg (p.1 _) (q.1 _),?_,fun r => ?_⟩
    · simp only [z,Fintype.sum_prod_type,← mul_sum,q.2.1,mul_one,p.2.1]
    · exact (mul_le_mul (p.2.2 _) (q.2.2 _) (q.1 _) (by positivity)).trans_eq
        (by rw [pow_add,div_mul_div_comm,one_mul])
  simpa only [TV.score,z,Fintype.sum_prod_type,Function.uncurry,mul_one] using
    endpoints z s _ i (Function.uncurry A) w T h

theorem rows (p : Source μ k) (q : Source ν l) (A : Word n → Word n → Word u)
    {F : Word n → Word n → Word b} (i : ∀ x, Function.Injective (F x))
    (w : Case l u b ε) :
    distance μ ν (fun _ _ => 1) (fun x y => (x,A x y)) F ≤ ε := by
  obtain ⟨T,h,e⟩ := TV.optimal μ ν (fun _ _ => 1) (fun x y => (x,A x y)) F
  rw [← e]
  simp only [TV.score,mul_one,mul_assoc,← mul_sum]
  apply le_trans (b := ∑ x, μ x * (ε))
  · exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (endpoints ν q _ (i x) (A x) w (fun a => T (x,a)) (fun a => h _)) (p.1 x)
  rw [← sum_mul,p.2.1,one_mul]

end PolylogExtractors.Maximum.Endpoints

end

/-! ## The uncompressed words and one optional padding bit -/

section

open Classical Finset

namespace PolylogExtractors.Maximum.Endpoints
open Highest
variable {X : Type} [Fintype X] {n k l b u : ℕ} {ε : ℝ}

@[expose] def raw (m : Mode) (z : Word n × Word n) : Word (Disclosure.ambient m n) :=
  match m with
  | .pair => Fin.append z.1 z.2
  | .sum => z.1

@[expose] def pad (m : Mode) (d : ℕ) (z : Word n × Word n) :=
  Fin.append (raw m z) (0 : Word d)

theorem pad_inj {x y : Word n} {d : ℕ} (h : Fin.append x (0 : Word d) =
    Fin.append y (0 : Word d)) : x = y := by
  funext i
  rw [← Fin.append_left x (0 : Word d) i,h,Fin.append_left]

theorem uncompressed {p : Goal} {m : Mode} {d : ℕ}
    (h : Case (p.available m) p.u (Disclosure.ambient m p.n+d) ε) :
    secure p.toContext m ε (pad m d) := by
  intro μ ν G a b _
  cases m
  · exact pair a b G (fun _ _ e => (Fin.appendEquiv p.n p.n).injective (pad_inj e)) h
  refine ⟨?_,fun eq => ?_⟩
  · rw [TV.flip]
    exact rows b a (fun y x => G x y) (fun _ _ _ e => add_right_cancel (pad_inj e)) h
  exact rows a b G (fun _ _ _ e => add_left_cancel (pad_inj e)) (eq ▸ h)

end PolylogExtractors.Maximum.Endpoints

end
