module

public import PEQuestionHalf

public section
noncomputable section

/-! # Four colors predict an equality of arbitrarily long labels -/

section

open Classical Finset

namespace PolylogExtractors.Question
variable {n u v : ℕ}

variable {α : Type} [Fintype α]

private theorem colors {x y : α} (h : x ≠ y) (w : ℝ) :
    (∑ f : α → Fin 4, if f x = f y then w else 0) * 4 = ∑ _ : α → Fin 4, w := by
  let j : {z : α // z ≠ x} := ⟨y,h.symm⟩
  let e := (Equiv.funSplitAt x (Fin 4)).trans (Equiv.prodComm _ _)
  let score (t : ({z : α // z ≠ x} → Fin 4) × Fin 4) : ℝ := if t.2 = t.1 j then w else 0
  rw [Fintype.sum_equiv e (fun f => if f x = f y then w else 0) score
    (fun _ => rfl),Fintype.sum_prod_type]
  rw [Fintype.sum_equiv e (fun _ => w) (fun _ => w) (fun _ => rfl),Fintype.sum_prod_type]
  simp [score]
  ring

private theorem sign_rank (a b : Word n → Fin 4) :
    (Matrix.of fun x y => (sign (a x = b y):ℂ)).rank ≤ 4 := by
  let U : Matrix (Word n) (Fin 4) ℂ := Matrix.of fun x z => if z = a x then 1 else 0
  let V : Matrix (Fin 4) (Word n) ℂ := Matrix.of fun z y => (sign (z = b y):ℂ)
  have h : Matrix.of (fun x y => (sign (a x = b y):ℂ)) = U * V := by
    ext x y
    simp [Matrix.mul_apply,U,V]
  rw [h]
  exact (Matrix.rank_mul_le_left U V).trans (by simpa using U.rank_le_card_width)

theorem equality (a b : Word n → α) :
    WalshRank.PRankOn (fun x y => sign (a x = b y)) (2^2) (1/4) := by
  let w : ℝ := 1 / Fintype.card (α → Fin 4)
  have hw : (∑ _ : α → Fin 4, w) = 1 := by
    simp [w]
  refine ⟨α → Fin 4,inferInstance,fun _ => w,
    fun f => Matrix.of fun x y => (sign (f (a x) = f (b y)):ℂ),fun _ => by unfold w;positivity,
    hw,fun f => sign_rank (f ∘ a) (f ∘ b),?_⟩
  intro x y
  by_cases hx : a x = b y
  · simp [hx]
  have e := colors hx w
  rw [hw] at e
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mpr
  refine le_trans (mul_le_mul_of_nonneg_right (sum_le_sum fun f _ => ?_) (by norm_num)) e.le
  by_cases hf : f (a x) = f (b y) <;> norm_num [sign,hx,hf]

end PolylogExtractors.Question

end

/-! ## Affine tests as equalities of separate labels -/

section

open Classical Finset

namespace PolylogExtractors.Question
variable {n u v : ℕ}

theorem labels {α : Type} (a b : Word n → α) :
    WalshRank.PRankOn (fun x y => sign (a x = b y)) 4 (1/4) := by
  let f := Sum.elim a b
  let I := ↥(Set.range f)
  let : Fintype I := Fintype.ofFinite _
  let U : Word n → I := fun x => ⟨a x,Sum.inl x,rfl⟩
  let V : Word n → I := fun y => ⟨b y,Sum.inr y,rfl⟩
  have h (x y) : U x = V y ↔ a x = b y := Subtype.ext_iff
  have e : (fun x y => sign (U x = V y)) = fun x y => sign (a x = b y) := by
    funext x y
    rw [h]
  rw [← e]
  exact equality U V

theorem affine (H : Submodule (ZMod 2) (Word n × Word n)) (p : Word n × Word n) :
    WalshRank.PRankOn (fun x y => sign ((x,y)-p ∈ H)) 4 (1/4) := by
  let f (z : Word n × Word n) : (Word n × Word n) ⧸ H := Submodule.Quotient.mk z
  let a (x : Word n) := f (x,0)
  let b (y : Word n) := f (p-(0,y))
  have h (x y : Word n) : a x = b y ↔ (x,y) - p ∈ H := by
    simp only [a,b,f,Submodule.Quotient.eq,sub_sub_eq_add_sub,Prod.mk_add_mk,add_zero,zero_add]
  simpa only [h] using labels a b

end PolylogExtractors.Question

end

/-! ## Admitting adaptive circuits with no height charge per observed bit -/

section

open Classical Finset

namespace PolylogExtractors.Question
variable {n u v : ℕ}

theorem larger {A : Word n → Word n → Word u} {w : ℕ}
    (a : Observed A v) (b : v ≤ w) : Observed A w := by
  intro i
  obtain ⟨h,X,g,p,M,hp,t,hM,e⟩ := a i
  exact ⟨h,X,g,p,M,hp,t,fun j => (hM j).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ b))),e⟩

theorem read_circuits : Circuits := by
  intro d hd
  obtain ⟨K,hk,f⟩ := circuits d hd
  refine ⟨332*(K+1),by omega,?_⟩
  intro n u L hl a A h e B
  have g := adaptive a A (fun i j => f n L hl _ (h i j)) e B
  apply larger g
  have t : 1 ≤ L^(2*d-1) * (L+Nat.clog 2 (n+1)) :=
    Nat.mul_pos (Nat.one_le_pow _ _ hl) (by omega)
  linarith only [t]

end PolylogExtractors.Question

end

/-! ## Reserving one report tuple at every observation value -/

section

namespace PolylogExtractors

/-- The row construction reserves the same report tuple at every observation value. -/
theorem Proofs.reserved : ReservedLabels := by
  intro mode n k t l u b hn hk ht hb F hm K M J H θ ε B p fit
  exact Expanded.rowAttack.toLabel hk
    (Expanded.reserved_rows mode n k t l u b hn hk ht hb F hm fit)

end PolylogExtractors

end

/-! ## The sharp upper bounds on the number of output bits -/

section

open Classical Finset
namespace PolylogExtractors.JointChanges

variable {v : ListCase} {c l : ℕ} {mode : Mode}
variable {F : Word v.n × Word v.n → Word l}

/-- Fix the second source to be uniform and all its changes to be constant.
    The second disclosure in the security bound then gives the row bound. -/
theorem secure.rows (b : secure v mode F) (cap : v.k ≤ v.n) :
    Expanded.Protected v mode F := by
  intro p hp a f y₀
  exact (le_max_right _ _).trans
    (b p _ hp (Dense.full cap) (fun x _ => a x) (row_test a) f (fun _ _ => y₀))

/-- The two converse tests, including the full-column or full-row obstruction. -/
theorem secure.converse (h : Prepared v c) (b : secure v mode F) :
    l ≤ v.m+1 ∧ (v.first ∨ v.blocked ∨ v.onto mode F → l ≤ v.m) := by
  have t := (b.rows h.cap).converse h
  refine ⟨t.1,?_⟩
  rintro (z|z|z)
  · exact t.2 (.inl z)
  · exact t.2 (.inr (.inl z))
  cases mode with
  | false =>
    rcases z with ⟨x,g⟩ | ⟨y,g⟩
    · exact ((b.flip.rows h.cap).converse h).2 (.inr (.inr ⟨x,g⟩))
    exact t.2 (.inr (.inr ⟨y,g⟩))
  | true =>
    refine t.2 (.inr (.inr ⟨0,?_⟩))
    simpa [read] using (show Function.Surjective (fun z => F (z,0)) from z)

/-- Optimality for the short lists specified in Theorem 1.3. -/
theorem secure.few (h : Prepared v c) (b : secure v mode F)
    (g : v.t = 1 ∨ (2 ≤ v.b ∧ v.t ≤ 2^v.b)) : l ≤ v.m :=
  (b.rows h.cap).few h g

end PolylogExtractors.JointChanges

end

/-! ## The two converse criteria at the same order of entropy as the constructions -/

section

open Classical Finset

namespace PolylogExtractors.JointChanges
variable {A : ℕ}

theorem bounds : Bounds A := by
  obtain ⟨C,C₁,c,_,a⟩ := adequate (A := A) (J:=1) (R:=1) le_rfl le_rfl
  refine ⟨C,c,?_⟩
  intro v mode hv l F f
  have e : Prepared v C₁ := (a v .sum hv).1
  exact ⟨(f.converse e).1,(f.converse e).2,f.few e⟩

end PolylogExtractors.JointChanges

end
