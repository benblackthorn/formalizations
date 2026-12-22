module

public import PEJointChangesBoth
import Mathlib.Combinatorics.Pigeonhole

public section
noncomputable section

/-! # Hitting an arbitrary unparsed seed on a sum of two large sets -/

section

open Classical Finset
namespace PolylogExtractors.JointChanges.Scheme

variable {n k m l d t : ℕ}
open Ordered Compression

theorem some_fiber (A : Word n → Word m) (e : m+k ≤ n) :
    ∃ B : Word k → Word n, Function.Injective B ∧ ∃ c, ∀ x, A (B x) = c := by
  have h : (univ : Finset (Word m)).card * Fintype.card (Word k) ≤
      (univ : Finset (Word n)).card := by
    simp only [card_univ,TV.card,← pow_add]
    exact Nat.pow_le_pow_right (by decide) e
  obtain ⟨y,_,g⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := A) (fun _ _ => mem_univ _) univ_nonempty h
  let V := univ.filter (fun x => A x = y)
  have a : Fintype.card (Word k) ≤ Fintype.card (↥V) := by rw [Fintype.card_coe]; exact g
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le a
  exact ⟨fun x => (f x).val,Subtype.val_injective.comp f.injective,
    y,fun x => (mem_filter.mp (f x).property).2⟩

theorem positive_hit (p : Seed) (G : Word p.n → Word p.d) (e : p.joint G)
    (X Y : Word p.k → Word p.n) (i : Function.Injective X) (j : Function.Injective Y)
    (g : p.d+1 < p.a) (w : Word p.d) : ∃ x y, G (X x + Y y) = w := by
  let F := fun _ : Fin 0 => id (α := Word p.n)
  let T := fun (_ : Word p.n) (_ : Fin 0 → Word p.d) (s : Word p.d) => ind (s=w)
  have b := Compare.test p e (image_source X i le_rfl) (image_source Y j le_rfl)
    (show Fintype.card (Fin 0) ≤ p.R by simp) F F
    (T := T) (by intro _ _ s; by_cases z : s=w <;> simp [T,ind,z])
    (fun _ _ => True) ⟨0,by omega,fun _ _ _ => True,fun i => Fin.elim0 i,
      fun x y => by simp⟩
  have a := b.plain
  simp only [ite_true] at a
  rw [pull2] at a
  by_contra! k
  have c (x y) : Tables.changeView p G F F T (X x) (Y y) = -(1/(2:ℝ)^p.d) := by
    have l : ∀ t : Fin 0, F t (X x) + F t (Y y) ≠ X x + Y y := fun t => Fin.elim0 t
    rw [Tables.changeView,ite_eq_left l]
    dsimp only [T]
    rw [mean_ind]
    simp [ind,k x y]
  simp only [c,Avg.const,abs_neg,abs_of_pos (by positivity : (0:ℝ) < 1/2^p.d)] at a
  have b' : (2:ℝ)^(p.d+1) < 2^p.a := pow_lt_pow_right₀ (by norm_num) g
  rw [pow_succ] at b'
  field_simp at a
  linarith

end PolylogExtractors.JointChanges.Scheme

end

/-! ## Realizing each allowed word with either summand fixed -/

section

open Classical Finset
namespace PolylogExtractors.JointChanges.Scheme

open Plan
variable {v : Plan} {a : Bool} {n k m l d t : ℕ}

theorem Sound.hits {r : Scheme v a} (h : r.Sound)
    (X : Word n → Word v.n) (i : Function.Injective X)
    (b : ∀ x y, X (x+y) = X x + X y) (z : Word v.n)
    (A : Word v.n → Word m) (p : ∀ x y, A (x+y) = A x+A y)
    (t : Function.Surjective (A ∘ X)) (e : m+v.m/4 ≤ n)
    (w : Word v.e) (u : Word m) :
    ∃ x, A (X x + z) = u ∧ r.G (X x + z) = w := by
  obtain ⟨B,f,c,k⟩ := some_fiber (A ∘ X) e
  obtain ⟨y,o⟩ := t (u-A z)
  let Y := fun x => X (B x) + (X y+z)
  have l : Function.Injective Y := fun _ _ a => f (i (add_right_cancel a))
  have d : v.need.d+1 < v.need.a := by
    have j := h.setup.sizes
    have b := v.basic
    have f := Nat.le_mul_of_pos_left v.e (by omega : 0 < v.t+1)
    change v.e+1 < v.a₀
    unfold a₀
    rw [mul_assoc]
    omega
  obtain ⟨x,j,o'⟩ := positive_hit v.need r.G h.seed (X ∘ B) Y (i.comp f) l d w
  change Word (v.m/4) at x j
  refine ⟨B x+(B j+y),?_,?_⟩
  · change A (X y) = _ at o
    change ∀ x, A (X (B x)) = c at k
    rw [b,b,p,p,p,k,k,o,← add_assoc]
    have g : c+c = 0 := funext fun _ => CharTwo.add_self_eq_zero _
    rw [g,zero_add,sub_add_cancel]
  rw [b,b,add_assoc,add_assoc]
  exact o'

/-- Every seeded hash is surjective on the image of X. -/
@[expose] def covers (r : Scheme v a) (X : Word n → Word v.n) :=
  ∀ s, Function.Surjective (r.H s ∘ X)

theorem Sound.all_legal {r : Scheme v a} (h : r.Sound)
    (X : Word n → Word v.n) (i : Function.Injective X)
    (b : ∀ x y, X (x+y) = X x + X y) (k : v.k ≤ n)
    (f : r.covers X) (z : Word v.n) (w : Word (v.m+a.toNat))
    (u : v.legal a (number w)) : ∃ x, r.eval (X x + z) = w := by
  have p := h.setup.sizes
  have e : v.m+a.toNat-v.d+v.m/4 ≤ n := by
    have := h.setup.valid_m
    have := Bool.toNat_le a
    omega
  obtain ⟨s,⟨y,rfl⟩,c,rfl⟩ := (h.setup.allowed (by omega) a w).mp u
  obtain ⟨x,g,t⟩ := h.hits X i b z _ (h.hash.1 (v.parse a y)) (f _) e y c
  refine ⟨x,?_⟩
  simp only [eval,t,g]

end PolylogExtractors.JointChanges.Scheme

end

/-! ## Correcting deficient seeds on two prescribed subspaces -/

section

open Classical

namespace PolylogExtractors

namespace Repair

open Finset Lengths

variable {n m k l s u : ℕ} {A : Word n → Word m} {H : Word s → Word n → Word m}

/-- A single map must fill the output space on both embeddings. -/
@[expose] def fills (L R : Word l → Word n) (A : Word n → Word m) :=
  Function.Surjective (A ∘ L) ∧ Function.Surjective (A ∘ R)

/-- Use the fixed fallback if the hash fails either test. -/
@[expose] def replace (L R : Word l → Word n) (F : Word n → Word m)
    (H : Word s → Word n → Word m) (z : Word s) :=
  if fills L R (H z) then H z else F

variable {L R : Word l → Word n} {F : Word n → Word m}

theorem fills_replace (g : fills L R F) (H : Word s → Word n → Word m)
    (z : Word s) : fills L R (replace L R F H z) := by
  rw [replace]
  split <;> assumption

theorem change_bound (T : Word s → Word m → ℝ) (a : ∀ r w, 0 ≤ T r w ∧ T r w ≤ 1)
    (L R : Word l → Word n) (F : Word n → Word m) (H : Word s → Word n → Word m)
    (z : Word s) (x : Word n) :
    T z (replace L R F H z x) - avg (T z) ≤
      T z (H z x) - avg (T z) + bad (H z ∘ L) + bad (H z ∘ R) := by
  simp only [replace,bad,fills]
  have b := (a z (H z x)).1
  have d := (a z (F x)).2
  by_cases d₁ : Function.Surjective (H z ∘ L) <;>
    by_cases d₂ : Function.Surjective (H z ∘ R) <;> simp [d₁,d₂] <;> linarith

theorem changed_strength (h : Strong H k (u+3))
    (i : Function.Injective L) (j : Function.Injective R)
    (a : ∀ x y, L (x+y) = L x + L y) (b : ∀ x y, R (x+y) = R x + R y)
    (c : ∀ x y, F (x+y) = F x + F y) (g : k ≤ l) : Strong (replace L R F H) k u := by
  refine ⟨fun z x y => ?_,fun p e => ?_⟩
  · rw [replace]
    split
    · exact h.1 _ _ _
    exact c x y
  obtain ⟨T,r,w⟩ := TV.optimal (fair s) p (fun _ _ => 1) (fun z _ => z)
    (replace L R F H)
  have d : TV.score (fair s) p (fun _ _ => 1) (fun z _ => z) H T ≤ 1/(2:ℝ)^(u+3) :=
    (TV.bounded r).trans (h.2 p e)
  have t (z : Word s) :
      ∑ x, p x*(T z (replace L R F H z x)-avg (T z)) ≤
        (∑ x, p x*(T z (H z x)-avg (T z))) + bad (H z ∘ L) + bad (H z ∘ R) := by
    apply (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (change_bound T r L R F H z x) (e.1 x)).trans
    simp only [mul_add,sum_add_distrib,← sum_mul,e.2.1,one_mul,le_refl]
  rw [← w,hash_score]
  apply (Avg.mono t).trans
  rw [Avg.add,Avg.add,← hash_score]
  refine (add_le_add (add_le_add d (bad_mass h L i a g)) (bad_mass h R j b g)).trans ?_
  rw [pow_add]
  field_simp
  norm_num
end Repair
end PolylogExtractors

end

/-! ## The two input models and their common full-rank fallback -/

section

open Classical

namespace PolylogExtractors

namespace Disclosure

open Finset Lengths ListCase

variable {n m : ℕ}

/-- First coordinate in pair mode, or the sum itself in sum mode. -/
@[expose] def first (b : Mode) (n : ℕ) : Word n → Word (ambient b n) :=
  match b with
  | .pair => west
  | .sum => id

/-- Second coordinate in pair mode, or the sum itself in sum mode. -/
@[expose] def last (b : Mode) (n : ℕ) : Word n → Word (ambient b n) :=
  match b with
  | .pair => east
  | .sum => id

/-- For `m ≤ n` the fallback takes the first `m` coordinates of the sum. -/
@[expose] def fallback (b : Mode) (n m : ℕ) : Word (ambient b n) → Word m :=
  match b with
  | .pair => fun z => window m 0 z + window m n z
  | .sum => window m 0

theorem first_inj (b : Mode) (n : ℕ) : Function.Injective (first b n) := by
  cases b
  · exact west_inj
  exact Function.injective_id

theorem last_inj (b : Mode) (n : ℕ) : Function.Injective (last b n) := by
  cases b
  · exact east_inj
  exact Function.injective_id

theorem first_add (b : Mode) (x y : Word n) :
    first b n (x+y) = first b n x + first b n y := by
  cases b
  · change west (x+y) = west x + west y
    funext i
    cases i using Fin.addCases <;>
      simp only [Pi.add_apply,west,Fin.append_left,Fin.append_right,Pi.zero_apply,zero_add]
  rfl

theorem last_add (b : Mode) (x y : Word n) :
    last b n (x+y) = last b n x + last b n y := by
  cases b
  · change east (x+y) = east x + east y
    funext i
    cases i using Fin.addCases <;>
      simp only [Pi.add_apply,east,Fin.append_left,Fin.append_right,Pi.zero_apply,zero_add]
  rfl

theorem fallback_add (b : Mode) (n m : ℕ) (x y : Word (ambient b n)) :
    fallback b n m (x+y) = fallback b n m x + fallback b n m y := by
  cases b
  · simp only [fallback,Window.add]
    abel
  exact Window.add _ _ _ _

theorem folded (u : m ≤ n) (x y : Word n) :
    fallback .pair n m (Fin.append x y) = window m 0 (x+y) := by
  change window m 0 (Fin.append x y)+window m n (Fin.append x y) = _
  funext i
  have t := i.isLt.trans_le u
  let j : Fin n := ⟨i.val,t⟩
  have e : digit (Fin.append x y) i.val = x j :=
    (Window.get _ (Fin.castAdd n j)).trans (Fin.append_left _ _ j)
  have f : digit (Fin.append x y) (n+i.val) = y j :=
    (Window.get _ (Fin.natAdd n j)).trans (Fin.append_right _ _ j)
  simp only [window,Pi.add_apply,zero_add,e,f]
  exact (Window.get (x+y) j).symm

theorem fallback_full (b : Mode) (u : m ≤ n) :
    Repair.fills (first b n) (last b n) (fallback b n m) := by
  cases b
  · constructor <;> intro w <;> obtain ⟨x,rfl⟩ := Window.onto u w <;> use x
    · change fallback .pair n m (Fin.append x 0) = _
      rw [folded u,add_zero]
    change fallback .pair n m (Fin.append 0 x) = _
    rw [folded u,zero_add]
  exact ⟨Window.onto u,Window.onto u⟩

/-- No markers change status in either embedding. -/
theorem read_eq (b : Mode) (x y z w : Word n) :
    read b x y = read b z w ↔ first b n x+last b n y = first b n z+last b n w := by
  cases b
  · change (x,y) = (z,w) ↔ west x + east y = west z + east w
    rw [blocks,blocks]
    exact (Fin.appendEquiv n n).injective.eq_iff.symm
  change (x+y,(0 : Word n)) = (z+w,0) ↔ x+y = z+w
  simp
end Disclosure
end PolylogExtractors

end

/-! ## Combining the joint seed and the corrected linear read -/

section

open Classical Finset
namespace PolylogExtractors.JointChanges.Fits

open Plan JointCells
variable {A : ℕ} {kit : Kit A} {p : Plan} {a : Bool}
open Disclosure

/-- Combine the joint seed and prefix hash, repairing seeds that fail either surjectivity test. -/
@[expose] def make (h : Fits kit p) (a : Bool) : Scheme p a :=
  ⟨kit.G h.request, Repair.replace (first p.mode p.v.n) (last p.mode p.v.n)
    (fallback p.mode p.v.n (p.m+a.toNat-p.d)) (h.prefixHash a)⟩

/-- Evaluate the scheme on the sum of the two mode-dependent embeddings. -/
@[expose] def produce (h : Fits kit p) (a : Bool)
    (z : Word p.v.n × Word p.v.n) : Word (p.m+a.toNat) :=
  (h.make a).eval (first p.mode p.v.n z.1 + last p.mode p.v.n z.2)

theorem sound (h : Fits kit p) (r : a = true → p.second) : (h.make a).Sound := by
  have k : p.m-3*p.u ≤ p.v.n := by
    have := h.1.cap
    have := h.1.valid_m
    omega
  exact ⟨h.1,r,kit.law h.request,
    Repair.changed_strength (h.prefix_strong a) (first_inj _ _) (last_inj _ _)
      (first_add _) (last_add _) (fallback_add _ _ _) k⟩

theorem covers (h : Fits kit p) (a : Bool) :
    (h.make a).covers (first p.mode p.v.n) ∧ (h.make a).covers (last p.mode p.v.n) := by
  have w : p.m+a.toNat-p.d ≤ p.v.n := by
    have := Bool.toNat_le a
    have := h.1.valid_m
    have := h.1.cap
    have := h.1.sizes
    omega
  have g := Repair.fills_replace (fallback_full p.mode w) (h.prefixHash a)
  exact ⟨fun s => (g s).1,fun s => (g s).2⟩

theorem read_rule (h : Fits kit p) (a : Bool) (x y : Word p.v.n) :
    h.produce a (read p.mode x y) =
      (h.make a).eval (first p.mode p.v.n x+last p.mode p.v.n y) := by
  unfold produce
  apply congrArg
  generalize p.mode = b
  cases b
  · rfl
  exact add_zero (x+y)

end PolylogExtractors.JointChanges.Fits

end

/-! ## All observations, changes, and allowed answers -/

section

open Classical Finset
namespace PolylogExtractors.JointChanges.Fits

open Plan JointCells
variable {A : ℕ} {kit : Kit A} {p : Plan} {a : Bool}
open Disclosure

theorem protected_outputs (h : Fits kit p) (bit : LastBit) (r : a = true → p.second) :
    secure p.v p.mode (h.produce a) := by
  intro μ ν hp hq U u f g
  exact (h.sound r).both bit h.1.cap (first_inj _ _) (last_inj _ _) hp hq
    U u f g p.mode _ (h.read_rule _) (read_eq _)

theorem alphabet (h : Fits kit p) (r : a = true → p.second) :
    p.alphabet a (h.produce a) := by
  intro z w
  have d := h.sound r
  obtain ⟨left,right⟩ := h.covers a
  simp only [h.read_rule,add_comm (first p.mode p.v.n z)]
  constructor
  · refine ⟨?_,d.all_legal _ (first_inj _ _) (first_add _) h.1.cap left (last _ _ z) w⟩
    rintro ⟨x,rfl⟩
    exact d.eval_legal _
  refine ⟨?_,d.all_legal _ (last_inj _ _) (last_add _) h.1.cap right (first _ _ z) w⟩
  rintro ⟨y,rfl⟩
  exact d.eval_legal _

theorem onto (h : Fits kit p) : p.v.onto p.mode (h.produce false) := by
  have d := h.sound (a := false) (by simp)
  have g : Function.Surjective (fun x => h.produce false (x,0)) := fun w =>
    d.all_legal _ (first_inj _ _) (first_add _) h.1.cap (h.covers false).1
      (last _ _ 0) w (Nat.mod_lt _ (by positivity : 0 < (2:ℕ)^p.d))
  rcases p with ⟨v,_|_,c⟩
  · exact Or.inr ⟨0,g⟩
  exact g

end PolylogExtractors.JointChanges.Fits

end
