module

public import PEHarvestDifferences
import WBoost
import WGOne
import WGHash
import WGLeaves

public section
noncomputable section

/-! # Exact increase in the normalized deficit at mean H -/

section

namespace PolylogExtractors.Harvest.Parity
open Classical Finset

variable {H : ℕ}

theorem mean (h : 1 ≤ H) : ∑ i ∈ range (2*H+1), oddLaw H i * i = H := by
  have j := moments (show 1 < 2*H by omega)
  simp only [pow_one] at j
  rw [j]
  have e : (∑ i ∈ range (2*H+1), (i:ℝ)*((2*H).choose i:ℝ)) =
      ((2*H:ℕ):ℝ)*2^(2*H-1) := by exact_mod_cast Nat.sum_range_mul_choose (2*H)
  have eq (i : ℕ) : original H i * (i:ℝ) = (i*((2*H).choose i:ℝ)) * (2^(2*H))⁻¹ := by
    unfold original
    ring
  simp only [eq,←sum_mul,e]
  rw [show (2:ℝ)^(2*H) = 2^(2*H-1)*2 by rw [←pow_succ];congr 1;omega]
  push_cast
  field_simp

theorem base (h : 1 ≤ H) :
    binLoss (2*H) H = ∑ i ∈ range (2*H+1), pos ((H:ℝ)-i)*original H i := by
  have e : (H:ℝ)/((2*H:ℕ):ℝ) = 1/2 := by
    have : 0 < (H:ℝ) := by exact_mod_cast h
    push_cast
    field_simp
  rw [binLoss,e]
  exact sum_congr rfl (fun i hi => by rw [fair (Nat.le_of_lt_succ (mem_range.mp hi))])

theorem increase (h : 1 ≤ H) (he : Even H) :
    conditionedLoss H / H - binLoss (2*H) H / H =
      (↑(H-1).centralBinom:ℝ)/(H*2^(2*H)) := by
  rw [←sub_div,base h,conditionedLoss,←sum_sub_distrib]
  have s := half H h he
  have u : ∑ i ∈ range (2*H+1),
      (pos ((H:ℝ)-i)*oddLaw H i - pos ((H:ℝ)-i)*original H i) =
      (∑ i ∈ range H, ((H:ℝ)-i)*((-1:ℝ)^i*((2*H).choose i : ℝ))) *
        (-(1/2^(2*H))) := by
    rw [←sum_subset (range_mono (show H ≤ 2*H+1 by omega)) (f:=fun i : ℕ =>
      pos ((H:ℝ)-i)*oddLaw H i - pos ((H:ℝ)-i)*original H i) ?_,sum_mul]
    · refine sum_congr rfl fun i hi => ?_
      have e : (i:ℝ) ≤ H := Nat.cast_le.mpr (mem_range.mp hi).le
      rw [←mul_sub,increment,original,pos,max_eq_left (sub_nonneg.mpr e)]
      ring
    intro i _ hi
    have e : (H:ℝ) ≤ i := Nat.cast_le.mpr (not_lt.mp (mt mem_range.mpr hi))
    rw [pos,max_eq_right (sub_nonpos.mpr e),zero_mul,zero_mul,sub_self]
  rw [u,s]
  ring

end PolylogExtractors.Harvest.Parity

end

/-! ## Elementary two-sided bounds on the middle atom -/

section

namespace PolylogExtractors.Harvest.Parity
open Classical Finset

/-- Probability of equally many heads and tails in `2*n` fair tosses. -/
@[expose] def middle (n : ℕ) : ℝ := n.centralBinom / 4^n

theorem recurrence (n : ℕ) :
    2*(n+1:ℝ) * middle (n+1) = (2*n+1:ℝ) * middle n := by
  have e : ((n:ℝ)+1)*((n+1).centralBinom:ℝ) = 2*(2*n+1)*n.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold middle
  rw [pow_succ]
  field_simp
  linarith only [e]

theorem upper (n : ℕ) : ((n:ℝ)+1)*(middle n)^2 ≤ 1 := by
  induction n with
  | zero => simp [middle]
  | succ n ih =>
    rw [Nat.cast_succ]
    have h : ((n:ℝ)+1+1)*(2*n+1)^2 ≤ (2*(n+1))^2*(n+1) := by
      nlinarith
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2*((n:ℝ)+1))^2)
    rw [mul_left_comm,←mul_pow,recurrence,mul_pow,mul_one,←mul_assoc]
    exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans (by
      rw [mul_assoc]
      exact mul_le_of_le_one_right (by positivity) ih)

theorem lower (n : ℕ) (h : 1 ≤ n) : 1 ≤ 4*n*(middle n)^2 := by
  induction n, h using Nat.le_induction with
  | base => norm_num [middle,Nat.centralBinom,Nat.choose]
  | succ n h ih =>
    rw [Nat.cast_succ]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < ((n:ℝ)+1))
    rw [mul_one,show ((n:ℝ)+1)*(4*(n+1)*middle (n+1)^2) =
      (2*(n+1)*middle (n+1))^2 by ring,recurrence,mul_pow]
    have u : ((n:ℝ)+1) * (4*n) ≤ (2*n+1)^2 := by nlinarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right u (sq_nonneg _))
    rw [mul_assoc]
    exact le_mul_of_one_le_right (by positivity) ih

end PolylogExtractors.Harvest.Parity

end

/-! ## The parity example has the full inverse-moment loss -/

section

namespace PolylogExtractors.Harvest.Parity
open Classical Finset

variable {H : ℕ}

theorem scaled (h : 2 ≤ H) :
    1/2 ≤ Real.sqrt H * middle (H-1) ∧ Real.sqrt H * middle (H-1) ≤ 1 := by
  have u : ((H-1:ℕ):ℝ) + 1 = H := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ H)
  have w : 0 ≤ middle (H-1) := by unfold middle;positivity
  have t : 0 ≤ Real.sqrt H * middle (H-1) := by positivity
  have e : (Real.sqrt H * middle (H-1))^2 = H * middle (H-1)^2 :=
    by rw [mul_pow,Real.sq_sqrt (by positivity)]
  have a := upper (H-1)
  rw [u] at a
  have b := lower (H-1) (by omega)
  rw [show ((H-1:ℕ):ℝ) = H - 1 by linarith] at b
  exact ⟨by nlinarith only [b,e,t,sq_nonneg (middle (H-1))],by nlinarith only [a,e]⟩

theorem sharpness (h : 2 ≤ H) (he : Even H) :
    let e := conditionedLoss H / H - binLoss (2*H) H / H
    1 / (8*H*Real.sqrt H) ≤ e ∧ e ≤ 1 / (4*H*Real.sqrt H) := by
  intro e
  have hh : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H by omega)
  have eq : (2:ℝ)^(2*H) = 4^(H-1)*4 := by
    rw [pow_mul,←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ H)]
    norm_num
  have u : (4*H*Real.sqrt H)*e = Real.sqrt H * middle (H-1) := by
    unfold e
    rw [increase (by omega) he,eq,middle]
    field_simp
  have ⟨a,b⟩ := scaled h
  rw [←u] at a b
  rw [div_le_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  exact ⟨by linarith only [a],by linarith only [b]⟩

/-- Matching moments up to, but excluding, the parity bit still permits the
stated shortfall. No joint cell realization is assumed. -/
theorem example_law (h : 2 ≤ H) (he : Even H) :
    (∀ i, 0 ≤ oddLaw H i) ∧ (∑ i ∈ range (2*H+1), oddLaw H i) = 1 ∧
    (∑ i ∈ range (2*H+1), oddLaw H i * i) = H ∧
    (∀ j, j < 2*H → ∑ i ∈ range (2*H+1), oddLaw H i * (i:ℝ)^j =
      ∑ i ∈ range (2*H+1), Sampling.bin (2*H) (1/2) i * (i:ℝ)^j) ∧
    let e := conditionedLoss H / H - binLoss (2*H) H / H
    e = (↑(H-1).centralBinom:ℝ)/(H*2^(2*H)) ∧
      1 / (8*H*Real.sqrt H) ≤ e ∧ e ≤ 1 / (4*H*Real.sqrt H) := by
  refine ⟨?_,mass (by omega),mean (by omega),?_,increase (by omega) he,sharpness h he⟩
  · intro i
    unfold oddLaw original
    split <;> positivity
  intro j hj
  rw [moments hj]
  exact sum_congr rfl (fun i hi => by rw [fair (Nat.le_of_lt_succ (mem_range.mp hi))])

end PolylogExtractors.Harvest.Parity

end

/-! ## The two applications with one common rate exponent -/

section

namespace PolylogExtractors.Harvest
open Classical Finset Maximum

/-- The exact ordinary-length theorem supplies both applications. -/
theorem applications (A : ℕ) (h : Ordinary A) : Predictions A ∧ Views A :=
  ⟨predictions h,views h⟩

theorem result : ∃ A : ℕ, 1 ≤ A ∧ Ordinary A ∧ Predictions A ∧ Views A := by
  obtain ⟨A,a,_,_,o,_⟩ := Maximum.lengths
  exact ⟨A,a,o,applications A o⟩

end PolylogExtractors.Harvest

end

/-! ## Pointwise predictions for all literals of a large conjunction -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Predict

open WalshRank hiding Word
variable {n h k v d : ℕ} {P : Word n → Word n → Prop}

/-- Sign table equal to one where the predicate holds and minus one elsewhere. -/
abbrev Test (P : Word n → Word n → Prop) : Table n := fun x y => sign (P x y)
/-- Complex probabilistic rank of the sign table is at most `2^v` at error ⅓. -/
abbrev Cheap (P : Word n → Word n → Prop) (v : ℕ) := Low (Test P) v
/-- The complex sign matrix has ordinary rank at most `2^v`. -/
abbrev Exact (P : Word n → Word n → Prop) (v : ℕ) := (liftTable (Test P)).rank ≤ 2^v

theorem test_sign (P : Word n → Word n → Prop) : IsSign (Test P) := by
  intro x y
  by_cases b : P x y <;> simp [Test,sign,b]

theorem exact_protocol {I : Type} [Fintype I]
    (f : Word n → I) (g : I → Word n → Prop)
    (b : Fintype.card I ≤ 2^v) : Exact (fun x y => g (f x) y) v := by
  let M : Matrix I (Word n) ℂ := Matrix.of fun i y => (sign (g i y) : ℂ)
  exact (M.rank_submatrix_le f id).trans ((Matrix.rank_le_card_height M).trans b)

theorem exact_rank (e : Exact P v) (h : ℕ) :
    PRank (Test P) (2^v) ((2:ℝ)^h)⁻¹ := by
  refine ⟨Unit,inferInstance,fun _ => 1,fun _ => liftTable (Test P),
    fun _ => zero_le_one,by simp,fun _ => e,?_⟩
  intro x y
  simp [liftTable]

theorem amplify_rank (e : Cheap P v) (h : 1 ≤ k) :
    PRank (Test P) (2^((v+1)*(32*k))) ((2:ℝ)^k)⁻¹ := by
  rw [pow_mul,pow_succ']
  exact amplify n _ _ _ (Nat.one_le_pow _ _ (by decide)) h (test_sign P) e

theorem many {I : Type} [Fintype I] (p : I → Word n → Word n → Prop)
    (hh : 1 ≤ h) (s : Fintype.card I ≤ 2^h)
    (e : ∀ i, PRank (Test (p i)) (2^v) ((2:ℝ)^(h+4))⁻¹) :
    Cheap (fun x y => ∀ i, p i x y) (128*h*(h+v+1)) := by
  let u := (Fintype.equivFin I).symm
  have eq : Test (fun x y => ∀ i, p i x y) = Gates.gate (fun i => Test (p (u i))) := by
    funext x y
    by_cases b : ∀ i, p i x y
    · simp [Gates.gate,Gates.phase,Test,sign,b]
    obtain ⟨i,w⟩ := not_forall.mp b
    obtain ⟨i,rfl⟩ := u.surjective i
    have f : ∃ j, Test (p (u j)) x y = -1 := ⟨i,ite_eq_right w⟩
    simp only [Gates.gate,f,Gates.phase,ite_true]
    exact ite_eq_right b
  unfold Cheap
  rw [eq]
  exact Gates.gate_simulation _ _ _ _ _ hh s (fun _ => test_sign _) (fun _ => e _)

end PolylogExtractors.ChangeCurve.Predict

end

/-! ## Specifying the first rows by a conjunction of literals -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Predict

open WalshRank hiding Word
variable {n h k v d : ℕ} {P : Word n → Word n → Prop}

open Mosaic Mosaic.Joint

/-- Log rank allowance for testing a packed nonzero value via row conditions. -/
@[expose] def listCost (a r : ℕ) := 128*a*(a+(r+1)*(32*(a+4))+1)

theorem fixed_predicate (b : Prop) (v : ℕ) : Cheap (fun _ _ : Word n => b) v :=
  Low.constant n v _

theorem complement (g : Cheap P v) : Cheap (fun x y => ¬ P x y) v := by
  have e : Test (fun x y => ¬ P x y) = fun x y => -1 * Test P x y := by
    funext x y
    by_cases h : P x y <;> simp [Test,sign,h]
  unfold Cheap
  rw [e]
  exact Low.scale g _

variable {a p : ℕ}

theorem first_predict (E : Word n → Finset (Cuts.State a))
    (hp : 1 ≤ a) (S : Finset (Cuts.State a)) (hs : S.card ≤ p)
    (h : ∀ i, Cheap (fun x y => i ∈ E (x+y)) v) :
    Cheap (fun x y => firstRows p (E (x+y)) = S) (listCost a v) := by
  let r (i : Cuts.State a) (x y : Word n) :=
    if i ∈ S then i ∈ E (x+y) else if banned p S i then i ∉ E (x+y) else True
  have eq : (fun x y => firstRows p (E (x+y)) = S) = fun x y => ∀ i, r i x y := by
    funext x y
    rw [first_iff hs]
    apply propext
    constructor
    · rintro ⟨u,w⟩ i
      dsimp only [r]
      split
      · exact u ‹_›
      split
      · exact fun h => w i h ‹_›
      trivial
    · refine fun e => ⟨fun i hi => ?_,fun i hi b => ?_⟩
      · simpa [r,hi] using e i
      · simpa [r,b.1,b,hi] using e i
  rw [eq]
  apply many r hp (by simp [Cuts.State])
  intro i
  apply amplify_rank _ (by omega)
  by_cases b : i ∈ S
  · simpa [r,b] using h i
  by_cases c : banned p S i
  · simpa [r,b,c] using complement (h i)
  simpa [r,b,c] using (fixed_predicate (n := n) True v)

end PolylogExtractors.ChangeCurve.Predict

end

/-! ## Cheap masks under arbitrary separate substitutions -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Hybrid

variable {X Y I U W : Type} {k n m d r t s j : ℕ} {p : Seed}

open Predict
variable {C D : X → Y → Prop} {v u : ℕ}

/-- All separate substitutions of `n`-bit inputs yield tests satisfying `Cheap` at exponent `v`. -/
@[expose] def Easy (n : ℕ) (C : X → Y → Prop) (v : ℕ) :=
  ∀ (σ : Word n → X) (τ : Word n → Y), Cheap (fun x y => C (σ x) (τ y)) v

theorem Easy.congr (a : Easy n C v) (e : ∀ x y, C x y ↔ D x y) : Easy n D v := by
  rwa [show D = C by funext x y; exact propext (e x y).symm]

theorem Easy.mono (a : Easy n C v) (e : v ≤ u) : Easy n C u :=
  fun _ _ => Low.mono (a _ _) e

theorem Easy.constant (b : Prop) (v : ℕ) : Easy n (fun (_ : X) (_ : Y) => b) v :=
  fun _ _ => fixed_predicate _ _

theorem Easy.neg (a : Easy n C v) : Easy n (fun x y => ¬C x y) v :=
  fun _ _ => complement (a _ _)

theorem Easy.ne (f : X → U) (g : Y → U) :
    Easy n (fun x y => f x ≠ g y) 7 := by
  intro σ τ
  obtain ⟨Ω,i,p,M,hp,hs,hM,he⟩ := WalshRank.Gates.hash_leaf n 1 0 1 _ le_rfl le_rfl
    (WalshRank.Gates.equality_leaf n _ (f ∘ σ) (g ∘ τ))
  refine ⟨Ω,i,p,M,hp,hs,hM,fun x y => ?_⟩
  have e : Predict.Test (fun x y => f (σ x) ≠ g (τ y)) x y =
      WalshRank.Gates.phase ((f ∘ σ) x = (g ∘ τ) y) := by
    by_cases b : f (σ x) = g (τ y) <;>
      simp [Predict.Test,sign,WalshRank.Gates.phase,b]
  rw [e]
  exact (he x y).trans (by norm_num)

theorem Easy.eq (f : X → U) (g : Y → U) :
    Easy n (fun x y => f x = g y) 7 :=
  (Easy.ne f g).neg.congr (fun _ _ => not_not)

theorem Easy.left (P : X → Prop) : Easy n (fun x (_ : Y) => P x) 7 :=
  (Easy.eq P (fun _ => True)).congr (fun _ _ => by simp)

theorem Easy.right (P : Y → Prop) : Easy n (fun (_ : X) y => P y) 7 :=
  (Easy.eq (fun _ => True) P).congr (fun _ _ => by simp)

end PolylogExtractors.ChangeCurve.Hybrid

end

/-! ## Conjunctions, unary restrictions and numerical rank budgets -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Hybrid

variable {X Y I U W : Type} {k n m d r t s j : ℕ} {p : Seed}

open Predict
variable {C D : X → Y → Prop} {v u : ℕ}

/-- Log rank bound for a conjunction of at most `r` tests of exponent `v`. -/
@[expose] def price (r v : ℕ) := 398*r*(v+1)

theorem Easy.all [Fintype I] (P : I → X → Y → Prop) (s : Fintype.card I ≤ r)
    (h : ∀ i, Easy n (P i) v) :
    Easy n (fun x y => ∀ i, P i x y) (price r v) := by
  let e := (Fintype.equivFin I).symm
  intro σ τ
  have f := Low.intersections_bound n (Fintype.card I) v (fun i x y => P (e i) (σ x) (τ y))
    (fun i => h _ σ τ)
  apply Low.mono _ (Nat.mul_le_mul_right (v+1) (Nat.mul_le_mul_left 398 s))
  simpa only [e.surjective.forall] using f

theorem Easy.on (E : Finset I) (P : I → X → Y → Prop) (s : E.card ≤ r)
    (h : ∀ i ∈ E, Easy n (P i) v) :
    Easy n (fun x y => ∀ i ∈ E, P i x y) (price r v) := by
  apply (Easy.all (fun i : E => P i.val) (by simpa using s : Fintype.card E ≤ r)
    (fun i => h i i.property)).congr
  simp

theorem Easy.andSame (a : Easy n C v) (b : Easy n D v) :
    Easy n (fun x y => C x y ∧ D x y) (price 2 v) := by
  apply (Easy.all (fun i : Bool => if i then C else D) (by simp : Fintype.card Bool ≤ 2)
    (v := v) (n := n) ?_).congr
  · simp [and_comm]
  intro i
  cases i
  · exact b
  · exact a

/-- Log rank budget for conjoining two tests with exponents `u` and `v`. -/
@[expose] def both (u v : ℕ) := price 2 (u+v)

theorem Easy.and (a : Easy n C v) (b : Easy n D u) :
    Easy n (fun x y => C x y ∧ D x y) (both v u) :=
  (a.mono (Nat.le_add_right _ _)).andSame (b.mono (Nat.le_add_left _ _))

theorem Easy.pre (a : Easy n C v) (f : U → X) (g : W → Y) :
    Easy n (fun x y => C (f x) (g y)) v :=
  fun σ τ => a (f ∘ σ) (g ∘ τ)

end PolylogExtractors.ChangeCurve.Hybrid

end
