module

public import PEInputSizes

public section
noncomputable section

/-! # The projected entropy cost of the matched blocks -/

section

open Classical Finset

namespace PolylogExtractors.Matched
local notation "𝔽" => ZMod 2
open Tower
variable {q n m l j : ℕ}
variable (p : MultiShift.Plan) {u ρ : ℕ}

/-- Entropy requirement on paired blocks, proportional to `(ρ+1)² L`. -/
@[expose] def fee (ρ : ℕ) := 4096*(196*(ρ+1))^2*(1000*p.L)

theorem sum_pairing (e : p.d+m=n) {ν : Word n → ℝ} {k : ℕ} (hν : Source ν k)
    (h : q*p.L+q*p.L ≤ m) (hk : fee p ρ+(n-(q*p.L+q*p.L)) ≤ k)
    (a : Word p.addr) :
    Fresh.Paired (fair n) ν
      (fun x y => p.encode (base p q (window m p.d x+window m p.d y)))
      (fun x y => p.encode (drift p q a (window m p.d x+window m p.d y))) ρ := by
  have h₁ := ends_cap e h (Examples.uniform (le_refl n))
    (v := q*p.L+q*p.L) (by omega)
  have h₂ := ends_cap e h hν hk
  simp only [base,blocks,drift,against,ends_add]
  exact summed p.encode (ends (q*p.L) (p.direction m a)) h₁ h₂ le_rfl

theorem sum_expose (e : p.d+m=n) (ν g : Word n → ℝ) (F : Word n → Word m → ℝ) :
    (∑ x, ∑ y, fair n x * ν y *
      (g y * F y (window m p.d x + window m p.d y))) =
      ∑ y, ν y * (g y * avg (F y)) := by
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [mul_assoc,Bit.fair_avg]
  rw [split_avg e]
  simp only [tail_glue,Avg.cmul]
  rw [Avg.const]
  exact congrArg (fun t => ν y * (g y * t)) (Avg.reindex (Equiv.addRight _) (F y))

end PolylogExtractors.Matched

end

/-! ## Separating pair membership after the prescriptions -/

section

open Classical Finset

namespace PolylogExtractors.Matched
local notation "𝔽" => ZMod 2
open Tower
variable {q n m l j : ℕ}
variable (p : MultiShift.Plan) {u ρ : ℕ}
variable {r : ℕ} (e : p.d+r=n) (h : Weave r n (q*p.L) m)

/-- Reconstruct the two inputs from the prefix and woven word before applying `F`. -/
@[expose] def pairRow (F : Word n → Word n → ℝ) (z : Input p m) :=
  F (glue e z.1 (first h z.2)) (second h z.2)

theorem pair_separated {F : Word n → Word n → ℝ}
    (hf : Fresh.ClassTest ρ u F)
    {I : Finset (Suffix p)} (hi : I.card * (u+4) ≤ 1000*p.L)
    (a : Word p.addr) (v b : Word p.L) :
    Fresh.Separated ρ p.L (fun x y =>
      drawn p q I a (pairRow p e h F) (weave h (window r p.d x) y) v b) := by
  let X (i : Suffix p) (x : Word n) :=
    glue e (tag p q m a (p.decode v) (p.decode b) i)
      (window r p.d x+first h (p.W m a i))
  let Y (i : Suffix p) (y : Word n) := y + second h (p.W m a i)
  have hw : Weight (fun _ : Word n => (1:ℝ)) := fun _ => by simp
  simpa only [drawn,pairRow,sample,first_add,second_add,first_weave,
    second_weave,X,Y,one_mul] using hf.product I hi X Y hw

include e in
theorem pair_expose (G : Word m → ℝ) :
    (∑ x, ∑ y, fair n x * fair n y * G (weave h (window r p.d x) y)) =
      avg G := by
  simp only [mul_assoc,← mul_sum,Bit.fair_avg]
  rw [split_avg e]
  simp only [tail_glue,Avg.const]
  exact (Avg.product (fun z => G (cloth h z))).symm.trans (Avg.reindex (cloth h) G)

end PolylogExtractors.Matched

end

/-! ## The joint test at fixed nonconstant frequency -/

section

open Classical Finset

namespace PolylogExtractors.Fresh
variable {n m l u d h k ρ : ℕ}

theorem Paired.bound {Q B : Word n → Word n → Word l} {μ ν : Word n → ℝ} {F}
    (h : Paired μ ν Q B ρ) (hl : 1 ≤ l) (hμ : Source μ 0) (hν : Source ν 0)
    (hf : Separated ρ l F) (r : Word l) (hr : r ≠ 0) (s : Word l) :
    |∑ x, ∑ y, μ x * ν y * F x y * phase r (Q x y) * phase s (B x y)| ≤ 1/(2:ℝ)^(10*l) := by
  obtain ⟨m,u,v,a,b,f,g,hroom,ha,hb,hf',hg',hphase⟩ := h r hr s
  obtain ⟨k,z,left,right,E,h₁,h₂,tests,hz,hk,e⟩ := hf
  refine le_trans (le_of_eq ?_) (observe hl hroom hμ hν ha hb
    (times h₁ hf') (times h₂ hg') E tests hz (by simpa only [Fintype.card_fin] using hk))
  apply congrArg abs
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [mul_assoc _ (phase _ _),hphase,e]
  ac_rfl

end PolylogExtractors.Fresh

end

/-! ## One atom of the fresh constant term -/

section

open Classical Finset

namespace PolylogExtractors.Fresh
variable {n m l u d h k ρ : ℕ}
variable {X : Type} [Fintype X] {Q B : X → Word l} {F : X → ℝ} {ε : ℝ}
open Fourier

theorem centered (he : 0 ≤ ε) (bias : ∀ r : Word l, r ≠ 0 → ∀ s,
    |∑ x, F x * phase r (Q x) * phase s (B x)| ≤ ε) (v s : Word l) :
    |∑ x, (F x * phase s (B x)) * ((if Q x = v then 1 else 0) - 1/(2:ℝ)^l)| ≤ ε := by
  simp_rw [AdviceLift.centered,← Avg.cmul]
  rw [← Avg.sum]
  refine (Avg.abs_le _).trans (Avg.le fun r => ?_)
  by_cases h : r = 0
  · simpa [h] using he
  simp only [ite_eq_right h]
  have e (x : X) : F x * phase s (B x) * (phase r (Q x) * phase r v) =
      F x * phase r (Q x) * phase s (B x) * phase r v := by ac_rfl
  simp only [e,← sum_mul,abs_mul,abs_phase,mul_one]
  exact bias r h s

theorem atom (he : 0 ≤ ε) (bias : ∀ r : Word l, r ≠ 0 → ∀ s,
    |∑ x, F x * phase r (Q x) * phase s (B x)| ≤ ε) (v w : Word l) :
    |∑ x, F x * ((if Q x = v then 1 else 0) - 1/(2:ℝ)^l) *
      (if B x = w then 1 else 0)| ≤ ε := by
  simp_rw [AdviceLift.atom (B _) w,← Avg.cmul]
  rw [← Avg.sum]
  refine (Avg.abs_le _).trans (Avg.le fun s => ?_)
  let g x := (if Q x = v then 1 else 0) - 1/(2:ℝ)^l
  have e (x : X) : F x * g x * (phase s (B x) * phase s w) =
      F x * phase s (B x) * g x * phase s w := by ac_rfl
  change |∑ x, F x * g x * (phase s (B x) * phase s w)| ≤ ε
  simp only [e,← sum_mul,abs_mul,abs_phase,mul_one]
  exact centered he bias v s

end PolylogExtractors.Fresh

end

/-! ## Replace the quadratic value while keeping the polar value -/

section

open Classical Finset

namespace PolylogExtractors.Fresh
variable {n m l u d h k ρ : ℕ}
variable {X : Type} [Fintype X] {Q B : X → Word l} {F : X → ℝ} {ε : ℝ}
open Fourier

private theorem difference (x y : Word l) (G : Word l → Word l → ℝ) :
    G x y - avg (fun a => G a y) =
    ∑ a, ∑ b, G a b * ((if x = a then 1 else 0) - 1/(2:ℝ)^l) *
      (if y = b then 1 else 0) := by
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,↓reduceIte]
  simp only [mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,sum_ite_eq,mem_univ,↓reduceIte]
  rw [avg,TV.card_real,← sum_mul,mul_one_div]

theorem refresh (G : Word l → Word l → X → ℝ) (he : 0 ≤ ε)
    (h : ∀ a b, ∀ r : Word l, r ≠ 0 → ∀ s,
      |∑ x, G a b x * phase r (Q x) * phase s (B x)| ≤ ε) :
    |(∑ x, G (Q x) (B x) x) - ∑ x, avg (fun a => G a (B x) x)| ≤ (2:ℝ)^(2*l)*ε := by
  rw [← sum_sub_distrib]
  have e (x : X) := difference (Q x) (B x) (fun a b => G a b x)
  simp only [e]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h₁ (a : Word l) := sum_le_sum (s := univ) fun b _ => atom he (h a b) a b
  have h₂ := sum_le_sum (s := univ) fun a _ => (abs_sum_le_sum_abs _ _).trans (h₁ a)
  simp only [sum_const,card_univ,nsmul_eq_mul,TV.card_real,← mul_assoc,← pow_add,← two_mul] at h₂
  refine le_trans (le_of_eq ?_) h₂
  exact sum_congr rfl fun _ _ => congrArg abs sum_comm

end PolylogExtractors.Fresh

end

/-! ## Uniformity with both prescriptions kept in the test -/

section

open Classical Finset

namespace PolylogExtractors.Fresh
variable {n m l u d h k ρ : ℕ}

theorem Paired.replace {Q B : Word n → Word n → Word l} {μ ν : Word n → ℝ}
    (h : Paired μ ν Q B ρ) (hl : 1 ≤ l) (hμ : Source μ 0) (hν : Source ν 0)
    (F : Word l → Word l → Word n → Word n → ℝ) (hf : ∀ a b, Separated ρ l (F a b)) :
    |(∑ x, ∑ y, μ x * ν y * F (Q x y) (B x y) x y) -
      ∑ x, ∑ y, μ x * ν y * avg (fun w => F w (B x y) x y)| ≤ 1/(2:ℝ)^(8*l) := by
  let U (a b : Word l) (z : Word n × Word n) := μ z.1 * ν z.2 * F a b z.1 z.2
  have hc := refresh (Q := fun z => Q z.1 z.2) (B := fun z => B z.1 z.2) U
    (show (0:ℝ) ≤ 1/2^(10*l) by positivity) (by
      intro a b r hr s
      rw [Fintype.sum_prod_type]
      exact h.bound hl hμ hν (hf a b) r hr s)
  simp only [U,Fintype.sum_prod_type,Avg.cmul] at hc
  refine hc.trans_eq ?_
  rw [show 10*l = 2*l+8*l by omega,pow_add,← mul_div_assoc,mul_one]
  field_simp

end PolylogExtractors.Fresh

end

/-! ## A fresh quadratic value on the pair input -/

section

open Classical Finset

namespace PolylogExtractors.Matched
local notation "𝔽" => ZMod 2
open Tower
variable {q n m l j : ℕ}
variable (p : MultiShift.Plan) {u ρ : ℕ}
variable {r : ℕ} (e : p.d+r=n) (h : Weave r n (q*p.L) m)

include e in
theorem pair_pairing (hk : fee p ρ ≤ q*p.L) (a : Word p.addr) :
    Fresh.Paired (fair n) (fair n)
      (fun x y => p.encode (base p q (weave h (window r p.d x) y)))
      (fun x y => p.encode (drift p q a (weave h (window r p.d x) y))) ρ := by
  have hb := h.snd
  have h₁ := after_cap e h.fst (Examples.uniform (le_refl n)) (v := q*p.L) (by omega)
  have h₂ := first_cap hb (Examples.uniform (le_refl n)) (v := q*p.L) (by omega)
  simp only [base,blocks,drift,against,end_weave]
  exact paired p.encode (ends (q*p.L) (p.direction m a)) h₁ h₂
    (Nat.add_le_add_left hk _)

theorem pair_refresh (hl : 1 ≤ p.L) (hk : fee p ρ ≤ q*p.L)
    {F : Word n → Word n → ℝ} (hf : Fresh.ClassTest ρ u F)
    {I : Finset (Suffix p)} (hi : I.card * (u+4) ≤ 1000*p.L)
    (a : Word p.addr) :
    |avg (fun c => ∏ i ∈ I, pairRow p e h F (pull p q (a,c) i)) -
      avg (redraw p q I a (pairRow p e h F))| ≤ 1/(2:ℝ)^(8*p.L) := by
  have hn := Examples.uniform (Nat.zero_le n)
  have H := (pair_pairing p e h hk a).replace hl hn hn
    (fun v b x y =>
      drawn p q I a (pairRow p e h F) (weave h (window r p.d x) y) v b)
    (pair_separated p e h hf hi a)
  have hq : q*p.L + q*p.L ≤ m := h.fit ▸ Nat.le_add_right _ _
  simp only [draw p hq] at H
  rw [← pair_expose p e h (fun c => ∏ i ∈ I, pairRow p e h F (pull p q (a,c) i)),
    ← pair_expose p e h (redraw p q I a (pairRow p e h F))]
  exact H

end PolylogExtractors.Matched

end

/-! ## Reassembling prescribed prefixes with their original probabilities -/

section

open Classical Finset

namespace PolylogExtractors.Fresh
variable {n m l u d h k ρ : ℕ}

variable {μ ν : Word n → ℝ}

private theorem assemble (t : Word n → Word d) (F : Word n → Word n → ℝ) :
    (∑ z, ∑ x, ∑ y, μ x * ν y * (if t y = z then F x y else 0)) =
    ∑ x, ∑ y, μ x * ν y * F x y := by
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp only [mul_ite,mul_zero,sum_ite_eq,mem_univ,↓reduceIte]

private theorem gate (u v : Word d) (f : Word l → ℝ) :
    (avg fun a => if u = v then f a else 0) = if u = v then avg f else 0 := by
  by_cases h : u = v <;> simp only [h,↓reduceIte,Avg.czero]

theorem Paired.prefix {Q B : Word n → Word n → Word l}
    (h : Paired μ ν Q B ρ) (hl : 1 ≤ l) (hμ : Source μ 0) (hν : Source ν 0)
    (t : Word n → Word d) (F : Word l → Word l → Word n → Word n → ℝ)
    (hf : ∀ z a b, Separated ρ l (fun x y => if t y = z then F a b x y else 0)) :
    |(∑ x, ∑ y, μ x * ν y * F (Q x y) (B x y) x y) -
      ∑ x, ∑ y, μ x * ν y * avg (fun w => F w (B x y) x y)| ≤
      (2:ℝ)^d * (1/2^(8*l)) := by
  have hb (z : Word d) := h.replace hl hμ hν
    (fun a b x y => if t y = z then F a b x y else 0) (hf z)
  simp only [gate] at hb
  have hc := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) fun z _ => hb z)
  rw [sum_sub_distrib,assemble,assemble,sum_const,card_univ,nsmul_eq_mul,TV.card_real] at hc
  exact hc

end PolylogExtractors.Fresh

end

/-! ## One fresh field element with the disclosure retained -/

section

open Classical Finset

namespace PolylogExtractors.Matched
local notation "𝔽" => ZMod 2
open Tower
variable {q n m l j : ℕ}
variable (p : MultiShift.Plan) {u ρ : ℕ}

theorem sum_refresh (e : p.d+m=n) {ν : Word n → ℝ} {k : ℕ} (hν : Source ν k)
    (hl : 1 ≤ p.L) (h : q*p.L+q*p.L ≤ m) (hk : fee p ρ+(n-(q*p.L+q*p.L)) ≤ k)
    {F : Word n → Word n → ℝ} (hf : Fresh.ClassTest ρ u F) {g : Word n → ℝ}
    (hg : Weight g) {I : Finset (Suffix p)} (hi : I.card * (u+4) ≤ 1000*p.L)
    (a : Word p.addr) :
    |(∑ y, ν y * (g y * avg (fun c => ∏ i ∈ I, sumRow p e F y (pull p q (a,c) i)))) -
      ∑ y, ν y * (g y * avg (redraw p q I a (sumRow p e F y)))| ≤
      (2:ℝ)^p.d * (1/2^(8*p.L)) := by
  have H := (sum_pairing p e hν h hk a).prefix hl (Examples.uniform (Nat.zero_le n))
    (Mosaic.drop_cap hν) (window p.d 0)
    (fun v b x y =>
      g y * drawn p q I a (sumRow p e F y) (window m p.d x+window m p.d y) v b)
    (sum_separated p e hf hg hi q a)
  simp only [draw p h,Avg.cmul] at H
  rw [← sum_expose p e ν g (fun y c => ∏ i ∈ I, sumRow p e F y (pull p q (a,c) i)),
    ← sum_expose p e ν g (fun y => redraw p q I a (sumRow p e F y))]
  exact H

end PolylogExtractors.Matched

end

/-! ## Uniformity of a nonzero linear functional of the tail -/

section

open Classical Finset

namespace PolylogExtractors.Matched
local notation "𝔽" => ZMod 2
open Tower
variable {q n m l j : ℕ}

theorem push_uniform {X Y : Type} [Fintype X] [Nonempty X] [AddGroup X]
    [Fintype Y] [Nonempty Y] [AddGroup Y] {f : X → Y}
    (ha : ∀ x z, f (x+z) = f x + f z)
    (hs : Function.Surjective f) (g : Y → ℝ) :
    avg (fun x => g (f x)) = avg g := by
  have h (y : Y) : avg (fun x => g (f x+y)) = avg (fun x => g (f x)) := by
    obtain ⟨v,rfl⟩ := hs y
    simp only [← ha]
    exact Avg.reindex (Equiv.addRight v) (fun x => g (f x))
  have hc := Avg.interchange (fun x y => g (f x+y))
  simp only [h,Avg.const] at hc
  rw [← hc]
  exact (Avg.cong (fun x => Avg.reindex (Equiv.addLeft (f x)) g)).trans (Avg.const _)

theorem ends_onto {b : ℕ} (h : b+b ≤ m) :
    Function.Surjective (ends (n := m) b) := by
  intro z
  let c := glue (Nat.add_sub_of_le h) (glue rfl z.1 z.2) 0
  refine ⟨c,?_⟩
  rw [ends,← Readout.Stream.in_prefix (by omega : 0+b ≤ b+b) c,
    ← Readout.Stream.in_prefix (le_refl (b+b)) c]
  simp only [c,head_glue,tail_glue]

variable (p : MultiShift.Plan)

theorem drift_onto (h : q*p.L+q*p.L ≤ m) (a : Word p.addr)
    (hn : window (q*p.L) 0 (p.direction m a) ≠ 0) :
    Function.Surjective (drift p q a (m := m)) := by
  intro z
  obtain ⟨v,hv⟩ := onto p.encode _ hn z
  obtain ⟨c,hc⟩ := ends_onto h (0,v)
  refine ⟨c,?_⟩
  rw [drift,against,hc,polar]
  change pair p.encode 0 _ + pair p.encode v (window _ 0 _) = _
  dsimp only at hv
  rw [hv]
  simp [pair]

end PolylogExtractors.Matched

end
