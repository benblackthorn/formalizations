module

public import PEDenseTiltLinear

public section
noncomputable section

/-! # A common bound for the two coefficient tests -/

section

namespace PolylogExtractors.Dense.Last
open Tilt Classical Real

variable {a σ τ ξ b M : ℝ}

theorem weights (hσ : 0 ≤ σ) (hσ' : σ ≤ M) (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1)
    (hb : |b| = 1) (ha : 0 ≤ a) (ha' : a ≤ M) (hm : 1 ≤ M) :
    |weight₁ a σ ξ b| ≤ 16*M ∧ |weight₂ ξ b| ≤ 16*M := by
  have h : |ξ*b| ≤ 1 := by rw [abs_mul,hb,mul_one,abs_of_nonneg hξ];exact hξ'
  have e := abs_le.mp (linear_bounds a σ).2
  have t : |1-2*a+linear a σ| ≤ 5*M := abs_le.mpr ⟨by linarith, by linarith⟩
  have v : |ξ*b*(1-2*a+linear a σ)| ≤ 5*M := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h).trans t
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  obtain ⟨v₁,v₂⟩ := abs_le.mp v
  unfold weight₁ weight₂
  rw [abs_le,abs_le]
  constructor <;> constructor <;> linarith

variable {I J S : Type} [Fintype I] [Fintype J] {key : J → S}
    {f : I × J → ℝ} {e : ℝ}

@[expose] def Cost (key : J → S) (f : I × J → ℝ) (e : ℝ) : Prop :=
  ∀ Q : I → S → ℝ, (∀ i s, |Q i s| ≤ 1) →
    |avg (fun z : I × J => Q z.1 (key z.2) * f z)| ≤ e

theorem Cost.bound (h : Cost key f e) {B : ℝ} (hb : 0 < B)
    (Q : I → S → ℝ) (hQ : ∀ i s, |Q i s| ≤ B) :
    avg (fun z : I × J => Q z.1 (key z.2) * f z) ≤ B*e := by
  have l := (abs_le.mp (h (fun i s => Q i s / B) (fun i s => by
    rw [abs_div,abs_of_pos hb,div_le_iff₀ hb,one_mul]
    exact hQ _ _))).2
  simp only [div_mul_eq_mul_div,Avg.div] at l
  exact ((div_le_iff₀ hb).mp l).trans_eq (mul_comm e B)

end PolylogExtractors.Dense.Last

end

/-! ## Averaging the two tests over the uniform cell space -/

section

namespace PolylogExtractors.Dense.Last
open Tilt Classical Real

variable {I J S : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {key : J → S} {a : I → ℝ} {mark : S → ℝ} {z : I × J → ℕ}
    {e σ τ ξ M : ℝ}

structure Parameters (σ τ ξ M e : ℝ) : Prop where
  large : 1 ≤ σ
  upper : σ ≤ M
  nonneg : 0 ≤ ξ
  small : ξ ≤ 1
  price : ξ*(64*(1+2*σ)) ≤ 1
  tilt : 0 ≤ τ
  margin : (τ*M)^2 + 32*M*e ≤ ξ*τ/2

@[expose] def goal (τ : ℝ) (mark : S → ℝ) (key : J → S) (a : I → ℝ) (x : I × J) :=
  (1+τ*mark (key x.2))*a x.1

theorem total (p : Parameters σ τ ξ M e) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ M)
    (hm : avg (fun x : I × J => a x.1) = σ^2)
    (hb : ∀ s, |mark s| = 1) (hz : avg (fun j => mark (key j)) = 0)
    (one : Cost key (fun x => (z x:ℝ) - goal τ mark key a x) e)
    (two : Cost key (fun x => (z x:ℝ)*(z x-1) - (goal τ mark key a x)^2) e) :
    4*σ * avg (fun x : I × J => pos (a x.1-z x)) ≤ 2*σ^2 := by
  have hσ := zero_le_one.trans p.large
  have hM := p.large.trans p.upper
  have hB : 0 < 16*M := by linarith
  have hh := Avg.mono fun x : I × J =>
    certificate hσ p.nonneg p.price (hb (key x.2)) p.tilt (ha x.1).1 (ha x.1).2 (z x)
  have hw i s := weights hσ p.upper p.nonneg p.small (hb s) (ha i).1 (ha i).2 hM
  have h₁ := one.bound hB (fun i s => weight₁ (a i) σ ξ (mark s)) (fun i s => (hw i s).1)
  have h₂ := two.bound hB (fun _ s => weight₂ ξ (mark s)) (fun i s => (hw i s).2)
  have h₃ : avg (fun x : I × J => mark (key x.2)*signedPart (a x.1) σ τ ξ) = 0 := by
    rw [Avg.product]
    simp only [Avg.mulc,hz,zero_mul,Avg.czero]
  dsimp only [goal] at h₁ h₂
  simp only [Avg.add,Avg.sub,Avg.cmul,Avg.const,hm,h₃] at hh
  have h₀ := le_mul_of_one_le_right (div_nonneg (mul_nonneg p.nonneg p.tilt) (by norm_num :
    (0:ℝ) ≤ 2)) (one_le_pow₀ p.large (n:=2))
  linarith only [h₀,p.margin,hh,h₁,h₂]

end PolylogExtractors.Dense.Last

end

/-! ## Rounding works at every integral loss, including odd losses -/

section

namespace PolylogExtractors.Dense.Last
open Tilt Classical Real

abbrev tau (B : ℕ) : ℝ := 1/2^(10*B)
abbrev xi (B : ℕ) : ℝ := 1/2^(4*B)
abbrev err (B : ℕ) : ℝ := 16*(1/2^(512*B))

theorem parameters {B r m : ℕ} (hB : 20 ≤ B) (hr : r ≤ m) (hm : m ≤ B) :
    Parameters (√((2:ℝ)^r)) (tau B) (xi B) (2^m) (err B) := by
  have h : (1:ℝ) ≤ 2^r := one_le_pow₀ one_le_two
  have h' : (1:ℝ) ≤ 2^m := one_le_pow₀ one_le_two
  have hs : √((2:ℝ)^r) ≤ 2^m := (Real.sqrt_le_iff.mpr ⟨by positivity,by
    exact le_trans (pow_le_pow_right₀ one_le_two hr) (le_self_pow₀ h' (by decide : 2 ≠ 0))⟩)
  unfold tau xi err
  refine ⟨by simpa using Real.sqrt_le_sqrt h,hs,by positivity,?_,?_,by positivity,?_⟩
  · exact (div_le_one (by positivity)).mpr (one_le_pow₀ one_le_two)
  · rw [one_div,inv_mul_le_iff₀ (by positivity),mul_one]
    refine le_trans ?_ (pow_le_pow_right₀ one_le_two (by omega : m+8 ≤ 4*B))
    rw [pow_add]
    linarith only [hs,h']
  have h₁ : (1/2^(10*B)*(2:ℝ)^m)^2 ≤ (1/2^(4*B))*(1/2^(10*B))/4 := by
    rw [mul_pow,div_pow,one_pow,← pow_mul,← pow_mul, mul_comm (1 / _),mul_one_div,
      one_div_mul_one_div]
    field_simp
    rw [show (4:ℝ) = 2^2 by norm_num]
    simp only [←pow_add]
    exact pow_le_pow_right₀ one_le_two (by omega)
  have h₂ : 32*(2:ℝ)^m*(16*(1/2^(512*B))) ≤ (1/2^(4*B))*(1/2^(10*B))/4 := by
    field_simp
    rw [show (32:ℝ)=2^5 by norm_num,show (16:ℝ)=2^4 by norm_num,show (4:ℝ)=2^2 by norm_num]
    simp only [←pow_add]
    exact pow_le_pow_right₀ one_le_two (by omega)
  linarith only [h₁,h₂]

end PolylogExtractors.Dense.Last

end

/-! ## The numerical name and its exact one-bit tilt -/

section

namespace PolylogExtractors.Dense.Hashing
open Finset Classical JointCells JointChanges.Plan Compression

variable {B d : ℕ}

@[expose] def draw (B : ℕ) (z : Word (d+d)) : Word d :=
  let p := Stagger.pieces d d z
  if number p.2 % 2^(10*B) = 0 then reset p.1 else p.1

abbrev rate (B : ℕ) (s : Word d) := 1 + Last.tau B * mark s
abbrev prob (B : ℕ) (s : Word d) := rate B s / (2:ℝ)^d

theorem draw_append (B : ℕ) (x y : Word d) :
    draw B (Fin.append x y) = if number y % 2^(10*B) = 0 then reset x else x := by
  have e : Stagger.pieces d d (Fin.append x y) = (x,y) :=
    (Stagger.pieces d d).apply_symm_apply (x,y)
  simp only [draw,e]

theorem draw_avg (h : 1 ≤ d) (hd : 10*B ≤ d) (s : Word d) :
    (avg fun z => ind (draw B z = s)) = prob B s := by
  let g := fun y : Word d => if number y % 2^(10*B) = 0 then (1:ℝ) else 0
  have r (y : Word d) : (avg fun x => ind (draw B (Fin.append x y) = s)) =
      (1+g y*mark s)/2^d := by
    by_cases t : number y % 2^(10*B) = 0
    · simpa [ind,draw_append,t,g] using reset_prob h s
    simpa [ind,draw_append,t,g] using JointChanges.Plan.single s
  rw [key_avg,Avg.interchange]
  simp only [r,Avg.div,Avg.add,Avg.const,Avg.mulc,show avg g = 1/2^(10*B) from reset_rate hd]

theorem rate_abs (B : ℕ) (s : Word d) : |rate B s| ≤ 2 := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_one,abs_mul,mark_unit,mul_one,abs_of_nonneg (by unfold Last.tau;positivity)]
  have ht : Last.tau B ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  linarith

theorem prob_unit (B : ℕ) (h : 1 ≤ d) (s : Word d) : 0 ≤ prob B s ∧ prob B s ≤ 1 := by
  have ht : Last.tau B ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have e : |Last.tau B * mark s| ≤ 1 := by
    rw [abs_mul,mark_unit,mul_one,abs_of_nonneg (by unfold Last.tau;positivity)]
    exact ht
  have hh : (2:ℝ) ≤ 2^d := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
  unfold prob
  constructor
  · exact div_nonneg (show 0 ≤ 1+Last.tau B*mark s by linarith [(abs_le.mp e).1]) (by positivity)
  exact (div_le_one (by positivity)).mpr (((le_abs_self _).trans (rate_abs B s)).trans hh)

end PolylogExtractors.Dense.Hashing

end

/-! ## A fresh primary word with every competitor and one input kept -/

section

namespace PolylogExtractors.Dense.Seed
open Spectrum Finset Classical Tables

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I] {d : ℕ}
  {u : X → Y → Word d} {v : X → Y → I → Word d} {W : X → Y → ℝ} {ε : ℝ}

theorem compare (h : Bias W (fun x y => pack (u x y) (v x y)) none ε) (he : 0 ≤ ε)
    {T : Y → (I → Word d) → Word d → ℝ} (ht : ∀ y z, Weight (T y z)) :
    Rect (fun x y => W x y *
      (T y (v x y) (u x y) - avg (T y (v x y)))) (2^((Fintype.card I+1)*d)*ε) := by
  have hw (y : Y) : Weight (fun z : Option I → Word d => T y (z ∘ some) (z none)) :=
    fun z => ht y _ _
  have H := h.test he hw
  have e (z : Option I → Word d) (t : Word d) :
      Function.update z none t ∘ some = z ∘ some := by
    funext j
    simp
  simp only [e,Function.update_self,Fintype.card_option] at H
  exact H

theorem left (h : Bias W (fun x y => pack (u x y) (v x y)) none ε) (he : 0 ≤ ε)
    {T : X → (I → Word d) → Word d → ℝ} (ht : ∀ x z, Weight (T x z)) :
    Rect (fun x y => W x y *
      (T x (v x y) (u x y) - avg (T x (v x y)))) (2^((Fintype.card I+1)*d)*ε) := by
  intro a b ha hb
  rw [sum_comm]
  simpa only [mul_comm (b _) (a _)] using compare h.swap he ht b a hb ha

theorem pay {a b c : ℕ} (h : b+c ≤ a) :
    (2:ℝ)^b*(1/2^a) ≤ 1/2^c := by
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) h

theorem loss {a b c r : ℕ} (h : b+c+r ≤ a) :
    (2:ℝ)^b*(2^c*(1/2^a)) ≤ 1/2^r := by
  rw [← mul_assoc,← pow_add]
  exact pay h

end PolylogExtractors.Dense.Seed

end

/-! ## Replacing the name at a tilted address -/

section

namespace PolylogExtractors.Dense.Hashing
open Finset Classical JointCells JointCells.Frame

export PolylogExtractors.Ordered.Prescribed
  (pick remain rest_bdd delta mix start_tilt finish_tilt factor increment_tilt)

variable {X Y : Type} [Fintype X] [Fintype Y] {B j d : ℕ}
  {u : X → Y → Word (d+d)} {v : X → Y → Fin j → Word (d+d)} {W : X → Y → ℝ} {ε : ℝ}

theorem compare_draw (h : Spectrum.Bias W (fun x y => Seed.pack (u x y) (v x y)) none ε)
    (he : 0 ≤ ε) (s : Word d) (k : Fin (j+1)) (hd : 1 ≤ d) (hb : 10*B ≤ d) :
    Tables.Rect (fun x y => W x y * delta (prob B s) s k
      (draw B ∘ v x y) (draw B (u x y))) (2^((j+1)*(d+d))*ε) := by
  let T (_ : Y) (z : Fin j → Word (d+d)) (t : Word (d+d)) :=
    remain (prob B s) s k (draw B ∘ z) * Compression.ind (draw B t = s)
  have ht (y z) : Weight (T y z) := by
    intro b
    obtain ⟨a,c⟩ := rest_bdd _ (prob_unit B hd s) s k (draw B ∘ z)
    obtain ⟨e,f⟩ := Compression.unit (draw B b = s)
    unfold T
    rw [abs_of_nonneg (mul_nonneg a e)]
    exact (mul_le_of_le_one_left e c).trans f
  have H := Seed.compare h he ht
  have e (y z b) : T y z b - avg (T y z) =
      delta (prob B s) s k (draw B ∘ z) (draw B b) := by
    unfold T delta
    rw [Avg.cmul,draw_avg hd hb,mul_sub]
  simp only [e,Fintype.card_fin] at H
  exact H

theorem delta_unit (B : ℕ) (s : Word d) (k : Fin (j+1)) (hd : 1 ≤ d)
    (z : Fin j → Word d) (b : Word d) : |delta (prob B s) s k z b| ≤ 1 := by
  have hp := prob_unit B hd s
  have hi := Compression.unit (b = s)
  have hr := rest_bdd _ hp s k z
  rw [delta,abs_mul,abs_of_nonneg hr.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hr.2).trans (abs_le.mpr ⟨by linarith,by linarith⟩)

end PolylogExtractors.Dense.Hashing

end

/-! ## The observation cuts and the omitted diagonal -/

section

namespace PolylogExtractors.Dense.Hashing
open Finset Classical Binary RatTest Spectrum

variable {n h m k d j R G w B t u : ℕ} {a : Word h → Word n} {b : Word m → Word n}
  {η : Word m → ℝ} {mode : Mode} {f : Changes h j} {g : Changes m j}
  {A : Word m → Word h → Word u} {c : Word m → Word t}
  {L : Word m → ℝ} {V : Word h → ℝ}

@[expose] def labels (A : Word m → Word h → Word u) (o : Word u) (f : Changes h j)
    (g : Changes m j) : Option (Fin j) → Word h → Word m → Prop
  | none, x,y => A y x = o
  | some i, x,y => A (g i y) (f i x) = o

theorem levels (ho : OnParts c (fun x y => A y x) w) (o : Word u) (f : Changes h j)
    (g : Changes m j) {s : Word t} {z : Fin j → Word t}
    (hs : ∀ y, η y ≠ 0 → c y = s) (hz : ∀ y, η y ≠ 0 → ∀ i, c (g i y) = z i) :
    ∀ i, Level (labels A o f g i) {y | η y ≠ 0} w := by
  rintro (_|i)
  · exact (ho s o).pull id id hs
  exact (ho (z i) o).pull (f i) (g i) (fun y hy => hz y hy i)

theorem label_iff (o : Word u) (f : Changes h j) (g : Changes m j)
    (x : Word h) (y : Word m) :
    (∀ i, labels A o f g i x y) ↔ A y x = o ∧ (∀ i, A (g i y) (f i x) = o) := by
  exact ⟨fun H => ⟨H none,fun i => H (some i)⟩,fun h i => by
    cases i; exact h.1; exact h.2 _⟩

theorem diagonal (ha : Function.Injective a) (hb : Function.Injective b) (f : Changes h j)
    (x : Word h) {y : Word m} {δ : Fin j → Word n}
    (he : ∀ i, b (g i y) = b y + δ i) :
    (∀ i, (g i y,f i x) ≠ (y,x)) ↔ neq a f δ x := by
  unfold neq
  apply forall_congr'
  intro i
  have e : g i y = y ↔ δ i = 0 := by
    rw [← hb.eq_iff,he]
    exact add_eq_left
  simp only [Prod.mk.injEq,e,ne_eq,ha.eq_iff,not_and_or,or_comm,eq_comm (a:=x)]

end PolylogExtractors.Dense.Hashing

end
