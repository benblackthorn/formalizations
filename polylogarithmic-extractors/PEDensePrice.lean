module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import PEDenseHashLast

public section
noncomputable section

/-! # Image size and the possible shifts in a dense hash cell -/

section

open Classical Finset
open scoped Pointwise

namespace PolylogExtractors.Shifts

section Counting

variable {G A : Type*} [AddGroup G] [AddZeroClass A] [DecidableEq G] [DecidableEq A]

/-- Every value in the image of the support gives a disjoint translate
of the kernel slice inside the triple sum. -/
theorem triple_image (Y : Finset G) (H : G → A)
    (lin : ∀ x y, H (x+y) = H x + H y) :
    ((Y+Y).filter fun x => H x = 0).card * (Y.image H).card ≤ (Y+Y+Y).card := by
  let D := (Y+Y).filter fun x => H x = 0
  calc
    D.card * (Y.image H).card = ∑ _z ∈ Y.image H, D.card := by
      rw [sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ z ∈ Y.image H, ((Y+Y+Y).filter fun x => H x = z).card := by
      refine sum_le_sum fun z hz => ?_
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      refine card_le_card_of_injOn (fun x => x+y) ?_ (fun _ _ _ _ e => add_right_cancel e)
      intro x hx
      obtain ⟨hu, he⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨Finset.add_mem_add hu hy, by rw [lin, he, zero_add]⟩
    _ ≤ (Y+Y+Y).card := by
      rw [sum_card_fiberwise_eq_card_filter]
      exact card_filter_le _ _

/-- The image threshold is written without division, including for a
zero-bit output. For a read of length m = k - l we have k ≤ m + l. -/
theorem kernel_slice_bound {k m l Δ : ℕ} {Y : Finset G} {H : G → A}
    (lin : ∀ x y, H (x+y) = H x + H y)
    (triple : (Y+Y+Y).card ≤ 2^(k+Δ))
    (length : k ≤ m+l) (good : 2^m ≤ 2*(Y.image H).card) :
    ((Y+Y).filter fun x => H x = 0).card ≤ 2^(Δ+l+1) := by
  let D := (Y+Y).filter fun x => H x = 0
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℕ) < 2^m)
  calc
    2^m * D.card ≤ 2*(Y.image H).card * D.card := Nat.mul_le_mul_right _ good
    _ = 2*(D.card * (Y.image H).card) := by rw [Nat.mul_assoc, Nat.mul_comm _ D.card]
    _ ≤ 2 * 2^(k+Δ) := Nat.mul_le_mul_left 2 ((triple_image Y H lin).trans triple)
    _ ≤ 2^m * 2^(Δ+l+1) := by
      rw [← pow_succ', ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

end Counting

variable {n m d k l Δ h a : ℕ} {Y : Finset (Word n)}

variable {H : Word d → Word n → Word m}

/-- Testing image membership charges the mean fraction of missing
outputs directly to total variation. No linearity is needed here. -/
theorem image_deficit (H : Word d → Word n → Word m)
    (p : Word n → ℝ) (mass : ∑ y, p y = 1) (supp : ∀ y ∉ Y, p y = 0) :
    (avg fun s => 1 - ((Y.image (H s)).card : ℝ) / 2^m) ≤
      distance (fair d) p (fun _ _ => 1) (fun s _ => s) H := by
  let T := fun s z => if z ∈ Y.image (H s) then (1:ℝ) else 0
  have test : ∀ s z, 0 ≤ T s z ∧ T s z ≤ 1 := by
    intro s z
    unfold T
    split <;> norm_num
  have mean (s) : avg (T s) = ((Y.image (H s)).card : ℝ) / 2^m := by
    simp only [avg, T, sum_boole, filter_mem_eq_inter, univ_inter, TV.card_real]
  have col (s) : (∑ y, p y * (T s (H s y) - avg (T s))) =
      1 - ((Y.image (H s)).card : ℝ) / 2^m := by
    calc
      _ = ∑ y, p y * (1 - avg (T s)) := by
        refine sum_congr rfl fun y _ => ?_
        by_cases hy : y ∈ Y
        · have e : T s (H s y) = 1 := ite_eq_left (mem_image_of_mem (H s) hy)
          rw [e]
        · rw [supp y hy, zero_mul, zero_mul]
      _ = _ := by rw [← sum_mul, mass, one_mul, mean]
  have uniform (f : Word d → ℝ) : ∑ s, fair d s * f s = avg f := by
    simp only [fair, avg, TV.card_real, one_div, inv_mul_eq_div, ← sum_div]
  refine le_trans ?_ (TV.bounded (p := fair d) (q := p) (w := fun _ _ => 1)
    (keep := fun s _ => s) (out := H) test)
  simp only [TV.score, mul_one, mul_assoc, ← mul_sum, uniform, col, le_refl]

/-- A seed hitting fewer than half the outputs costs at least half a
unit of image deficit. This is the extra mass discarded in the proof of Theorem 15.2. -/
theorem discarded_names (read : uniformError H h a) (size : 2^h ≤ Y.card) :
    (avg fun s => if 2 * (Y.image (H s)).card < 2^m then (1:ℝ) else 0) ≤
      2 * (1 / (2:ℝ)^a) := by
  have p := from_flat size
  have loss := (image_deficit H (flat Y) p.2.1
    (Y := Y) (fun y hy => by simp [flat, hy])).trans (read _ p)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left loss (by norm_num : (0:ℝ) ≤ 2))
  rw [← Avg.cmul]
  apply Avg.mono
  intro s
  split
  · rename_i hs
    have small : ((Y.image (H s)).card : ℝ) / 2^m < 1/2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
      exact_mod_cast hs
    linarith only [small]
  · have cap : (Y.image (H s)).card ≤ 2^m :=
      (card_le_univ _).trans_eq (TV.card m)
    have small : ((Y.image (H s)).card : ℝ) / 2^m ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast cap)
    linarith only [small]

end PolylogExtractors.Shifts

end

/-! ## A reusable dense hash estimate from the triple sum bound -/

section

namespace PolylogExtractors.Dense.Hashing
open Finset Classical JointCells JointCells.Frame Ordered

variable {p : CellCase} {m : Mode} {q : Frame p m} {j : ℕ} {A : Obs p}
  {ok : q.Key → Prop} {w : q.Key → p.Row m → ℝ}

open scoped Pointwise
variable {r t k G R h l Δ d : ℕ} {e : ℝ}
  {a : Word p.k₂ → Word p.n} {b : Word p.k₁ → Word p.n}

/-- The triple sum of the image of `Y` contains at most 2^(m+Δ) elements. -/
@[expose] def Triple {m n : ℕ} (Y : Word m → Word n) (Δ : ℕ) :=
  let S := univ.image Y
  (S+S+S).card ≤ 2^(m+Δ)

theorem Window.distance (H : Window q a b R G k t (Δ+l+1))
    {H₂ : q.Key → Word p.n → Word d} (read : Strong H₂ h (20*p.precision))
    (color : ∀ s y y', y' ∈ q.fst s 0 y → H₂ s (b y') = H₂ s (b y))
    (hh : h ≤ p.k₁) (hl : p.k₁ ≤ d+l) (htr : Triple b Δ)
    {c : Word p.k₁ → Word t} (ho : OnParts c (fun x y => A y x) p.ρ)
    (he : 0 ≤ e) (hr : (2:ℝ)^(p.r+2)*e^2 = 1) :
    distance (fair p.k₁) (fair p.k₂) (fun _ _ => 1)
      (fun y x => (p.tag m x,A y x)) (fun y x => q.run (y,x)) ≤ e := by
  let Y := univ.image b
  let ok (s : q.Key) := 2^d ≤ 2 * (Y.image (H₂ s)).card
  have size : 2^h ≤ Y.card := by
    rw [show Y = univ.image b from rfl,card_image_of_injective _ H.hy,card_univ,TV.card]
    exact Nat.pow_le_pow_right (by decide) hh
  have hbad : (avg fun s => @ite ℝ (ok s) (Classical.propDecidable _) 0 1) ≤ 2*δ p := by
    refine le_trans (le_of_eq (Avg.cong ?_)) (Shifts.discarded_names read.2 size)
    intro s
    unfold ok
    split_ifs <;> first | rfl | omega
  have hshift (s : q.Key) (hs : ok s) :
      ∃ D : Finset (Word p.n), D.card ≤ 2^(Δ+l+1) ∧
        ∀ y y', y' ∈ q.fst s 0 y → b y' + b y ∈ D := by
    refine ⟨_,Shifts.kernel_slice_bound (read.1 s) htr hl hs,?_⟩
    intro y y' hy
    refine mem_filter.mpr ⟨Finset.add_mem_add (mem_image_of_mem b (mem_univ y'))
      (mem_image_of_mem b (mem_univ y)),?_⟩
    rw [read.1,color s _ _ hy]
    exact funext fun _ => CharTwo.add_self_eq_zero _
  rw [q.exact_distance A H.small]
  exact exact_half he hr (H.control hbad hshift ho).saving

end PolylogExtractors.Dense.Hashing

end

/-! ## Extraction on one short and one dense input -/

section

namespace PolylogExtractors.Dense
open Classical Finset JointCells

namespace HashJob

theorem lengths (p : HashJob) (m : Mode) : p.rev.length m p.r =
    (if m = .sum then p.k₂ else p.k₁+p.k₂) - (p.u+p.r) := by
  cases m <;> simp [rev,Context.length,Context.available,add_comm]

/-- Rate ≥3/4+γ or enough entropy above (1/2+γ)n to cover triple sum growth. -/
@[expose] def large (p : HashJob) (γ : ℝ) (Y : Word p.k₂ → Word p.n) :=
  (3/4+γ)*p.n ≤ p.k₂ ∨
    ∃ Δ : ℕ, (1/2+γ)*p.n + Δ ≤ p.k₂ ∧ Hashing.Triple Y Δ

end HashJob

/-- Hash parameters with n ≥ 1, C·charge ≤ k₁ ≤ n/2 and (1/2 + γ)n ≤ k₂ ≤ n. -/
abbrev hashDomain (γ : ℝ) (C : ℕ) :=
  {p : HashJob // 1 ≤ p.n ∧ 2*p.k₁ ≤ p.n ∧ p.k₂ ≤ p.n ∧ (1/2+γ)*p.n ≤ p.k₂ ∧
    C*p.charge ≤ p.k₁}

/-- In sum mode this retains the short support label together with the observation. -/
@[expose] def hashWorks (γ : ℝ) (p : HashJob) (m : Mode) (F : Output p.rev m) : Prop :=
  p.u+p.r ≤ p.small ∧
  ∀ (X : Word p.k₁ ↪ Word p.n) (Y : Word p.k₂ ↪ Word p.n)
    (A : Word p.k₁ → Word p.k₂ → Word p.u) (c : Word p.k₂ → Word (width γ p.n)),
    p.large γ Y → OnParts c A p.ρ →
    ∀ e : ℝ, 0 ≤ e → (2:ℝ)^(p.r+2)*e^2 = 1 →
      distance (fair p.k₁) (fair p.k₂) (fun _ _ => 1) (fun x y => (p.rev.tag m x,A x y))
        (fun x y => F (read m (X x) (Y y))) ≤ e

/-- Uniform pair and sum extractors on flat supports under density or triple sum bounds,
revealing the short index for sums. -/
@[expose] def hash (γ : ℝ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ m : Mode,
    Construct (fun i : hashDomain γ C => i.val.n)
      (fun i => i.val.rev.length m i.val.r)
      (fun i => i.val.args ++ [i.val.r])
      (fun i => hashWorks γ i.val m)

end PolylogExtractors.Dense

end

/-! ## The finite profile and its ordinary rounding threshold -/

section

namespace PolylogExtractors.Density
open Classical Finset PolylogExtractors.Dense JointCells Maximum

theorem compare {p : CellCase} {A : Obs p} {z : ℝ} (h : Represents p .sum A z)
    (h₁ : 4 ≤ p.H) (h₂ : 4 ∣ p.H) (b : Bool)
    (hb : b = true → min (2^(p.lack .sum+p.r)) (128*2^p.r) ≤ p.H)
    (hp : p.H < p.lack .sum) :
    z ≤ profile p + slack p b := h.curve h₁ h₂ b hb hp

/-- Cell parameters using 2^38 factorial moments for the rounding bound. -/
abbrev fixed (p : Goal) : CellCase := ⟨p.toContext,p.r,2^38⟩

theorem exact_bound {p : Goal} {ε : ℝ} (he : 0 ≤ ε) (hs : (2:ℝ)^(p.r+2)*ε^2 = 1) :
    profile (fixed p) + slack (fixed p) false ≤ ε :=
  Maximum.rounding (p:=p) (m:=.sum) (s:=p.r) (.inl rfl) he hs

end PolylogExtractors.Density

end

/-! ## Passing from flat cells to arbitrary independent laws -/

section

namespace PolylogExtractors.Density
open Classical Finset PolylogExtractors.Dense JointCells Maximum

variable {γ : ℝ} {p : CellCase}

theorem ordered (h : 0 < γ) {n k l : ℕ} (a : 2*k ≤ n) (b : (1/2+γ)*n ≤ l) : k ≤ l := by
  have d : (2:ℝ)*k ≤ n := by exact_mod_cast a
  have e : (k:ℝ) ≤ l := by linarith only [d,b,mul_nonneg h.le (Nat.cast_nonneg n)]
  exact_mod_cast e

theorem from_cells {F : Output p .sum} (w : cellWorks γ p F)
    (a : p.k₁ ≤ p.n) (d : p.k₂ ≤ p.n)
    (h₁ : 4 ≤ p.H) (h₂ : 4 ∣ p.H) (hp : p.H < p.lack .sum)
    (b : Bool) (hb : b = true → min (2^(p.lack .sum+p.r)) (128*2^p.r) ≤ p.H) :
    Strong γ p.toContext (profile p + slack p b) F := by
  intro μ ν hμ hν c A hA
  let out := fun x y => F (read .sum x y)
  obtain ⟨X,Y,e⟩ := Highest.support hμ hν a d (fun x y => (y,A x y)) out
  let B := fun x y => A (X x) (Y y)
  have o : OnParts (c ∘ Y) B p.ρ :=
    fun i j => (hA i j).pull X Y (fun _ a => a)
  have u := w.2 X Y B (c ∘ Y) o
  refine e.trans (le_trans ?_ (compare u h₁ h₂ b hb hp))
  exact Highest.coarsen _ _ (fun x y => (p.tag .sum y,B x y)) _ (fun z => (Y z.1,z.2))

end PolylogExtractors.Density

end

/-! ## A common retained entropy for sum and pair comparisons -/

section

namespace PolylogExtractors.Dense
open Classical Finset Binary

/-- A lower bound on the conditional entropy required from the second input. -/
abbrev target (n G : ℕ) := n/2 + 4*(n/G)

/-- Positive density gap with G ≥ 8 chosen so that γG ≥ 32. -/
structure Margins (γ : ℝ) (G : ℕ) : Prop where
  positive : 0 < γ
  big : 8 ≤ G
  gap : 32 ≤ γ*G

theorem margins {γ : ℝ} (h : 0 < γ) : ∃ G, Margins γ G := by
  obtain ⟨n,hn⟩ := exists_nat_gt (32/γ)
  refine ⟨n+8,h,by omega,?_⟩
  rw [mul_comm,← div_le_iff₀ h]
  exact hn.le.trans (Nat.cast_le.mpr (by omega))

namespace Margins
variable {γ : ℝ} {G n R n₀ Δ k : ℕ} (h : Margins γ G)
include h

theorem retained (hn : 4*G ≤ n)
    (hk : ((1:ℝ)/2+γ)*n + Δ ≤ k) :
    Δ + 2*width γ n + n/G + target n G ≤ k := by
  have hg : 0 < G := lt_of_lt_of_le (by decide) h.big
  have hl : (4:ℝ) ≤ (↑(n/G) : ℝ) := by exact_mod_cast (Nat.le_div_iff_mul_le hg).mpr hn
  have u : (32:ℝ)*↑(n/G) ≤ γ*n := by
    refine le_trans (mul_le_mul_of_nonneg_right h.gap (Nat.cast_nonneg _)) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.mul_div_le n G) h.positive.le
  have v : (width γ n : ℝ) < γ*n/4+1 :=
    Nat.ceil_lt_add_one (div_nonneg (mul_nonneg h.positive.le (by positivity)) (by norm_num))
  have e : (2:ℝ)*↑(n/2) ≤ n := by exact_mod_cast Nat.mul_div_le n 2
  unfold target
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  linarith only [u,v,e,hk,hl]

theorem field_space (hs : Size R G n₀) (hn : 4*G ≤ n) (hb : n₀ ≤ n)
    {w : ℕ} (hw : n ≤ w) (hw' : w ≤ n+1) :
    (menu w R).len ≤ 2*n ∧ G*(menu w R).len + n ≤ 2*G*target n G := by
  have hG := h.big
  have g : 0 < G := by omega
  have ht : G*(menu w R).len ≤ (G+1)*(n+1) :=
    (hs.close _ (hb.trans hw)).trans (Nat.mul_le_mul_left _ hw')
  have h₁ : n ≤ G*(n/G)+G := by
    have := Nat.mod_add_div n G
    have := Nat.mod_lt n g
    omega
  have h₂ := Nat.mul_le_mul_left G (show n ≤ 2*(n/2)+1 by omega)
  have h₃ := Nat.mul_le_mul_right n hG
  constructor
  · apply Nat.le_of_mul_le_mul_left _ g
    nlinarith only [hG,hn,h₃,ht]
  unfold target
  nlinarith only [h₁,h₂,hn,ht]

end Margins

end PolylogExtractors.Dense

end

/-! ## Signed replacement in a factorial moment -/

section

namespace PolylogExtractors.Dense.Cells
open Finset Classical Spectrum Ordered Compression

variable {X Y : Type} [Fintype X] [Fintype Y] {j d : ℕ}
  {u : X → Y → Word d} {v : X → Y → Fin j → Word d} {W : X → Y → ℝ} {ε : ℝ}

theorem compare_diff (h : Bias W (fun x y => Seed.pack (u x y) (v x y)) none ε)
    (he : 0 ≤ ε) (s : Word d) (k : Fin (j+1)) :
    Tables.Rect (fun x y => W x y * diff s k (v x y) (u x y)) (2^((j+1)*d)*ε) := by
  let T (_ : Y) (z : Fin j → Word d) (t : Word d) := rest s k z * ind (t = s)
  have ht (y z) : Weight (T y z) := by
    intro b
    obtain ⟨a,c⟩ := rest_bdd s k z
    obtain ⟨e,f⟩ := Compression.unit (b = s)
    unfold T
    rw [abs_of_nonneg (mul_nonneg a e)]
    exact (mul_le_of_le_one_left e c).trans f
  have H := Seed.compare h he ht
  have e (y z b) : T y z b - avg (T y z) = diff s k z b := by
    simpa only [one_mul] using center s k z b 1
  simp only [e,Fintype.card_fin] at H
  exact H

end PolylogExtractors.Dense.Cells

end

/-! ## One address list on a fixed disclosed part -/

section

namespace PolylogExtractors.Dense.Cells
open Finset Classical Binary RatTest Spectrum Ordered Compression JointCells

variable {n m j u h k R G : ℕ} {p : PolylogExtractors.Seed}
    {X : Word n → Word p.n} {Y : Word m → Word p.n}
    {μ : Word n → ℝ} {η : Word m → ℝ} {L : Word n → ℝ} {B : Word m → ℝ}
    {A : Word n → Word m → Word u} {S : Set (Word m)}

/-- Bias exponent covering all output bits, observation tests and the desired final accuracy. -/
abbrev fee (p : PolylogExtractors.Seed) := (p.R+1)*p.d + (p.R+1)*p.ρ + p.a

/-- Field and entropy budgets, seed width and list size required for reciprocal tests. -/
structure Cost (p : PolylogExtractors.Seed) (R G h k : ℕ) : Prop where
  pay : Budget p.n (menu p.n R).len h k (fee p) G
  width : p.d ≤ p.n
  lists : p.R + 1 ≤ p.n^8

theorem probe_bound (hc : Cost p R G h k) (hj : j ≤ p.R)
    (hx : Function.Injective X) (hy : Function.Injective Y)
    (s : Word p.d) (l : Fin (j+1)) (f : Changes n j) (o : Word u)
    (hμ : Source μ h) (hη : Source η k) (hL : Weight L) (hB : Weight B)
    (hA : Level (fun x y => A x y = o) S p.ρ) (hs : ∀ y, η y ≠ 0 → y ∈ S) :
    |∑ x, ∑ y, μ x * η y * probe (p:=p) (Seed.one R p.d)
      X Y s l f (fun _ => id) A o L B x y| ≤ 1/(2:ℝ)^p.a := by
  let F (i : Fin j) (x) := X (f i x)
  let ok (x : Word n) := ∀ i, X x ≠ F i x
  let J : Fin (j+1) → Word n → Word n := Fin.cons id f
  let P (i) (x) (y) := A (J i x) y = o
  have hp (i) : Level (P i) S p.ρ := hA.pull (J i) id (fun _ hy => hy)
  have q := Seed.sum_bias (F:=F) (ok:=ok) hx hy (fun _ h => h) hμ hη hc.pay hc.width
    (by rw [Fintype.card_fin];exact (Nat.succ_le_succ hj).trans hc.lists)
  have H := q.factors (by positivity) hp (fun _ y hy => by
    have e : η y = 0 := by_contra fun h => hy (hs _ h)
    simp [e])
  have cost : (j+1)*p.d + (j+1)*p.ρ + p.a ≤ fee p :=
    Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.succ_le_succ hj))
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ hj))) _
  have Z := compare_diff H (by positivity) s l L B hL hB
  rw [Fintype.card_fin] at Z
  refine le_trans (le_of_eq ?_) (Z.trans (Seed.loss cost))
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [probe,P,J,ok,F,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,id_eq,
    ne_eq,add_left_inj,eq_comm]
  split_ifs <;> first | ring1 | tauto

end PolylogExtractors.Dense.Cells

end

/-! # The cost of the factorial-moment comparisons -/

section

namespace PolylogExtractors.Dense.Cells
open JointCells JointCells.Layout

variable {p : CellCase} (h : 4 ≤ p.H)
include h

theorem basic : scale p.n ≤ cellCharge p ∧ V p ≤ 4096*cellCharge p ∧
    p.H*d p ≤ 2^168*cellCharge p := by
  have hv := scale_le p h
  have hl := lower p h
  have hd : p.H*d p ≤ p.H*(2^161*L p) := Nat.mul_le_mul_left _ (d_upper p h)
  have hL : p.H*L p = 128*(p.H^2*(scale p.n+p.u+p.r)) := by
    unfold L CellCase.precision
    ring
  have h₁ : L p ≤ p.H*L p := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.mul_left_comm] at hd
  have hs : scale p.n+p.u+p.r ≤ p.H^2*(scale p.n+p.u+p.r) :=
    Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  unfold cellCharge V
  omega

theorem price : scale p.n + fee (request p p.n (d p)) ≤ 2^174 * cellCharge p := by
  have hb := basic h
  have h₁ : d p ≤ p.H*d p := Nat.le_mul_of_pos_left _ (by omega)
  have h₂ : p.ρ ≤ p.H*p.ρ := Nat.le_mul_of_pos_left _ (by omega)
  have h₃ : p.H*p.ρ ≤ cellCharge p := Nat.le_add_left _ _
  change scale p.n + ((p.H+1)*d p+(p.H+1)*p.ρ+10*p.H*d p) ≤ _
  rw [Nat.add_mul,Nat.add_mul, Nat.mul_assoc 10]
  omega

theorem bounds : p.u ≤ cellCharge p ∧ p.ρ ≤ cellCharge p ∧ p.r ≤ cellCharge p ∧
    p.H+1 ≤ cellCharge p := by
  have hb := basic h
  have hv := scale_le p h
  have h₁ : p.ρ ≤ p.H*p.ρ := Nat.le_mul_of_pos_left _ (by omega)
  have h₂ : p.H ≤ p.H^2 := Nat.le_self_pow (by decide) _
  have h₃ := Nat.mul_le_mul h₂ (show 2 ≤ scale p.n+p.u+p.r by unfold scale; omega)
  have h₄ : scale p.n+p.u+p.r ≤ p.H^2*(scale p.n+p.u+p.r) :=
    Nat.le_mul_of_pos_left _ (by omega)
  unfold cellCharge
  omega

end PolylogExtractors.Dense.Cells

end

/-! ## The long seed depends on the hidden entropy -/

section

namespace PolylogExtractors.Dense.Cells
open JointCells JointCells.Layout

/-- Short and long strong linear extractors used to construct dense sum cells. -/
structure Supply where
  /-- Positive multiplier in the long extractor seed bound. -/
  C : ℕ
  hc : 1 ≤ C
  /-- Short output family producing the label for the long read. -/
  left : Comparison.Supply
  /-- Long output family seeded by that label. -/
  right : LongRead C

theorem supplied (h : StaggeredReads) : Nonempty Supply := by
  obtain ⟨left⟩ := Comparison.supply h
  obtain ⟨C,hc,_,b,e,r,Q,u,v⟩ := h
  exact ⟨⟨C,hc,left,⟨b,e,r,Q,u,v⟩⟩⟩

variable (p : CellCase) (C : ℕ)

/-- Label length based on the first source entropy and read precision. -/
abbrev span := C * V p * readRatio (V p) p.k₁
/-- Entropy left for the long read after reserving the label and 40L bits. -/
abbrev credit := p.k₁ - span p C - 40*L p
/-- Bits passed to the shear after the long read's 8V loss. -/
abbrev mid := credit p C - 8*V p
/-- Tail length after deducting the label and total layout loss from k₁. -/
abbrev tailBits := p.k₁ - Layout.loss p - span p C

/-- Ordered source entropies with at least four moments and space for seed and label. -/
structure Sized (p : CellCase) (C : ℕ) : Prop where
  hn : 1 ≤ p.n
  x : p.k₁ ≤ p.n
  y : p.k₂ ≤ p.n
  le : p.k₁ ≤ p.k₂
  four : 4 ≤ p.H
  room : 100*span p C + 100*d p ≤ p.k₁

namespace Sized
variable {p C} (h : Sized p C)
include h

theorem base : p.u + p.r + 4 ≤ L p := by
  have := scale_le p h.four
  unfold scale at this
  omega

theorem available : p.u+p.r ≤ p.small := by
  have := h.room
  have := h.base
  have := big p
  unfold Context.small
  have := h.le
  omega

theorem early_key : max (10*span p C) (span p C+4*V p) ≤ p.small/4 := by
  have := h.room
  have := big p
  have := h.le
  unfold Context.small V
  omega

theorem read_room : p.small/4 ≤ p.k₁-p.u-V p ∧ 8*V p ≤ credit p C ∧
    credit p C ≤ p.k₁-span p C-V p ∧ Layout.loss p+span p C ≤ p.k₁ := by
  have := h.room
  have := h.base
  have := big p
  unfold Context.small V credit Layout.loss
  omega

theorem len : d p + (span p C + tailBits p C) = p.length .sum p.r := by
  have u := h.read_room.2.2.2
  unfold Layout.loss at u
  simp only [Context.length,Context.available,cond,tailBits,Layout.loss]
  omega

theorem shear_room : tailBits p C + last p ≤ mid p C := by
  have u : last p ≤ 4096 * L p := Shear.width_le (lower p h.four)
  have := h.read_room.2.2.2
  have := big p
  unfold tailBits mid credit V Layout.loss
  unfold Layout.loss at *
  omega

end Sized

end PolylogExtractors.Dense.Cells

end

/-! ## Reserving the labels and all the comparison bits -/

section

namespace PolylogExtractors.Dense.Cells
open JointCells JointCells.Layout

/-- Factor translating the read constant C into the 1000G reserve for labels. -/
abbrev factor (C G : ℕ) := 1000*G*C
/-- Cell charge multiplier covering comparison, label and minimum field size requirements. -/
abbrev const (C G n₀ : ℕ) :=
  G*2^190 + ((factor C G)^2 + 10*factor C G)*4096 + n₀

variable {G C n₀ : ℕ} {p : CellCase}

/-- Separate first source entropy reserves for comparisons, labels and the field size threshold. -/
structure Reserve (C G n₀ : ℕ) (p : CellCase) : Prop where
  comp : G*(2^190*cellCharge p) ≤ p.k₁
  label : 1000*G*span p C ≤ p.k₁
  high : n₀ ≤ p.k₁

theorem reserve (hc : 1 ≤ C) (hg : 8 ≤ G) (h : 4 ≤ p.H)
    (hk : const C G n₀ * cellCharge p ≤ p.k₁) : Reserve C G n₀ p := by
  have hl := basic h
  let T := factor C G
  have hv : 1 ≤ V p := Nat.mul_pos (by decide) (lower p h)
  have ht : 1 ≤ T := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hc
  have h₀ : 1 ≤ cellCharge p := by have := bounds h;omega
  rw [const,add_mul,add_mul,mul_assoc,mul_assoc _ 4096] at hk
  refine ⟨by omega,?_,(Nat.le_mul_of_pos_right _ h₀).trans (by omega)⟩
  have hi : (T^2 + 10*T)*V p ≤ p.k₁ :=
    (Nat.mul_le_mul_left _ hl.2.1).trans (show
       ((factor C G)^2+10*factor C G)*(4096*cellCharge p) ≤ p.k₁ by omega)
  rw [add_mul,mul_assoc 10] at hi
  have h₁ := Bill.rate hv ht (show 10*(T*V p) ≤ p.k₁ by omega)
    (Nat.mul_le_mul_right p.k₁ (show T^2*V p ≤ p.k₁ by omega))
  unfold span
  rwa [← mul_assoc,← mul_assoc]

end PolylogExtractors.Dense.Cells

end

/-! ## Consequences of the common threshold -/

section

namespace PolylogExtractors.Dense.Cells
open JointCells JointCells.Layout

namespace Reserve

variable {G C n₀ : ℕ} {p : CellCase} (r : Reserve C G n₀ p) (g : 8 ≤ G) (h : 4 ≤ p.H)
include r h

theorem head : 4*G ≤ p.k₁ := by
  have hl := (bounds h).2.2.2
  have hc : 4 ≤ 2^190 * cellCharge p := by omega
  rw [mul_comm]
  exact (Nat.mul_le_mul_left G hc).trans r.comp

theorem tests : 256*G*(scale p.n + fee (request p p.n (d p))) ≤ p.k₁ := by
  rw [mul_comm 256, mul_assoc]
  exact (Nat.mul_le_mul_left G (show
    256*(scale p.n + fee (request p p.n (d p))) ≤ 2^190*cellCharge p by
      have := price h
      omega)).trans r.comp

theorem times : 1000*(G*(p.H*d p)) ≤ p.k₁ := by
  rw [Nat.mul_left_comm]
  exact (Nat.mul_le_mul_left G (show
    1000*(p.H*d p) ≤ 2^190*cellCharge p by have := basic h; omega)).trans r.comp

include g

theorem basic_space : 100*span p C + 100*d p ≤ p.k₁ := by
  have hh := r.times h
  have hg := r.label
  rw [mul_assoc] at hg
  have ha : d p ≤ G*(p.H*d p) := (Nat.le_mul_of_pos_left _ (by omega : 0 < p.H)).trans
    (Nat.le_mul_of_pos_left _ (by omega))
  have hb : span p C ≤ G*span p C := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem lose : span p C + 10*p.H*d p ≤ p.k₁/G := by
  have hh := r.times h
  have hg := r.label
  rw [mul_assoc] at hg
  apply (Nat.le_div_iff_mul_le (by omega : 0 < G)).mpr
  rw [mul_comm,mul_add,mul_assoc 10,Nat.mul_left_comm G 10]
  omega

omit h in
theorem small : cellCharge p ≤ p.k₁ :=
  (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^190)).trans
    ((Nat.le_mul_of_pos_left _ (by omega : 0 < G)).trans r.comp)

end Reserve

end PolylogExtractors.Dense.Cells

end

/-! ## Sizing the field once for all dense inputs -/

section

namespace PolylogExtractors.Dense.Cells
open JointCells JointCells.Layout

/-- Read lengths, reciprocal tests and disclosure costs fit the two source entropies. -/
structure Fits (γ : ℝ) (C G R : ℕ) (p : CellCase) : Prop where
  shape : Sized p C
  cost : Cost (request p p.n (d p)) R G p.k₁ (target p.n G)
  width : span p C + Dense.width γ p.n + (target p.n G + 10*p.H*d p) ≤ p.k₂
  bounds : cellCharge p ≤ p.n

variable {γ : ℝ} {G C R n₀ : ℕ}

theorem make_fits (hC : 1 ≤ C) (m : Margins γ G) (hs : Binary.Size R G n₀)
    (i : cellDomain γ (const C G n₀)) : Fits γ C G R i.val := by
  rcases i with ⟨p,hn,hx,hy,hd,h,hk⟩
  have hx' : p.k₁ ≤ p.n := by omega
  have e := reserve hC m.big h hk
  have h₀ := (e.head h).trans hx'
  have h₁ := m.retained (Δ:=0) h₀ (by simpa using hd)
  have h₂ := (e.lose m.big h).trans (Nat.div_le_div_right hx')
  obtain ⟨h₃,h₄⟩ := m.field_space hs h₀ (e.high.trans hx') le_rfl (Nat.le_succ _)
  have h₅ := e.basic_space m.big h
  have h₆ := (e.small m.big).trans hx'
  have h₇ : p.k₁ ≤ p.k₂ := by unfold target at h₁;omega
  change Fits _ _ _ _ p
  refine ⟨⟨hn,hx',hy,h₇,h,h₅⟩,
    ⟨⟨le_trans (by decide) m.big,h₃,h₄,hx',e.tests h⟩,?_,?_⟩,by omega,h₆⟩
  · change d p ≤ p.n
    omega
  exact (bounds h).2.2.2.trans (h₆.trans (Nat.le_self_pow (by decide) _))

end PolylogExtractors.Dense.Cells

end

/-! ## Two staggered reads padded at the entropy-dependent width -/

section

namespace PolylogExtractors.Dense.Cells
open JointCells JointCells.Layout

variable {p : CellCase} {C : ℕ} (h : Sized p C)

include h in
theorem Sized.vrange : 1 ≤ V p ∧ scale p.n ≤ V p := by
  have := lower p h.four
  have := scale_le p h.four
  unfold V
  omega

/-- Request the label at entropy one quarter of the smaller source entropy. -/
@[expose] def Sized.short : Comparison.Request :=
  ⟨(⟨p.n,p.small/4,V p,h.hn,(Nat.div_le_self _ _).trans ((min_le_left _ _).trans h.x),
    h.vrange.1⟩,span p C),h.vrange.2,h.early_key⟩

/-- Request the long read at the remaining first source entropy. -/
@[expose] def Sized.long : LongRequest :=
  ⟨⟨p.n,credit p C,V p,h.hn,(Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans h.x),
    h.vrange.1⟩,h.vrange.2,h.read_room.2.1⟩

namespace Supply
variable (a : Supply) (b : Sized p a.C)

/-- Use the early seed to extract the label for the long read. -/
@[expose] def label (σ : Word (early p)) (x : Word p.n) : Word (span p a.C) :=
  a.left.padded b.short (early p) σ x

/-- Apply the padded long extractor with the label as seed. -/
@[expose] def middle : Word (span p a.C) → Word p.n → Word (mid p a.C) :=
  a.right.padded b.long (span p a.C)

theorem short_ok : Strong (a.label b) (p.small/4) (V p) := by
  apply a.left.padded_law (i := b.short)
  change 2^150*(20*L p) ≤ 2^160*L p
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by decide)

theorem long_ok : Strong (a.middle b) (credit p a.C) (V p) := by
  apply a.right.padded_law (i := b.long)
  exact Nat.mul_le_mul_left _ (Admit.mono_ratio (show credit p a.C ≤ p.k₁ by
    unfold credit;omega))

end Supply

end PolylogExtractors.Dense.Cells

end

/-! # Instantiating the linear reads and the sum seed -/

section

namespace PolylogExtractors.Dense.Cells
open JointCells JointCells.Layout

namespace Supply
variable {p : CellCase} (a : Supply) (b : Sized p a.C)

/-- Shear the intermediate answer with `τ` and keep the required output prefix. -/
@[expose] def tail (τ : Word (last p)) (c : Word (span p a.C)) (x : Word p.n) :
    Word (tailBits p a.C) :=
  Shear.R (L p) (mid p a.C) (tailBits p a.C) τ (a.middle b c x)

theorem tail_add (τ : Word (last p)) (c : Word (span p a.C)) (x y : Word p.n) :
    a.tail b τ c (x+y) = a.tail b τ c x + a.tail b τ c y := by
  simp only [tail,(a.long_ok b).1,Shear.R_add]

theorem short_on {k : ℕ} (X : Word k ↪ Word p.n) :
    uniformError (fun σ x => a.label b σ (X x)) (p.small/4) (20*L p) :=
  Lengths.restrict X X.injective (E:=a.label b) (a.short_ok b).2

theorem side (X : Word p.k₁ ↪ Word p.n) :
    (restrict (a.label b) (a.tail b) X).Good p.u (20*L p) := by
  have ht := b.base
  have hs : scale (mid p a.C) ≤ L p := by
    have e : mid p a.C ≤ p.n := by
      have := b.x
      unfold mid credit
      omega
    apply le_trans _ (scale_le p b.four)
    unfold scale
    have := Nat.clog_mono_right 2 (Nat.mul_le_mul_left 2 e)
    omega
  have u := Shear.strong (u:=p.u) (p:=tailBits p a.C) hs (by omega) b.shear_room
  have v := Lengths.restrict X X.injective (E:=a.middle b) (a.long_ok b).2
  exact Side.ready (a.short_on b X) b.read_room.1 v b.read_room.2.2.1 u.2 le_rfl

/-- Assemble the reciprocal seed, linear label and sheared tail into a sum read. -/
@[expose] def box (R : ℕ) : SumRead p where
  s := early p
  e := last p
  g := span p a.C
  a := tailBits p a.C
  G := Seed.one R (d p)
  L := a.label b
  R := a.tail b
  len := b.len
  first := a.side b
  second := fun Y => a.short_on b Y
  addL := (a.short_ok b).1
  addR := a.tail_add b

end Supply

end PolylogExtractors.Dense.Cells

end

/-! ## Evaluation from the seven supplied parameters -/

section

namespace PolylogExtractors.Dense.Cells
open JointCells JointCells.Layout

namespace Supply
variable (a : Supply) {X : Type} {N₀ : X → ℕ} {v : X → ℕ → ℕ}
  {p : X → CellCase} (h : File N₀ v p) (b : ∀ x, Sized (p x) a.C)
  {u : (x : X) → Word (p x).n}

include h in
theorem eval (R : ℕ) (hu : Program N₀ v (fun x => number (u x))) (w : (x : X) → Word (p x).n) :
    Program N₀ v (fun x => number ((a.box (b x) R).run (u x,w x))) := by
  have hz := Seed.one_program R h.n h.seedBits (w:=u) hu
  have hs := hz.extract h.shortBits (.const 0)
  have ht := hz.extract h.extra h.shortBits
  have hg : Small N₀ v (fun x => span (p x) a.C) :=
    ((Small.const a.C).mul h.prob).mul (ratio_program h.prob h.x)
  let s (x) := Stagger.pieces (early (p x)) (last (p x)) (Seed.one R (d (p x)) (u x))
  let z (x) := a.label (b x) (s x).1 (u x)
  have hc : Program N₀ v (fun x => number (z x)) :=
    a.left.call (i:=fun x => (b x).short) h.n h.quarter h.prob hg
      (z:=fun x => (s x).1) (u:=u) hs hu
  have hm : Small N₀ v (fun x => credit (p x) a.C) :=
    (h.x.sub hg).sub ((Small.const 40).mul h.prec)
  have hm' : Small N₀ v (fun x => mid (p x) a.C) := hm.sub ((Small.const 8).mul h.prob)
  have hl : Small N₀ v (fun x => tailBits (p x) a.C) := (h.x.sub h.total).sub hg
  have h₀ := a.right.call (i:=fun x => (b x).long) h.n hm h.prob (z:=z) (u:=u) hc hu
  have h₁ := Shear.program h.prec hm' hl (τ:=fun x => (s x).2)
    (w:=fun x => a.middle (b x) (z x) (u x)) ht h₀
  exact (hz.concat (hc.concat h₁ hg) h.seedBits).relabel
    (m:=fun x => (p x).length .sum (p x).r) (fun x => (b x).len)

end Supply

end PolylogExtractors.Dense.Cells

end

/-! ## Uniformity on the original register list -/

section

namespace PolylogExtractors.Dense.Cells
open JointCells JointCells.Layout

theorem run {γ : ℝ} {G R : ℕ} (a : Supply) {X : Type} (p : X → CellCase)
    (h : ∀ x, Fits γ a.C G R (p x)) (u w : (x : X) → Word (p x).n) :
    Program (fun x => (p x).n)
      (fun x => registers (((p x).args ++ [(p x).r,(p x).H]) ++ [number (u x), number (w x)]))
      (fun x => number ((a.box (h x).shape R).run (u x,w x))) := by
  let N := fun x => (p x).n
  let v := fun x => registers (((p x).args ++ [(p x).r,(p x).H]) ++ [number (u x), number (w x)])
  have b := Bounded.self N
  have hl i := bounds (h i).shape.four
  have f : File N v p := by
    refine ⟨Small.reg 0 (fun _ => rfl) b, Small.reg 1 (fun _ => rfl) ?_,
      Small.reg 2 (fun _ => rfl) ?_, Small.reg 3 (fun _ => rfl) ?_,
      Small.reg 4 (fun _ => rfl) ?_, Small.reg 5 (fun _ => rfl) ?_,
      Small.reg 6 (fun _ => rfl) ?_⟩
    · exact b.of_le fun i => (h i).shape.x
    · exact b.of_le fun i => (h i).shape.y
    · exact b.of_le fun i => (hl i).1.trans (h i).bounds
    · exact b.of_le fun i => (hl i).2.1.trans (h i).bounds
    · exact b.of_le fun i => (hl i).2.2.1.trans (h i).bounds
    exact b.of_le fun i => (Nat.le_succ _).trans ((hl i).2.2.2.trans (h i).bounds)
  have l : Program N v (fun x => number (u x)) := .reg 7 (fun _ => rfl) (b.word u)
  exact a.eval f (fun x => (h x).shape) R (u:=u) l w

end PolylogExtractors.Dense.Cells

end

/-! ## The disclosed fiber has one member, including at addresses with a rejection flag -/

section

namespace PolylogExtractors.Dense.Cells
open Finset Classical JointCells Ordered

variable {p : CellCase} {q : Frame p .sum} {t R G k j : ℕ}

/-- Reciprocal seed and entropy conditions for moment tests with singleton disclosed fibers. -/
structure Room (q : Frame p .sum) (t R G k : ℕ) : Prop where
  good : Cost q.key R G p.k₁ k
  seed : q.G = Seed.one R q.key.d
  width : q.g+t+(k+q.key.a) ≤ p.k₂
  alone : ∀ s b y, q.snd s b y = {y}
  rank : p.ρ = q.key.ρ
  order : p.H ≤ q.key.R
  small : p.u + p.r ≤ p.small
  kH : 4 ≤ p.H
  big : p.precision ≤ q.key.d
  strength : 10*p.H*q.key.d ≤ q.key.a

theorem Room.address (h : Room q t R G k) (A : Obs p) (w : p.Row .sum → ℝ)
    (s : q.Key) (o : Word p.u) (l : Fin (j+1)) (a : q.ListAt j) (v : Fin q.U)
    (x : Word p.k₁) (y : Word p.k₂) :
    q.ticket A w s o l a v (x,y) =
      probe (p:=q.key) (Seed.one R q.key.d) q.X q.Y s l (q.getX s a (q.right s y))
        (fun _ => id) A o (q.loadX s a v (q.right s y)) (q.loadY s a v w o 0) x y := by
  have live : q.loadY s a v w o (q.left s x) y = q.loadY s a v w o 0 y := by
    let B (S : Finset (Word p.k₂)) := if (v.val+1)*S.card ≤ q.U ∧
        ∀ i, (slots q.U S).live (a i).2 then w (p.tag .sum y,o) else 0
    exact congrArg B ((h.alone s (q.left s x) y).trans (h.alone s 0 y).symm)
  simp only [Frame.ticket,probe,live,h.seed]
  by_cases e : q.loadY s a v w o 0 y = 0
  · simp [e]
  have he (i : Fin j) : q.getY s a (q.left s x) i y = y := by
    have hh : ∀ i, (slots q.U (q.snd s (q.left s x) y)).live (a i).2 := by
      by_contra h'
      exact e (by rw [←live,Frame.loadY,ite_eq_right (fun h => h' h.2)])
    have hy : q.getY s a (q.left s x) i y ∈ q.snd s (q.left s x) y := live_member _ _ (hh i)
    rwa [h.alone,mem_singleton] at hy
  simp only [he,id_eq]

end PolylogExtractors.Dense.Cells

end

/-! ## The labels on the dense side pay for all conditioning -/

section

namespace PolylogExtractors.Dense.Cells
open Finset Classical JointCells Ordered

variable {p : CellCase} {q : Frame p .sum} {t R G k j : ℕ}
  {A : Obs p} {w : p.Row .sum → ℝ} {c : Word p.k₂ → Word t}

theorem Room.ticket (h : Room q t R G k) (hj : j ≤ p.H) (hw : Weight w)
    (s : q.Key) (o : Word p.u) (l : Fin (j+1)) (z : q.ListAt j) (v : Fin q.U)
    (ho : OnParts c A p.ρ) :
    |avg (q.ticket A w s o l z v)| ≤ 3*(1/(2:ℝ)^q.key.a) := by
  let cl (y) := (q.right s y,c y)
  have hc : Fintype.card (Word q.g × Word t)*2^(k+q.key.a) ≤ 2^p.k₂ := by
    simpa [Word,ZMod.card,pow_add,mul_assoc] using
      Nat.pow_le_pow_right (by decide : 0 < 2) h.width
  have he : (0:ℝ) ≤ 1/2^q.key.a := by positivity
  rw [Avg.product]
  refine le_trans (disclose cl (fun x y => q.ticket A w s o l z v (x,y)) hc ?_ he ?_)
    (by linarith)
  · intro x y
    dsimp only
    rw [h.address,probe]
    split
    · rw [abs_mul,abs_mul]
      have hh := (mul_le_of_le_one_left (abs_nonneg _)
        (q.loadX_ok s z v (q.right s y) x)).trans (q.loadY_ok s z v hw o 0 y)
      exact (mul_le_of_le_one_left (abs_nonneg _) hh).trans (diff_le ..)
    simp
  rintro ⟨b,i⟩ η hη e
  have hA : Level (fun x y => A x y = o) {y | c y = i} q.key.ρ := h.rank ▸ ho i o
  have H := probe_bound h.good (hj.trans h.order) q.X.injective q.Y.injective s l
    (q.getX s z b) o (full le_rfl) hη (q.loadX_ok s z v b) (q.loadY_ok s z v hw o 0)
    hA (fun y hy => congrArg Prod.snd (e y hy))
  refine le_trans (le_of_eq ?_) H
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hy : η y = 0
  · simp [hy]
  have eb : q.right s y = b := congrArg Prod.fst (e y hy)
  rw [h.address,eb]

end PolylogExtractors.Dense.Cells

end
