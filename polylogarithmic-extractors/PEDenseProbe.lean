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
unit of image deficit. This is the extra discarded mass in Section 15.2. -/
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

@[expose] def large (p : HashJob) (γ : ℝ) (Y : Word p.k₂ → Word p.n) :=
  (3/4+γ)*p.n ≤ p.k₂ ∨
    ∃ Δ : ℕ, (1/2+γ)*p.n + Δ ≤ p.k₂ ∧ Hashing.Triple Y Δ

end HashJob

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

abbrev fee (p : PolylogExtractors.Seed) := (p.R+1)*p.d + (p.R+1)*p.ρ + p.a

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
