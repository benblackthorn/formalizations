module

public import PEThinCoverEnd

public section
noncomputable section

/-! # Pulling a row gap back through the selected pair of prefixes -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick
local notation "𝔽" => ZMod 2
variable {n m d h r l w v p J q H : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

/-- C only depends on the fixed dimension ratio used for the two
prefixes. The direction of the projection may depend on the row. -/
theorem isolate_pair : ∃ C : ℕ, 1 ≤ C ∧
    ∀ {n m v K R J : ℕ}, 1 ≤ K → 32 * scale K ≤ R → m ≤ K*R →
    C * scale K ^ 2 * K ≤ J →
    ∀ (P : Word n →ₗ[𝔽] Word m) (Q : Word m →ₗ[𝔽] Word v)
      (s : Finset (Word n)),
    (∀ z, cost J s (Flat.transpose P (Flat.transpose Q z)) ≤ J → z = 0) →
    ∃ (e : ℕ) (D : Word m →ₗ[𝔽] Word e) (A : Finset (Word e)),
      A.card ≤ 2^R ∧ Function.Surjective (Q.comp (Flat.transpose D)) ∧
      ∀ a, Flat.transpose P a ∈ s → D a ∈ A := by
  obtain ⟨C,hC,hs⟩ := Thin.isolate
  refine ⟨C,hC,?_⟩
  intro n m v K R J hK hR hm hj P Q s hgap
  let g (a : Word m) := cost J s (Flat.transpose P a)
  have ht := triangle J s
  have hg : Triangle g := by
    refine ⟨by unfold g; rw [map_zero]; exact ht.1,?_⟩
    intro x y
    unfold g
    rw [map_add]
    exact ht.2 _ _
  have hb (a) (ha : a ∈ rows Q) (hne : a ≠ 0) : C * scale K ^ 2 * K * 1 < g a := by
    obtain ⟨z,rfl⟩ := ha
    rw [mul_one]
    apply lt_of_not_ge
    intro hz
    exact hne (by rw [hgap z (hz.trans hj),map_zero])
  obtain ⟨e,D,A,_,hA,hd,hb'⟩ := hs hK hR hm _ hg _ hb
  refine ⟨e,D,A,hA,comp_transpose_surjective D Q ?_, fun a ha => hd a (unit ha)⟩
  intro z he
  have hz := hb' _ (show Flat.transpose Q z ∈ rows Q from ⟨z,rfl⟩) he
  apply hgap
  rw [hz,map_zero,ht.1]
  exact Nat.zero_le _

end PolylogExtractors.Comparison

end

/-! ## Summing the uncovered characters with an exceptional set on each row -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick Compression
local notation "𝔽" => ZMod 2
variable {n m d h r l w v p J q H : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

@[expose] def outside (T : Finset (Word m)) (F : Word m → ℝ) (z : Word m) :=
  ∑ a, if a ∈ T then 0 else hat F a * phase a z

theorem Excludes.outside_sum (e : Excludes S h μ U)
    (P : Word n →ₗ[𝔽] Word m) (F : X → Word m → ℝ) (B : Y → ℝ)
    (hf : ∀ x, Weight (F x)) (hb : Weight B) (T : X → Finset (Word m))
    (cov : ∀ x y, μ x y ≠ 0 → ∀ a, Flat.transpose P a ∈ S x → a ∈ T x) :
    |∑ x, ∑ y, μ x y * B y * outside (T x) (F x) (P (U x y))| ≤
      (2:ℝ)^m * (1/2^h) := by
  let f (a : Word m) (x : X) := if a ∈ T x then 0 else hat (F x) a
  have price (a : Word m) :
      |∑ x, ∑ y, μ x y * B y * (if a ∈ T x then 0 else hat (F x) a * phase a (P (U x y)))| ≤
        1/(2:ℝ)^h := by
    have hu : Weight (f a) := by
      intro x
      by_cases ht : a ∈ T x <;> simp [f,ht,hat_abs (hf x) a]
    refine le_trans (le_of_eq (congrArg abs ?_)) (e (Flat.transpose P a) (f a) B hu hb)
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases hμ : μ x y = 0
    · simp [hμ]
    by_cases ht : a ∈ T x
    · simp [ht,f]
    have hn := mt (cov x y hμ a) ht
    simp only [hn,ht,↓reduceIte,f,Flat.transpose_eval]
    ac_rfl
  simp only [outside,mul_sum]
  simp_rw [sum_comm (s := (univ : Finset Y)) (t := (univ : Finset (Word m)))]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a _ => price a).trans ?_)
  simp

end PolylogExtractors.Comparison

end

/-! ## The pointwise contribution of the covered cosets -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick Compression
local notation "𝔽" => ZMod 2
variable {n m d h r l w v p J q H : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

/-- Leave the partition dependent on the row. When it is applied to z,
the Walsh coefficient is still a function of that row alone. -/
theorem inside_bound {ε : ℝ}
    (D : Word n →ₗ[𝔽] Word m) (A : Finset (Word m)) (F : Word n → ℝ)
    (hf : ∀ z, SmallBias (fun t => F (z + Flat.transpose D t)) ε)
    (z : Word n) :
    |F z - outside (univ.filter fun a => D a ∈ A) F z| ≤ (A.card:ℝ) * ε := by
  have eq : F z = outside (univ.filter fun a => D a ∈ A) F z +
      ∑ c ∈ A, avg (fun t => phase c t * F (z + Flat.transpose D t)) := by
    simp_rw [← twist]
    rw [inversion F z, sum_comm (s := A),outside,← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_ite_eq]
    by_cases h : D a ∈ A <;> simp [h]
  rw [sub_eq_iff_eq_add'.mpr eq]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun c _ => hf z c).trans ?_)
  simp

theorem Excludes.by_rows (e : Excludes S h μ U)
    (hp : ∀ x y, 0 ≤ μ x y) (P : Word n →ₗ[𝔽] Word m)
    (F : X → Word m → ℝ) (B : Y → ℝ) (hf : ∀ x, Weight (F x)) (hb : Weight B)
    {ε : ℝ}
    (ht : ∀ x y, μ x y ≠ 0 → ∃ T : Finset (Word m),
      (∀ a, Flat.transpose P a ∈ S x → a ∈ T) ∧
      ∀ z, |F x z - outside T (F x) z| ≤ ε) :
    |∑ x, ∑ y, μ x y * B y * F x (P (U x y))| ≤
      total μ * ε + (2:ℝ)^m * (1/2^h) := by
  have ex (x) : ∃ T : Finset (Word m), ∀ y, μ x y ≠ 0 →
      (∀ a, Flat.transpose P a ∈ S x → a ∈ T) ∧
      ∀ z, |F x z - outside T (F x) z| ≤ ε := by
    by_cases h : ∃ y, μ x y ≠ 0
    · obtain ⟨y,hy⟩ := h
      obtain ⟨T,hT⟩ := ht x y hy
      exact ⟨T,fun _ _ => hT⟩
    exact ⟨∅,fun y e => False.elim (h ⟨y,e⟩)⟩
  choose T hT using ex
  have u := e.outside_sum P F B hf hb T (fun x y a => (hT x y a).1)

  have triangle {a b e₁ e₂ : ℝ} (hb : |b| ≤ e₂) (hd : |a-b| ≤ e₁) :
      |a| ≤ e₁ + e₂ := by
    simpa only [sub_add_cancel] using
      (abs_add_le (a-b) b).trans (add_le_add hd hb)
  refine triangle u ?_
  simp only [← sum_sub_distrib,total,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_))
  by_cases hμ : μ x y = 0
  · simp [hμ]
  rw [← mul_sub,abs_mul,abs_mul,abs_of_nonneg (hp x y)]
  exact mul_le_mul (mul_le_of_le_one_right (hp x y) (hb y)) ((hT x y hμ).2 _)
    (abs_nonneg _) (hp x y)

end PolylogExtractors.Comparison

end

/-! ## A uniform separation budget for the first comparison -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick Compression
local notation "𝔽" => ZMod 2
variable {n m d h r l w v p J q H : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

@[expose] def PerRow (μ : X → Y → ℝ) (S : X → Finset (Word n))
    (P : Word n →ₗ[𝔽] Word m) (Q : Word m →ₗ[𝔽] Word v) (R : ℕ) :=
  ∀ x y, μ x y ≠ 0 → ∃ (e : ℕ) (D : Word m →ₗ[𝔽] Word e) (A : Finset (Word e)),
    A.card ≤ 2^R ∧ Function.Surjective (Q.comp (Flat.transpose D)) ∧
      ∀ a, Flat.transpose P a ∈ S x → D a ∈ A

theorem per_row : ∃ C : ℕ, 1 ≤ C ∧
    ∀ {n m v J p : ℕ}, 1 ≤ p → m ≤ 2^200*p → C ≤ J →
    ∀ {X Y : Type} (μ : X → Y → ℝ) (S : X → Finset (Word n))
      (P : Word n →ₗ[𝔽] Word m) (Q : Word m →ₗ[𝔽] Word v),
    (∀ x y, μ x y ≠ 0 → ∀ z, cost J (S x) (Flat.transpose P (Flat.transpose Q z)) ≤ J →
      z = 0) → PerRow μ S P Q (2^14*p) := by
  obtain ⟨C,_,ht⟩ := isolate_pair
  refine ⟨C*scale (2^200)^2*2^200+1,Nat.succ_pos _,?_⟩
  intro n m v J p hp hm hj X Y μ S P Q hg x y hμ
  have hK : scale (2^200) ≤ 221 := by
    unfold scale
    exact Nat.add_le_add_left ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      (by decide : 2 * 2^200 ≤ (2:ℕ)^201)) 20
  refine ht (K := 2^200) (J := J) (by decide) ?_ ?_ (Nat.le_of_succ_le hj)
    P Q (S x) (hg x y hμ)
  · exact (Nat.mul_le_mul_left 32 hK).trans ((by decide : 32 * 221 ≤ (2:ℕ)^14).trans
      (Nat.le_mul_of_pos_right _ hp))
  exact hm.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by decide)))

end PolylogExtractors.Comparison

end

/-! ## Translating the prefixes and disclosing both short labels -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick Compression
local notation "𝔽" => ZMod 2
variable {n m d h r l w v p J q H : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

variable {K : Word v → Word (p+p) → Word d}
variable {P : Word n →ₗ[𝔽] Word m} {Q : Word m →ₗ[𝔽] Word v}

/-- Each label is prescribed before its two local evaluations. -/
@[expose] def panel (K : Word v → Word (p+p) → Word d) (Q Q' : Word m →ₗ[𝔽] Word v)
    (a b : Word (p+p)) (s t : Word p) (f : Word d → Word d → ℝ) (z : Word m) :=
  if window p 0 (Q' z) = t then
    if window p 0 (Q z) = s then f (K (Q z) a) (K (Q' z) b) else 0
  else 0

theorem panel_weight (Q Q' : Word m →ₗ[𝔽] Word v)
    (a b : Word (p+p)) (s t : Word p)
    {f : Word d → Word d → ℝ} (hf : ∀ y, Weight (fun x => f x y)) :
    Weight (panel K Q Q' a b s t f) := by
  intro z
  rw [panel]
  split_ifs
  · exact hf _ _
  all_goals simp

theorem Starts.panel_bias (hk : Starts K)
    {D : Word m →ₗ[𝔽] Word n} (hD : Function.Surjective (Q.comp (Flat.transpose D)))
    (Q' : Word m →ₗ[𝔽] Word v)
    {a b : Word (p+p)} (hne : b ≠ a) (s t : Word p)
    {f : Word d → Word d → ℝ} (hf : ∀ y, Weight (fun x => f x y))
    (hz : ∀ y, ∑ x, f x y = 0) (z : Word m) :
    SmallBias (fun u => panel K Q Q' a b s t f (z + Flat.transpose D u)) (1/(2:ℝ)^d) := by
  let w (u : Word n) := z + Flat.transpose D u
  have aff (A : Word m →ₗ[𝔽] Word v) : AffineWord (fun u => A (w u)) :=
    ⟨A.comp (Flat.transpose D),A z,fun u => by
      simp only [w,map_add,LinearMap.comp_apply]; rw [add_comm]⟩
  have sur : Function.Surjective (fun u => Q (w u)) := by
    intro y
    obtain ⟨u,hu⟩ := hD (y-Q z)
    exact ⟨u,by simp only [w,map_add]; rw [← LinearMap.comp_apply,hu,add_comm,sub_add_cancel]⟩
  exact ((hk _ _ (aff Q) (aff Q') sur _ _ hne f hf hz).pin
    (AdviceLift.window_affine (aff Q) p) s).pin (AdviceLift.window_affine (aff Q') p) t

end PolylogExtractors.Comparison

end

/-! ## The two prescribed labels and their right-hand responses -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick Compression
local notation "𝔽" => ZMod 2
variable {n m d h r l w v p J q H : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}
variable (K : Word v → Word (p+p) → Word d) (Q Q' : Word m →ₗ[𝔽] Word v)
variable (A A' : Word p → Word p) (B B' : Word p → Word p)
@[expose] def retag (a b : Word (p+p)) : Word (p+p) :=
  if b = a then a + (fun _ => 1) else b

theorem retag_ne (h : 1 ≤ p) (a b : Word (p+p)) : retag a b ≠ a := by
  rw [retag]
  split
  · intro he
    have e := congrFun he ⟨0,h.trans (Nat.le_add_right _ _)⟩
    exact one_ne_zero (add_left_cancel (e.trans (add_zero _).symm))
  · assumption

theorem retag_eq {a b : Word (p+p)} (h : b ≠ a) : retag a b = b :=
  ite_eq_right h

abbrev Entry (p : ℕ) := (Word p × Word p) × Word p × Word p

theorem entry_card (p : ℕ) : Fintype.card (Entry p) = 2^(4*p) := by
  rw [show 4*p = (p+p)+(p+p) by omega]
  simp [Entry,pow_add]

@[expose] def entry (z : Word m) : Entry p :=
  let s := window p 0 (Q z)
  let t := window p 0 (Q' z)
  ((s,t),B s,B' t)

@[expose] def reply (j : Entry p) : ℝ :=
  if (B j.1.1,B' j.1.2) = j.2 then 1 else 0

theorem reply_bound (j : Entry p) : |reply B B' j| ≤ 1 := by
  unfold reply
  split <;> simp

@[expose] def origin (A B : Word p → Word p) (z : Word v) : Word (p+p) :=
  let s := window p 0 z
  Fin.append s (A s + B s)

@[expose] def testAt (f : Word d → Word d → ℝ) (z : Word m) :=
  let a := origin A B (Q z)
  let b := origin A' B' (Q' z)
  f (K (Q z) a) (K (Q' z) (retag a b))

@[expose] def role (A : Word p → Word p) (s t : Word p) :=
  Fin.append s (A s + t)

@[expose] def selected (f : Word d → Word d → ℝ) (z : Word m) (j : Entry p) :=
  let a := role A j.1.1 j.2.1
  let b := role A' j.1.2 j.2.2
  reply B B' j * panel K Q Q' a (retag a b) j.1.1 j.1.2 f z

end PolylogExtractors.Comparison

end

/-! ## Exponential transcript budget -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick Compression
local notation "𝔽" => ZMod 2
variable {n m d h r l w J q H : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Stage
variable (A : Stage U r d) (R : Reads l w d) (O : Marks r → Word n →ₗ[𝔽] Word l)

theorem iter_card (t : ℕ) :
    Fintype.card (A.iter R O t).Index =
      Fintype.card A.Index * 2^(t*(2*(r+1)*d)) := by
  induction t with
  | zero => rw [iter,Nat.zero_mul,pow_zero,mul_one]
  | succ t ih =>
    rw [iter]
    change Fintype.card (A.iter R O t).Frame = _
    rw [frame_card,ih,Nat.succ_mul t,mul_assoc 2,two_mul,pow_add,pow_add]
    simp only [mul_assoc]

theorem iter_room {t a : ℕ} (ha : Fintype.card A.Index ≤ 2^a)
    (hs : a+t*(2*(r+1)*d)+2*(r+1)*w+d ≤ h/2) :
    (A.iter R O t).room w h := by
  refine ⟨_,?_,hs⟩
  rw [iter_card,pow_add]
  exact Nat.mul_le_mul_right _ ha

end Stage

end PolylogExtractors.Comparison

end
