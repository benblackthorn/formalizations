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

/-- Walsh expansion of `F` with frequencies in `T` omitted. -/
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

/-- Each supported row admits D with QDᵀ onto and ≤2^R labels for exceptional frequencies. -/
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
/-- Complement the rival tag if it equals the distinguished tag. -/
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

/-- Two candidate prefixes paired with the right party's proposed replies. -/
abbrev Entry (p : ℕ) := (Word p × Word p) × Word p × Word p

theorem entry_card (p : ℕ) : Fintype.card (Entry p) = 2^(4*p) := by
  rw [show 4*p = (p+p)+(p+p) by omega]
  simp [Entry,pow_add]

/-- Actual prefixes of the two projections and the right party's replies. -/
@[expose] def entry (z : Word m) : Entry p :=
  let s := window p 0 (Q z)
  let t := window p 0 (Q' z)
  ((s,t),B s,B' t)

/-- Indicator that both proposed replies match the right party's functions. -/
@[expose] def reply (j : Entry p) : ℝ :=
  if (B j.1.1,B' j.1.2) = j.2 then 1 else 0

theorem reply_bound (j : Entry p) : |reply B B' j| ≤ 1 := by
  unfold reply
  split <;> simp

/-- Append the sum of both local replies to the prefix. -/
@[expose] def origin (A B : Word p → Word p) (z : Word v) : Word (p+p) :=
  let s := window p 0 z
  Fin.append s (A s + B s)

/-- Test both derived keys after complementing the rival tag if the tags match. -/
@[expose] def testAt (f : Word d → Word d → ℝ) (z : Word m) :=
  let a := origin A B (Q z)
  let b := origin A' B' (Q' z)
  f (K (Q z) a) (K (Q' z) (retag a b))

/-- Combine a prefix, its left reply and a proposed right reply. -/
@[expose] def role (A : Word p → Word p) (s t : Word p) :=
  Fin.append s (A s + t)

/-- Contribution to the key test when both prefixes and both replies match. -/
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

/-! # The transcript just before the first long read -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick Compression
local notation "𝔽" => ZMod 2
variable {n m d h r l w v p J q H : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Start
variable (K : Word v → Word (p+p) → Word d)
variable (U : X → Y → Word n) (Z : Marks r → Word n →ₗ[𝔽] Word v)
variable (A : X → Marks r → Word p → Word p) (B : Y → Marks r → Word p → Word p)

/-- Initial transcript storing all projections and both parties' replies at every mark. -/
abbrev Record (r v p : ℕ) := (Unit × Bundle r v) × Bundle r p × Bundle r p

/-- Local reply at the first `p` bits of the marked projection. -/
@[expose] def ask (A : X → Marks r → Word p → Word p) (i : Unit × Bundle r v)
    (x : X) (j : Marks r) := A x j (window p 0 (i.2 j))

/-- Prefix followed by the binary sum of the two recorded replies. -/
@[expose] def tag (i : Record r v p) (j : Marks r) :=
  Fin.append (window p 0 (i.1.2 j)) (i.2.1 j + i.2.2 j)

/-- Keep the distinguished tag and complement any rival tag matching it. -/
@[expose] def distinguish (i : Record r v p) : Marks r → Word (p+p)
  | none => tag i none
  | some j => retag (tag i none) (tag i (some j))

/-- Every original rival tag differs from the distinguished one. -/
@[expose] def admissible (i : Record r v p) :=
  ∀ j, tag i (some j) ≠ tag i none

theorem admitted {i : Record r v p} (h : admissible i) (j : Marks r) :
    distinguish i j = tag i j := by
  cases j with
  | none => rfl
  | some j => exact retag_eq (h j)

/-- Record projections and replies, then derive keys after complementing matching rival tags. -/
@[expose] def stage : Stage U r d where
  Index := Record r v p
  inst := inferInstance
  len := 0 + Fintype.card (Marks r)*v
  log := ((Log.start U).listen fun _ => Z).messages (ask A) (ask B)
  keys i j := K (i.1.2 j) (distinguish i j)

theorem len : (stage K U Z A B).len = (r+1)*v := by
  change 0+Fintype.card (Marks r)*v = _
  rw [zero_add,Compression.count]

theorem count : Fintype.card (stage K U Z A B).Index = 2^((r+1)*(v+2*p)) := by
  change Fintype.card ((Unit × Bundle r v) × Bundle r p × Bundle r p) = _
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,Fintype.card_unit,one_mul,
    Compression.size,Compression.size,two_mul,mul_add,mul_add,pow_add,pow_add]

end Start

end PolylogExtractors.Comparison

end

/-! ## Only the true names and answers contribute -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick Compression
local notation "𝔽" => ZMod 2
variable {n m d h r l w v p J q H : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}
variable (K : Word v → Word (p+p) → Word d) (Q Q' : Word m →ₗ[𝔽] Word v)
variable (A A' : Word p → Word p) (B B' : Word p → Word p)
theorem reconstruct (f : Word d → Word d → ℝ) (z : Word m) :
    testAt K Q Q' A A' B B' f z = ∑ j, selected K Q Q' A A' B B' f z j := by
  rw [Fintype.sum_eq_single (entry Q Q' B B' z)]
  · simp [selected,entry,reply,panel,testAt,origin,role]
  rintro ⟨⟨s,t⟩,u,v'⟩ h
  by_cases h₁ : window p 0 (Q z) = s
  · by_cases h₂ : window p 0 (Q' z) = t
    · have hn : (B s,B' t) ≠ (u,v') := by
        intro he
        apply h
        simp only [entry,h₁,h₂,he]
      simp only [selected,reply,hn,↓reduceIte,zero_mul]
    · simp [selected,panel,h₂]
  · simp [selected,panel,h₁,ite_self]

end PolylogExtractors.Comparison

end

/-! ## Comparison with the local evaluations fixed -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick Compression
local notation "𝔽" => ZMod 2
variable {n m d h r l w v p J q H : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}
variable {K : Word v → Word (p+p) → Word d}
variable {P : Word n →ₗ[𝔽] Word m} {Q : Word m →ₗ[𝔽] Word v} {R : ℕ}
theorem Starts.panel_sum (hk : Starts K) (e : Excludes S h μ U)
    (hp : ∀ x y, 0 ≤ μ x y) (ht : PerRow μ S P Q R) (Q' : Word m →ₗ[𝔽] Word v)
    {a b : X → Word (p+p)} (hne : ∀ x, b x ≠ a x)
    (s t : Word p) {f : X → Word d → Word d → ℝ}
    (hf : ∀ x y, Weight (fun z => f x z y)) (hz : ∀ x y, ∑ z, f x z y = 0)
    {B : Y → ℝ} (hb : Weight B) :
    |∑ x, ∑ y, μ x y * B y * panel K Q Q' (a x) (b x) s t (f x) (P (U x y))| ≤
      total μ * ((2:ℝ)^R * (1/2^d)) + (2:ℝ)^m * (1/2^h) := by
  refine e.by_rows hp P _ B (fun x => panel_weight Q Q' _ _ _ _ (hf x)) hb ?_
  intro x y hμ
  obtain ⟨e',D,A,hA,hD,ha⟩ := ht x y hμ
  refine ⟨univ.filter fun a => D a ∈ A,fun z h => mem_filter.mpr ⟨mem_univ _,ha z h⟩,?_⟩
  intro z
  exact (inside_bound D A _ (hk.panel_bias hD Q' (hne x) s t (hf x) (hz x)) z).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (by positivity))

end PolylogExtractors.Comparison

end

/-! ## Charging the four short prescriptions -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick Compression
local notation "𝔽" => ZMod 2
variable {n m d h r l w v p J q H : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}
variable {K : Word v → Word (p+p) → Word d}
variable {P : Word n →ₗ[𝔽] Word m} {Q : Word m →ₗ[𝔽] Word v} {R : ℕ}
theorem Starts.estimate (hk : Starts K) (e : Excludes S h μ U)
    (hμ : ∀ x y, 0 ≤ μ x y) (hp : 1 ≤ p)
    (ht : PerRow μ S P Q R) (Q' : Word m →ₗ[𝔽] Word v)
    (A A' : X → Word p → Word p) (B B' : Y → Word p → Word p)
    (f : X → Word d → Word d → ℝ) (hf : ∀ x y, Weight (fun z => f x z y))
    (hz : ∀ x y, ∑ z, f x z y = 0) :
    |∑ x, ∑ y, μ x y * testAt K Q Q' (A x) (A' x) (B y) (B' y) (f x) (P (U x y))| ≤
      2^(4*p) * (total μ * ((2:ℝ)^R * (1/2^d)) + (2:ℝ)^m * (1/2^h)) := by
  have term (j : Entry p) :
      |∑ x, ∑ y, μ x y *
        selected K Q Q' (A x) (A' x) (B y) (B' y) (f x) (P (U x y)) j| ≤
      total μ * ((2:ℝ)^R * (1/2^d)) + (2:ℝ)^m * (1/2^h) := by
    let a (x : X) := role (A x) j.1.1 j.2.1
    let b (x : X) := retag (a x) (role (A' x) j.1.2 j.2.2)
    simp only [selected,← mul_assoc (μ _ _)]
    exact hk.panel_sum e hμ ht Q' (a := a) (b := b)
      (fun _ => retag_ne hp _ _) j.1.1 j.1.2 (f := f) hf hz
      (B := fun y => reply (B y) (B' y) j) (fun y => reply_bound _ _ _)
  simp_rw [reconstruct K Q Q',mul_sum,
    sum_comm (s := (univ : Finset Y)) (t := (univ : Finset (Entry p)))]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => term j).trans ?_)
  rw [sum_const, card_univ, entry_card,nsmul_eq_mul]
  simp

end PolylogExtractors.Comparison

end

/-! ## One cover guarantee for every rival -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick Compression
local notation "𝔽" => ZMod 2
variable {n m d h r l w v p J q H : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

/-- Each auxiliary map Z′ admits covers for (Z, Z′) with at most 2^(2^14 · p) labels per
supported row. -/
@[expose] def HasCovers (μ : X → Y → ℝ) (S : X → Finset (Word n))
    (Z : Word n →ₗ[𝔽] Word v) (p : ℕ) :=
  ∀ Z' : Word n →ₗ[𝔽] Word v, PerRow μ S (join Z Z') (Six.cut (v+v) v 0) (2^14*p)

theorem has_covers : ∃ C : ℕ, 1 ≤ C ∧
    ∀ {n v J p : ℕ}, 1 ≤ p → v+v ≤ 2^200*p → C ≤ J →
    ∀ {X Y : Type} (μ : X → Y → ℝ) (S : X → Finset (Word n))
      (Z : Word n →ₗ[𝔽] Word v),
    (∀ x y, μ x y ≠ 0 → ∀ z, cost J (S x) (Flat.transpose Z z) ≤ J → z = 0) →
    HasCovers μ S Z p := by
  obtain ⟨C,hC,h⟩ := per_row
  refine ⟨C,hC,?_⟩
  intro n v J p hp hv hj X Y μ S Z hg Z'
  refine h hp hv hj μ S _ _ ?_
  intro x y hμ z
  rw [← LinearMap.comp_apply,← transpose_comp,first_join]
  exact hg x y hμ z

end PolylogExtractors.Comparison

end

/-! ## The total loss including all prescribed information -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick
local notation "𝔽" => ZMod 2
variable {n m d h r l w v p J q H : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

theorem initial_price {m p R d H h : ℕ} (a : R+4*p+H ≤ d) (b : m+4*p ≤ h/2)
    {x : ℝ} (hx : 0 ≤ x) :
    2^(4*p) * (x * ((2:ℝ)^R * (1/2^d)) + 2^m * (1/2^h)) ≤
      x * (1/2^H) + 1/2^(h/2) := by
  rw [mul_add,mul_left_comm _ x,mul_left_comm _ ((2:ℝ)^R),← mul_assoc (2^R),
      ← pow_add,mul_left_comm _ ((2:ℝ)^m),← mul_assoc (2^m),← pow_add]
  exact add_le_add (mul_le_mul_of_nonneg_left (History.Schedule.scaled_fee a) hx)
    (History.Schedule.scaled_fee (by omega))

end PolylogExtractors.Comparison

end

/-! ## One rival after the two short local conversations -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick Compression
local notation "𝔽" => ZMod 2
variable {n m d h r l w v p J q H : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}
variable (Z Z' : Word n →ₗ[𝔽] Word v)
variable (A A' : X → Word p → Word p) (B B' : Y → Word p → Word p)
/-- Distinguished key derived from the projected input and its original tag. -/
@[expose] def primary (K : Word v → Word (p+p) → Word d)
    (U : X → Y → Word n) (Z : Word n →ₗ[𝔽] Word v)
    (A : X → Word p → Word p) (B : Y → Word p → Word p) (x : X) (y : Y) :=
  K (Z (U x y)) (origin (A x) (B y) (Z (U x y)))

/-- Rival key computed with the rival tag complemented if it matches the distinguished tag. -/
@[expose] def challenger (K : Word v → Word (p+p) → Word d)
    (U : X → Y → Word n) (Z Z' : Word n →ₗ[𝔽] Word v)
    (A A' : X → Word p → Word p) (B B' : Y → Word p → Word p) (x : X) (y : Y) :=
  K (Z' (U x y)) (retag (origin (A x) (B y) (Z (U x y))) (origin (A' x) (B' y) (Z' (U x y))))

theorem Starts.pair {K : Word v → Word (p+p) → Word d} (hk : Starts K)
    (e : Excludes S h μ U) (hμ : ∀ x y, 0 ≤ μ x y) (hp : 1 ≤ p)
    (ht : HasCovers μ S Z p) (hd : 2^14*p+4*p+H ≤ d) (hh : v+v+4*p ≤ h/2)
    (f : X → Word d → Word d → ℝ) (hf : ∀ x y, Weight (fun z => f x z y))
    (hz : ∀ x y, ∑ z, f x z y = 0) :
    |∑ x, ∑ y, μ x y * f x (primary K U Z A B x y)
      (challenger K U Z Z' A A' B B' x y)| ≤ total μ * (1/2^H) + 1/2^(h/2) := by
  have H := hk.estimate e hμ hp (ht Z') (Six.cut (v+v) v v) A A' B B' f hf hz
  refine le_trans (le_of_eq ?_) (H.trans (initial_price hd hh
    (sum_nonneg fun x _ => sum_nonneg fun y _ => hμ x y)))
  apply congrArg abs
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [testAt,← LinearMap.comp_apply,first_join,second_join]
  rfl

end PolylogExtractors.Comparison

end

/-! ## Overestimating the history by all prefixes and one rival word -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick Compression
local notation "𝔽" => ZMod 2
variable {n m d h r l w v p J q H : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Start
variable (K : Word v → Word (p+p) → Word d)
variable (U : X → Y → Word n) (Z : Marks r → Word n →ₗ[𝔽] Word v)
variable (A : X → Marks r → Word p → Word p) (B : Y → Marks r → Word p → Word p)
variable (R : Reads l w d) (O : Marks r → Word n →ₗ[𝔽] Word l)

theorem one_mark {I : Finset (Fin r)} (hi : I.card ≤ 1) :
    ∃ j : Marks r, ∀ i ∈ I, some i = j := by
  by_cases hn : I.Nonempty
  · obtain ⟨j,hj⟩ := hn
    exact ⟨some j,fun i he => congrArg some (card_le_one.mp hi i he j hj)⟩
  exact ⟨none,fun i he => False.elim (hn ⟨i,he⟩)⟩

/-- Span of all prefix queries and one long read keyed by `z`. -/
@[expose] def space (j : Marks r) (z : Word d) :=
  allRows Z ⊔ rows ((R.draw z).comp (O j))

theorem size (j : Marks r) (z : Word d) :
    Module.finrank 𝔽 (space Z R O j z) ≤ (r+1)*v+w :=
  (dim_add _ _).trans (Nat.add_le_add (dim_all _) (rows_size _))

/-- Challenger key at mark `j` relative to the distinguished projection. -/
@[expose] def rival (j : Marks r) :=
  challenger K U (Z none) (Z j) (fun x => A x none) (fun x => A x j)
    (fun y => B y none) (fun y => B y j)

theorem space_contains {I : Finset (Fin r)} {j : Marks r} (hi : ∀ i ∈ I, some i = j)
    (x : X) (y : Y) :
    let D := stage K U Z A B
    D.span R O (D.log.atPair x y) I ≤ space Z R O j (rival K U Z A B j x y) := by
  refine sup_le ((show rows ((stage K U Z A B).log.map
    ((stage K U Z A B).log.atPair x y)) ≤ allRows Z from ?_).trans
    le_sup_left) (hull_le.mpr ?_)
  · exact (Log.start U).contained (fun _ => Z) ((stage K U Z A B).log.atPair x y).1
      (by change rows (0 : Word n →ₗ[𝔽] Word 0) ≤ _;rw [zero_rows];exact bot_le)
      (member_all Z)
  intro i he
  have hj := hi i he
  subst j
  exact le_sup_right

end Start

end PolylogExtractors.Comparison

end

/-! ## The small exceptional set of prefixes -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick Compression
local notation "𝔽" => ZMod 2
variable {n m d h r l w J q H : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Stage
variable (A : Stage U r d) (R : Reads l w d) (O : Marks r → Word n →ₗ[𝔽] Word l)

/-- Prefixes failing the short read test, empty for an unaccepted transcript. -/
@[expose] def fault (s : Finset (Word n)) (J q : ℕ)
    (I K : Finset (Fin r)) (u : A.Index × Bundle r d) : Finset (Word d) :=
  if A.accepted R O s J q I K u.1 then
    univ.filter fun z => ¬ A.passes R O s J u.1 I K u.2 z
  else ∅

theorem fault_bound (e : R.shortLaw q H) (s : Finset (Word n)) (J : ℕ)
    {I K : Finset (Fin r)} (hI : (2*I.card+1)*d ≤ w/4)
    (u : A.Index × Bundle r d) :
    density (A.fault R O s J q I K u) ≤ 1/(2:ℝ)^H := by
  rw [fault]
  split
  next h =>
    refine e (A.words R O u.1 none) (A.span R O u.1 K)
      (A.extra R O u.1 I u.2) (cost J s) (triangle J s)
      ((A.extra_size R O u.1 I u.2).trans hI) ?_
    rw [words, transpose_comp]
    exact h.2.2
  · simp only [density,card_empty,Nat.cast_zero,zero_div]
    positivity

theorem fault_clear (s : Finset (Word n)) {I K : Finset (Fin r)}
    {u : A.Index × Bundle r d} (e : (A.fault R O s J q I K u).Nonempty) :
    ClearAt (A.heads R O u.1 none) (rows ((A.reveal R O I).map u)) s := by
  by_cases h : A.accepted R O s J q I K u.1
  · exact (A.safe_head R O h.1).mono (A.prefix_rows R O I u)
  · simp [fault,h] at e

end Stage

end PolylogExtractors.Comparison

end

/-! ## The weighted mass of a failed short read -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick Compression
local notation "𝔽" => ZMod 2
variable {n m d h r l w J q H : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Stage
variable (A : Stage U r d) (R : Reads l w d) (O : Marks r → Word n →ₗ[𝔽] Word l)

/-- The distinguished prefix fails after acceptance and disclosure of the rival prefixes in `I`. -/
@[expose] def oneReject (S : X → Finset (Word n)) (J q : ℕ)
    (I K : Finset (Fin r)) (x : X) (y : Y) :=
  let u := (A.reveal R O I).atPair x y
  A.heads R O u.1 none (U x y) ∈ A.fault R O (S x) J q I K u

theorem one_price (J : ℕ) (e : Excludes S h μ U) (hp : ∀ x y, 0 ≤ μ x y)
    (hs : R.shortLaw q H) {I K : Finset (Fin r)} (hI : (2*I.card+1)*d ≤ w/4) :
    mass μ (A.oneReject R O S J q I K) ≤ total μ * (1/(2:ℝ)^H) +
      Fintype.card (A.Index × Bundle r d) * ((2:ℝ)^d * (1/2^h)) :=
  (A.reveal R O I).hit e hp (fun i => A.heads R O i.1 none)
    (fun i x => A.fault R O (S x) J q I K i)
    (fun i x _ _ => A.fault_bound R O hs (S x) J hI i)
    (fun _ x _ _ he => A.fault_clear R O (S x) he)

end Stage

end PolylogExtractors.Comparison

end
