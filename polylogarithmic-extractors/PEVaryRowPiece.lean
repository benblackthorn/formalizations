module

public import PEVaryRowRival

public section
noncomputable section

/-! # Summing the root cost without dropping the selector weight -/

section

open Classical Finset
namespace PolylogExtractors.Vary

open Comparison Compression Thick Tower
variable {X Y : Type} {r l n d j h J : ℕ}

/-- This cost is charged to the mass of the retained measure. -/
@[expose] def price (r n j : ℕ) : ℝ :=
  r*(n/(2:ℝ)^deg j) + 1/2^(100*deg j)

/-- This cost is paid once for each tuple, independently of its mass. -/
@[expose] def localCost (r j h : ℕ) : ℝ :=
  r*(2:ℝ)^(2*deg j)*(1/2^h) + 1/(2:ℝ)^((h:ℝ)/3)

theorem invalid (z : Bundle r n) (w : Word (width r l)) (bad : ¬valid j z w) :
    1 ≤ ∑ i, ind (collide (l := l) j z w i) := by
  unfold valid separate Thick.labels at bad
  push Not at bad
  obtain ⟨i,e⟩ := bad
  have hc : collide (l := l) j z w i := (Compression.conflict e.symm).symm
  refine le_trans ?_ (single_le_sum (f := fun k => ind (collide (l := l) j z w k))
    (fun _ _ => (Compression.unit _).1) (mem_univ i))
  rw [ind, ite_eq_left hc]

theorem penalty {A M : ℝ} (ha : |A| ≤ M) (C : Word l → Word (deg j+deg j) → Word d)
    (T : Event r d) (z : Bundle r n) (w : Word (width r l)) :
    A * score j C T z w ≤
      (if valid j z w then A * score j C T z w else 0) +
      ∑ i, M * ind (collide (l := l) j z w i) := by
  have nn : 0 ≤ M := (abs_nonneg _).trans ha
  split
  · exact le_add_of_nonneg_right (sum_nonneg fun _ _ => mul_nonneg nn (Compression.unit _).1)
  · rename_i bad
    rw [zero_add, ← mul_sum]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul ha ((Compression.bounded _ _).trans (invalid z w bad)) (abs_nonneg _) nn

variable [Fintype X] [Fintype Y] {μ : X → ℝ} {ν : Y → ℝ}
  {M : X → Y → ℝ} {U : X → Y → Word (width r l)}
  {a : X → Bundle r n} {b : Y → Bundle r n}

theorem collisions (hμ : Source μ 0) (hν : Source ν 0)
    (fresh : Fresh μ ν U M (firstBits r l (deg j)) (1/(2:ℝ)^h)) (nn : ∀ x y, 0 ≤ M x y)
    (dist : ∀ x y, 0 < M x y → ∀ i, (a x+b y) (some i) ≠ (a x+b y) none) :
    (∑ x, ∑ y, ∑ i, μ x * ν y * M x y *
      ind (collide (l := l) j (a x+b y) (U x y) i)) ≤
    (∑ x, ∑ y, μ x*ν y*M x y) * (r*(n/(2:ℝ)^deg j)) +
      r*(2:ℝ)^(2*deg j)*(1/2^h) := by
  refine (prescribe_sum (rival hμ hν fresh nn dist)).trans ?_
  simp only [Fintype.card_fin, mul_add, ← sum_mul]
  exact le_of_eq (by ring)

end PolylogExtractors.Vary

end

/-! ## Discarding rows on which short lists can violate separation -/

section

open Classical Finset
namespace PolylogExtractors.Vary

variable {X : Type} [Fintype X] {μ : X → ℝ} {n m l J g k h : ℕ}

@[expose] def safe (μ : X → ℝ) (J k : ℕ) (f : Rows X n m) (τ : Word l → Word n) :=
  univ.filter fun x => ∀ ξ : Fin J → Word n, x ∉ fails μ k f τ ξ

theorem discard (hμ : Source μ 0) (f : Rows X n m) (τ : Word l → Word n)
    (cap : ∀ v ≠ 0, ∀ z, marginalLaw μ (fun x => f x (τ v)) z ≤ 1/(2:ℝ)^g)
    (room : J*(n+k)+h ≤ g) :
    (∑ x, if x ∈ safe μ J k f τ then 0 else μ x) ≤ 1/(2:ℝ)^h := by
  let I := Fin J → Word n
  let E := fun ξ : I => fails μ k f τ ξ
  have count : Fintype.card I = 2^(J*n) := by
    simp only [I, Word, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul,
      Nat.mul_comm n J]
  calc
    _ ≤ ∑ x, ∑ ξ : I, if x ∈ E ξ then μ x else 0 := by
      refine sum_le_sum fun x _ => ?_
      have pos (ξ : I) (_ : ξ ∈ univ) : 0 ≤ if x ∈ E ξ then μ x else 0 := by
        split <;> first | exact hμ.1 _ | exact le_rfl
      split
      · exact sum_nonneg pos
      · rename_i hx
        obtain ⟨ξ,hξ⟩ := not_forall.mp fun q => hx (mem_filter.mpr ⟨mem_univ _,q⟩)
        have e : x ∈ E ξ := not_not.mp hξ
        exact (ite_eq_left e).symm.le.trans (single_le_sum pos (mem_univ ξ))
    _ ≤ ∑ _ : I, (2:ℝ)^(J*k) * (1/2^g) := by
      rw [sum_comm]
      exact sum_le_sum fun ξ _ => by
        simpa only [← sum_filter, filter_mem_eq_inter, univ_inter] using fail_bound hμ k f τ cap ξ
    _ ≤ _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, count, Nat.cast_pow, Nat.cast_ofNat,
        ← mul_assoc, ← pow_add, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity)
          (by positivity), one_mul, ← pow_add, ← Nat.left_distrib]
      exact pow_le_pow_right₀ one_le_two room

end PolylogExtractors.Vary

end

/-! ## Each retained row has a gap at every nonzero distinguished frequency -/

section

open Classical Finset
namespace PolylogExtractors.Vary

open Comparison Thick
variable {X : Type} [Fintype X] {μ : X → ℝ} {r l m J k : ℕ}

theorem gap (hμ : Source μ 0) (hk : 1 ≤ k) (f : Rows X (width r l) m)
    {x : X} (hx : x ∈ safe μ J k f (Flat.transpose (original r l))) :
    Gap r l J (exceptions μ k f x) := by
  refine ⟨zero_mem hμ hk f x, ?_⟩
  intro ξ hξ v hv
  by_contra ne
  exact (mem_filter.mp hx).2 ξ (mem_filter.mpr ⟨mem_univ _,hξ,v,ne,hv⟩)

/-- Zero pads a singleton to a list of any positive length. -/
theorem outside {S : Finset (Word (width r l))} (hJ : 1 ≤ J)
    (hs : Gap r l J S) {η : Word l} (ne : η ≠ 0) :
    Flat.transpose (original r l) η ∉ S := by
  intro he
  let j : Fin J := ⟨0,hJ⟩
  apply ne
  apply hs.2 (fun i => if i = j then Flat.transpose (original r l) η else 0)
  · intro i
    split
    · exact he
    exact hs.1
  · simp

end PolylogExtractors.Vary

end

/-! ## Prefix estimates for nonnegative weights on the retained rows -/

section

open Classical Finset
namespace PolylogExtractors.Vary

open Comparison Thick
variable {X Y : Type} [Fintype X] [Fintype Y] {r l p J h : ℕ}
  {μ : X → ℝ} {ν : Y → ℝ} {S : X → Finset (Word (width r l))}
  {U : X → Y → Word (width r l)} {M : X → Y → ℝ}

theorem fresh (hJ : 1 ≤ J) (hp : p ≤ l)
    (hg : ∀ x y, M x y ≠ 0 → Gap r l J (S x))
    (hm : Excludes S h (fun x y => μ x * ν y * M x y) U) :
    Fresh μ ν U M (firstBits r l p) (1/(2:ℝ)^h) := by
  intro ξ hξ u v hu hv
  obtain ⟨η,hη,he⟩ := prefix_lift r hp hξ
  rw [he]
  refine le_of_eq_of_le (congrArg abs ?_) (hm (Flat.transpose (original r l) η) _ _ hu hv)
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  split
  · rename_i inside
    have e : M x y = 0 := by
      by_contra hn
      exact outside hJ (hg x y hn) hη inside
    rw [e,mul_zero,zero_mul]
  simp only [mul_assoc,mul_left_comm,mul_comm]

end PolylogExtractors.Vary

end

/-! ## Combining the valid-advice test and all prefix collisions -/

section

open Classical Finset
namespace PolylogExtractors.Vary

open Comparison Compression Thick Tower
variable {X Y : Type} [Fintype X] [Fintype Y]
  {r l n d j h J : ℕ} {μ : X → ℝ} {ν : Y → ℝ}
  {M A : X → Y → ℝ} {U : X → Y → Word (width r l)}
  {a : X → Bundle r n} {b : Y → Bundle r n}
  {C : Word l → Word (deg j+deg j) → Word d}

theorem compare (hμ : Source μ 0) (hν : Source ν 0)
    (hc : Comparison.Controls r l (deg j) d h J C) (hJ : 1 ≤ J) (hp : deg j ≤ l)
    (S : X → Finset (Word (width r l)))
    (hA : ∀ x y, |A x y| ≤ M x y) (hM : ∀ x y, M x y ≤ 1)
    (e₁ : Excludes S h (fun x y => μ x * ν y * M x y) U)
    (e₂ : Excludes S h (fun x y => μ x * ν y * A x y) U)
    (hg : ∀ x y, M x y ≠ 0 → Gap r l J (S x))
    (dist : ∀ x y, 0 < M x y → ∀ i, (a x+b y) (some i) ≠ (a x+b y) none)
    (T : Y → Event r d) :
    (∑ x, ∑ y, μ x*ν y*A x y * score j C (T y) (a x+b y) (U x y)) ≤
      (∑ x, ∑ y, μ x*ν y*M x y) * price r n j + localCost r j h := by
  have nn (x y) : 0 ≤ M x y := (abs_nonneg _).trans (hA x y)
  have dom (x y) : |μ x*ν y*A x y| ≤ μ x*ν y*M x y := by
    have pos := mul_nonneg (hμ.1 x) (hν.1 y)
    rw [abs_mul, abs_of_nonneg pos]
    exact mul_le_mul_of_nonneg_left (hA x y) pos
  have top : (∑ x, ∑ y, μ x*ν y*M x y) ≤ 1 := by
    refine (sum_le_sum fun x _ => sum_le_sum fun y _ =>
      mul_le_of_le_one_right (mul_nonneg (hμ.1 x) (hν.1 y)) (hM x y)).trans_eq ?_
    rw [← sum_mul_sum, hμ.2.1, hν.2.1, one_mul]
  have hg' (x y) (h : 0 < μ x * ν y * M x y) : Gap r l J (S x) := by
    apply hg x y
    intro hz
    simp [hz] at h
  have validFee := compare_valid hc S dom top e₁ e₂ hg' a b T
  have invalidFee := collisions hμ hν (fresh hJ hp hg e₁) nn dist
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ =>
    penalty (dom x y) C (T y) (a x+b y) (U x y)).trans ?_
  simp only [sum_add_distrib]
  refine (add_le_add ((le_abs_self _).trans validFee) invalidFee).trans_eq ?_
  unfold price localCost
  ring

end PolylogExtractors.Vary

end

/-! ## A cover depending only on the first input -/

section

open Classical Finset
namespace PolylogExtractors.Vary

open Comparison Lift Thick

variable {X Y : Type} [Fintype X] [Fintype Y] {r l s m J g h T L K e : ℕ}
  {μ : X → ℝ} {ν : Y → ℝ} {a : X → Word s} {b : Y → Word m}
  {U : X → Y → Word (width r l)} {B : Forms (width r l) s m}

/-- Keep the original normalization after discarding rows. -/
@[expose] def trim (E : Finset X) (M : X → Y → ℝ) (x : X) (y : Y) :=
  if x ∈ E then M x y else 0

/-- The atom hypothesis is required only on distinguished frequencies. -/
@[expose] def RowGap (μ : X → ℝ) (a : X → Word s)
    (B : Forms (width r l) s m) (g : ℕ) :=
  ∀ v ≠ 0, ∀ z, marginalLaw μ
    (fun x => row a B x (Flat.transpose (original r l) v)) z ≤ 1/(2:ℝ)^g

theorem cover (room : Room (width r l) m J g h T L K e)
    (hμ : Source μ 0) (hν : Source ν 0) (hb : Spread ν b (1/(20*(T:ℝ))))
    (hu : Chart μ ν a b U B) (cap : RowGap (r := r) (l := l) μ a B g) :
    ∃ (E : Finset X) (S : X → Finset (Word (width r l))),
      (∑ x, if x ∈ E then 0 else μ x) ≤ 1/(2:ℝ)^h ∧
      (∀ x ∈ E, Gap r l J (S x)) ∧
      ∀ M : X → Y → ℝ, Profile M h L →
        Excludes S h (fun x y => μ x * ν y * trim E M x y) U := by
  let E := safe μ J (h+K) (row a B) (Flat.transpose (original r l))
  refine ⟨E,exceptions μ (h+K) (row a B),discard hμ _ _ cap room.lists,
    fun x hx => gap hμ (room.precision.trans (Nat.le_add_right _ _)) _ hx,?_⟩
  intro M hm
  apply excludes room hμ hν hb hu
  have pos : Weight (fun x => if x ∈ E then 1 else 0) := by
    intro x
    by_cases hx : x ∈ E <;> simp [hx]
  have oneY : Weight (fun _ : Y => 1) := by intro y; simp
  unfold trim
  simpa only [mul_one, ite_mul, one_mul, zero_mul] using hm.weights pos oneY

end PolylogExtractors.Vary

end

/-! ## Charging removed rows before summing over the selector tuples -/

section

open Classical Finset
namespace PolylogExtractors.Vary

variable {X Y : Type} [Fintype X] [Fintype Y] {μ : X → ℝ} {ν : Y → ℝ}
  {A M f : X → Y → ℝ} {E : Finset X} {p c δ : ℝ}

theorem restore_score (hμ : Source μ 0) (hν : Source ν 0)
    (hA : ∀ x y, |A x y| ≤ M x y) (hM : ∀ x y, M x y ≤ 1) (hp : 0 ≤ p)
    (hf : ∀ x y, |f x y| ≤ 1)
    (lost : (∑ x, if x ∈ E then 0 else μ x) ≤ δ)
    (bound : (∑ x, ∑ y, μ x*ν y*trim E A x y*f x y) ≤
      (∑ x, ∑ y, μ x*ν y*trim E M x y)*p + c) :
    (∑ x, ∑ y, μ x*ν y*(A x y*f x y - M x y*p)) ≤ c + δ := by
  have cut (x y) : A x y*f x y - M x y*p ≤
      (trim E A x y*f x y - trim E M x y*p) + (if x ∈ E then 0 else 1) := by
    by_cases hx : x ∈ E
    · simp [trim,hx]
    simp only [trim,hx,↓reduceIte,zero_mul,sub_zero,zero_add]
    have nn := mul_nonneg ((abs_nonneg _).trans (hA x y)) hp
    apply (sub_le_self _ nn).trans
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hf x y)).trans ((hA x y).trans (hM x y))
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (cut x y) (mul_nonneg (hμ.1 x) (hν.1 y))).trans ?_
  simp only [mul_add,sum_add_distrib]
  refine add_le_add ?_ (le_trans (le_of_eq ?_) lost)
  · simp only [mul_sub,sum_sub_distrib,← mul_assoc,← sum_mul]
    exact sub_le_iff_le_add'.mpr bound
  · refine sum_congr rfl fun x _ => ?_
    rw [← sum_mul, ← mul_sum, hν.2.1, mul_one]
    split <;> simp

end PolylogExtractors.Vary

end

/-! ## Common comparison on one pair of pieces, for both seed constructions -/

section

open Classical Finset
namespace PolylogExtractors.Vary

open Compression Thick Tower Lift

variable {X Y : Type} [Fintype X] [Fintype Y]
  {r l n d j h J s m g T L K e : ℕ}
  {μ : X → ℝ} {ν : Y → ℝ} {ω : X → ℝ}
  {u : X → Word s} {v : Y → Word m} {B : Forms (width r l) s m}
  {M A : X → Y → ℝ} {U : X → Y → Word (width r l)}
  {a : X → Bundle r n} {b : Y → Bundle r n}
  {C : Word l → Word (deg j+deg j) → Word d}

theorem piece (room : Room (width r l) m J g h T L K e)
    (hμ : Source μ 0) (hν : Source ν 0) (hv : Spread ν v (1/(20*(T:ℝ))))
    (hu : Chart μ ν u v U B) (cap : RowGap (r := r) (l := l) μ u B g)
    (hc : Comparison.Controls r l (deg j) d h J C) (hJ : 1 ≤ J) (hp : deg j ≤ l)
    (hA : Profile A h L) (hM : Profile M h L) (hw : Weight ω)
    (dom : ∀ x y, |A x y| ≤ M x y)
    (dist : ∀ x y, 0 < M x y → ∀ i, (a x+b y) (some i) ≠ (a x+b y) none)
    (D : Y → Event r d) :
    (∑ x, ∑ y, μ x*ν y*(ω x*A x y * score j C (D y) (a x+b y) (U x y) -
      M x y * price r n j)) ≤ localCost r j h + 1/2^h := by
  obtain ⟨E,S,lost,hg,off⟩ := cover room hμ hν hv hu cap
  have weighted : Profile (fun x y => ω x*A x y) h L := by
    simpa only [mul_one] using hA.weights hw (show Weight (fun _ : Y => 1) by intro y; simp)
  have cap₁ (x y) : |ω x*A x y| ≤ M x y := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hw x)).trans (dom x y)
  have cap₂ (x y) : M x y ≤ 1 := (le_abs_self _).trans (hM.1 x y)
  refine restore_score (f := fun x y => score j C (D y) (a x+b y) (U x y))
    (A := fun x y => ω x*A x y) hμ hν cap₁ cap₂ (by unfold price; positivity)
    (fun _ _ => bounded _ _) lost ?_
  refine compare hμ hν hc hJ hp S ?_ ?_ (off M hM) (off _ weighted) ?_ ?_ D
  · intro x y
    by_cases hx : x ∈ E
    · simpa only [trim, hx, ↓reduceIte] using cap₁ x y
    simp [trim,hx]
  · intro x y
    by_cases hx : x ∈ E
    · simpa only [trim, hx, ↓reduceIte] using cap₂ x y
    simp [trim,hx]
  · intro x y he
    exact hg x (by by_contra hn; simp [trim,hn] at he)
  · intro x y he
    apply dist x y
    unfold trim at he
    split at he
    · exact he
    exact (lt_irrefl _ he).elim

end PolylogExtractors.Vary

end
