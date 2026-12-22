module

public import PEJointAdviceSizes

public section
noncomputable section

/-! # How many rivals a given number of refreshes handles -/

section

namespace PolylogExtractors.Comparison
open Finset

/-- Rival capacity starts at one, doubles while below b and then grows by b per round. -/
@[expose] def capacity (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => capacity b i + min (capacity b i) b

theorem grows {b : ℕ} (hb : 1 ≤ b) (i : ℕ) : i+1 ≤ capacity b i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [capacity]
    omega

theorem enough (b i : ℕ) (hb : 1 ≤ b) : i*b ≤ capacity b (b+i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,capacity,min_eq_right (by have := grows hb (b+i); omega)]
    exact Nat.add_le_add_right ih _

/-- First round with capacity at least T for block size max(1, ⌈√T⌉). -/
@[expose] def rounds (T : ℕ) :=
  let b := blockSize T
  ((range (2*b)).filter fun i => capacity b i < T).card

theorem rounds_bound (T : ℕ) : rounds T ≤ 2*blockSize T :=
  (card_filter_le _ _).trans_eq (card_range _)

theorem covers (T : ℕ) : T ≤ capacity (blockSize T) (rounds T) := by
  let b := blockSize T
  have ht : T ≤ capacity b (2*b) := by
    rw [two_mul]
    exact (square T).trans (enough _ _ (Nat.succ_pos _))
  by_contra! h
  have hn : rounds T < 2*b := by
    have hi : rounds T ≤ 2*b := rounds_bound _
    exact lt_of_le_of_ne hi fun e => h.not_ge (e.symm ▸ ht)
  have hm : Monotone (capacity b) := monotone_nat_of_le_succ (by
    intro i
    rw [capacity]
    exact Nat.le_add_right _ _)
  have sub : range (rounds T+1) ⊆ (range (2*b)).filter (fun i => capacity b i < T) := by
    intro i hi
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    exact mem_filter.mpr ⟨mem_range.mpr (hi'.trans_lt hn),(hm hi').trans_lt h⟩
  have hge : rounds T+1 ≤ rounds T := (card_range _).symm.le.trans (card_le_card sub)
  omega

theorem ceiling (b i : ℕ) : capacity b i ≤ 1+i*b := by
  induction i with
  | zero => simp [capacity]
  | succ i ih =>
    rw [capacity,Nat.succ_mul]
    omega

end PolylogExtractors.Comparison

end

/-! ## Budgets for histories, prefixes and the two reads -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick
local notation "𝔽" => ZMod 2
variable {n m d h r l p J q : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Balance

variable (a : AdviceRequest)

theorem row_length :
    a.T * (v a + 4*b a*D a + 2*w a) ≤ len a/16 := by
  have e : v a + 4*b a*D a + 2*w a ≤ 2^28*b a*D a := by
    have hb := Nat.le_mul_of_pos_left (D a) (size_b a)
    simp only [v,w,add_mul,mul_assoc]
    omega
  have h := Nat.mul_le_mul_left a.T e
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 16)).mpr
  refine (Nat.mul_le_mul_right _ h).trans_eq ?_
  unfold len
  ring

theorem fits : 80*w a ≤ len a := by
  have e : 80*w a ≤ 2^32*b a*D a := by
    have hb := Nat.le_mul_of_pos_left (D a) (size_b a)
    simp only [w,add_mul,mul_assoc]
    omega
  exact e.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.le_mul_of_pos_right _ a.hT)))

theorem read_width : 80*D a ≤ w a ∧ (2*b a+1)*D a ≤ w a/4 := by
  unfold w
  constructor
  · exact Nat.mul_le_mul_right _ (by omega)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ (by omega)

theorem fits_v : v a ≤ len a :=
  (Nat.le_add_right _ (4*b a*D a)).trans ((Nat.le_add_right _ (2*w a)).trans
    ((Nat.le_mul_of_pos_left _ a.hT).trans ((row_length a).trans (Nat.div_le_self _ _))))

theorem large_bits : a.T*(v a+4*b a*D a+4*w a+4*a.p) ≤ bits a/2 := by
  rw [bits,mul_assoc 100]
  omega

theorem overhead : v a+v a+4*a.p ≤ bits a/2 := by
  have e := Nat.le_mul_of_pos_left (v a+4*b a*D a+4*w a+4*a.p) a.hT
  rw [bits,mul_assoc 100]
  omega

end Balance

end PolylogExtractors.Comparison

end

/-! ## Admissible lengths for both short-seed calls -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick
local notation "𝔽" => ZMod 2
variable {n m d h r l p J q : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Balance

variable (a : AdviceRequest)

theorem height : H a ≤ D a := Nat.le_mul_of_pos_left _ (by decide)

theorem middle : D a ≤ w a :=
  (Nat.le_mul_of_pos_left _ (by decide : 0 < 80)).trans (read_width a).1

theorem wide : w a ≤ len a :=
  (Nat.le_mul_of_pos_left _ (by decide : 0 < 80)).trans (fits a)

theorem in_range (ht : a.T ≤ a.n) : a.T ≤ 2^a.p := by
  have h := a.hp
  unfold scale at h
  exact ht.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
    ((Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) (by omega))))

theorem levels (ht : a.T ≤ a.n) {m : ℕ} (hm : m ≤ len a) : scale m ≤ 8*H a := by
  have h₁ := in_range a ht
  have e : 2*m ≤ 2^(204+a.p+a.p+a.p) := by
    calc
      _ ≤ 2*len a := Nat.mul_le_mul_left 2 hm
      _ = (2*2^32*2^160*2000) * a.T * b a * a.p := by unfold len D H; ring
      _ ≤ 2^204 * 2^a.p * 2^a.p * 2^a.p :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by decide) h₁)
          ((below a.hT).trans h₁)) Nat.lt_two_pow_self.le
      _ = _ := by rw [pow_add,pow_add,pow_add]
  have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr e
  have := pos a
  unfold scale H
  omega

theorem enough_bits : 2^150*(8*H a) ≤ D a := by
  unfold D
  omega

theorem enough_error : 4*(8*H a) ≤ D a := by
  unfold D
  omega

end Balance

end PolylogExtractors.Comparison

end

/-! ## The row space of a sequence of linear queries -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick
local notation "𝔽" => ZMod 2
variable {n m d h : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

/-- Row space of the linear query, realized as the image of its transpose. -/
@[expose] def rows (Q : Word n →ₗ[𝔽] Word d) := LinearMap.range (Flat.transpose Q)

theorem rows_size (Q : Word n →ₗ[𝔽] Word d) : Module.finrank 𝔽 (rows Q) ≤ d := by
  exact (Flat.transpose Q).finrank_range_le.trans (by simp [Word])

theorem rows_comp (Q : Word n →ₗ[𝔽] Word m) (R : Word m →ₗ[𝔽] Word d) :
    rows (R.comp Q) ≤ rows Q := by
  unfold rows
  rw [transpose_comp]
  exact LinearMap.range_comp_le_range _ _

/-- Stack two linear queries by concatenating their answers on the same input. -/
@[expose] def join (Q : Word n →ₗ[𝔽] Word m) (R : Word n →ₗ[𝔽] Word d) :
    Word n →ₗ[𝔽] Word (m+d) where
  toFun z := Fin.append (Q z) (R z)
  map_add' x y := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  map_smul' a x := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

theorem join_eq (Q : Word n →ₗ[𝔽] Word m) (R : Word n →ₗ[𝔽] Word d)
    (x : Word n) (u : Word m) (v : Word d) :
    join Q R x = Fin.append u v ↔ Q x = u ∧ R x = v := by
  change Fin.append (Q x) (R x) = _ ↔ _
  constructor
  · intro h
    exact ⟨funext fun i => by simpa using congrFun h (Fin.castAdd d i),
      funext fun i => by simpa using congrFun h (Fin.natAdd m i)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem rows_join (Q : Word n →ₗ[𝔽] Word m) (R : Word n →ₗ[𝔽] Word d) :
    rows (join Q R) ≤ rows Q ⊔ rows R := by
  rintro _ ⟨a,rfl⟩
  let u : Word m := fun j => a (Fin.castAdd d j)
  let v : Word d := fun j => a (Fin.natAdd m j)
  refine Submodule.mem_sup.mpr
    ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,?_⟩
  funext k
  change Flat.linear u (Q (Pi.single k 1)) + Flat.linear v (R (Pi.single k 1)) =
    Flat.linear a (Fin.append (Q (Pi.single k 1)) (R (Pi.single k 1)))
  simp [Flat.eval_linear,Fin.sum_univ_add,u,v]

end PolylogExtractors.Comparison

end

/-! ## Binary ranks measured on kernels -/

section

namespace PolylogExtractors.Six
open Tower Module LinearMap
local notation "𝔽" => ZMod 2

variable {V W U : Type} [AddCommGroup V] [Module 𝔽 V]
  [AddCommGroup W] [Module 𝔽 W] [AddCommGroup U] [Module 𝔽 U]

/-- Rank of a binary map. -/
abbrev rk (f : V →ₗ[𝔽] W) := finrank 𝔽 (range f)

/-- Dimension left in f after fixing g. -/
abbrev left (f : V →ₗ[𝔽] W) (g : V →ₗ[𝔽] U) := finrank 𝔽 ((ker g).map f)

theorem rk_comp_left [FiniteDimensional 𝔽 W] (f : W →ₗ[𝔽] U) (g : V →ₗ[𝔽] W) :
    rk (f.comp g) ≤ rk f := Submodule.finrank_mono (range_comp_le_range g f)

theorem rk_comp_right [FiniteDimensional 𝔽 W] (f : W →ₗ[𝔽] U) (g : V →ₗ[𝔽] W) :
    rk (f.comp g) ≤ rk g := by
  rw [rk, range_comp]
  exact Submodule.finrank_map_le f _

theorem rk_comp_surj (f : W →ₗ[𝔽] U) {g : V →ₗ[𝔽] W} (h : Function.Surjective g) :
    rk (f.comp g) = rk f := by
  rw [rk, range_comp, range_eq_top.mpr h, Submodule.map_top]

theorem rk_comp_inj {f : W →ₗ[𝔽] U} (g : V →ₗ[𝔽] W) (h : Function.Injective f) :
    rk (f.comp g) = rk g := by
  rw [rk, range_comp, ← Submodule.range_subtype (range g), ← range_comp]
  exact LinearMap.finrank_range_of_inj (h.comp (range g).subtype_injective)

theorem rk_add [FiniteDimensional 𝔽 W] (f g : V →ₗ[𝔽] W) :
    rk (f+g) ≤ rk f + rk g := by
  refine le_trans (Submodule.finrank_mono ?_)
    ((range f).finrank_add_le_finrank_add_finrank (range g))
  rintro _ ⟨x,rfl⟩
  exact Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨x,rfl⟩,rfl⟩

theorem rk_sub [FiniteDimensional 𝔽 W] (f g : V →ₗ[𝔽] W) :
    rk (f-g) ≤ rk f + rk g := by
  rw [sub_eq_add_neg]
  have h := rk_add f (-g)
  unfold rk at h
  rw [LinearMap.range_neg g] at h
  exact h

variable [FiniteDimensional 𝔽 V]

theorem left_eq (f : V →ₗ[𝔽] W) (S : Submodule 𝔽 V) :
    finrank 𝔽 (S.map f) + finrank 𝔽 (S ⊓ ker f : Submodule 𝔽 V) = finrank 𝔽 S := by
  have h := (f.comp S.subtype).finrank_range_add_finrank_ker
  rw [range_comp, Submodule.range_subtype, ker_comp,
    ← S.finrank_map_subtype_eq ((ker f).comap S.subtype), Submodule.map_comap_eq,
    Submodule.range_subtype] at h
  exact h

theorem balance (f : V →ₗ[𝔽] W) (g : V →ₗ[𝔽] U) :
    rk f + left g f = rk g + left f g := by
  have p := left_eq g (ker f)
  have q := left_eq f (ker g)
  rw [inf_comm] at q
  have a := f.finrank_range_add_finrank_ker
  have b := g.finrank_range_add_finrank_ker
  unfold rk left
  omega

theorem left_bound (f : V →ₗ[𝔽] W) (g : V →ₗ[𝔽] U) :
    rk f ≤ rk g + left f g := by rw [← balance]; omega

end PolylogExtractors.Six

end

/-! ## Field multiplication, dimension and nonvanishing -/

section

namespace PolylogExtractors.Six
open Tower Module LinearMap
local notation "𝔽" => ZMod 2

variable {V : Type} [AddCommGroup V] [Module 𝔽 V]

variable {j : ℕ}

/-- Multiplication by a fixed field element is linear over the binary field. -/
abbrev times (a : K j) := LinearMap.mulLeft 𝔽 a

theorem width (j : ℕ) : finrank 𝔽 (K j) = deg j := by
  rw [(bits j).finrank_eq]
  exact (Module.finrank_pi 𝔽).trans (Fintype.card_fin _)

theorem alpha_ne (j : ℕ) : alpha j ≠ 0 := by
  intro e
  have t := torsion j
  rw [e,zero_pow (Nat.mul_pos (by decide : 0 < 3) (Tower.pos j)).ne'] at t
  exact zero_ne_one t

end PolylogExtractors.Six

end

/-! ## Rank under restriction and the label `x + Ty` -/

section

namespace PolylogExtractors.Six
open Tower Module LinearMap
local notation "𝔽" => ZMod 2

variable {V W U : Type} [AddCommGroup V] [Module 𝔽 V]
  [AddCommGroup W] [Module 𝔽 W] [AddCommGroup U] [Module 𝔽 U]

variable [FiniteDimensional 𝔽 V] {r : ℕ}

theorem restrict (f g : V →ₗ[𝔽] W) (T : U →ₗ[𝔽] V) :
    left (f.comp T) (g.comp T) ≤ left f g := by
  apply Submodule.finrank_mono
  rintro _ ⟨x,h,rfl⟩
  exact ⟨T x,h,rfl⟩

/-- The label x + Ty. -/
@[expose] def row (T : V →ₗ[𝔽] V) := fst 𝔽 V V + T.comp (snd 𝔽 V V)

end PolylogExtractors.Six

end

/-! ## Encoding a label and an initial segment of the pad -/

section

namespace PolylogExtractors.Six
open Tower Module LinearMap
local notation "𝔽" => ZMod 2

/-- Consecutive coordinates as a linear map, with zeroes after the end. -/
@[expose] def cut (n d b : ℕ) : Word n →ₗ[𝔽] Word d where
  toFun := window d b
  map_add' x y := Window.add x y d b
  map_smul' c x := by
    funext i
    simp only [window, digit, Pi.smul_apply, RingHom.id_apply]
    split <;> simp

theorem cut_injective {n l : ℕ} (h : n ≤ l) : Function.Injective (cut n l 0) := by
  intro x y e
  funext i
  have d := congrFun e ⟨i.val,lt_of_lt_of_le i.isLt h⟩
  change digit x (0+i.val) = digit y (0+i.val) at d
  rwa [Nat.zero_add, Window.get, Window.get] at d

/-- Separate two adjacent blocks. -/
@[expose] def splitAt (d s t : ℕ) : Word d →ₗ[𝔽] Word s × Word t :=
  (cut d s 0).prod (cut d t s)

theorem split_onto {d s t : ℕ} (e : s+t = d) : Function.Surjective (splitAt d s t) := by
  subst d
  intro z
  exact ⟨Fin.append z.1 z.2, Prod.ext (Lengths.appended _ _) (Readout.window_append_right _ _)⟩

end PolylogExtractors.Six

end
