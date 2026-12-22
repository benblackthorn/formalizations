module

public import PEMultiShiftPrices

public section
noncomputable section

/-! # Fitting all suffix keys and all quotient bits -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

namespace Plan

theorem z_low (p : Plan) (j : ℕ) : 256*p.A + (p.s j + p.s j) * arity j ≤ p.e j := by
  have h := large (128*p.A + arity j * p.s j)
  rw [add_mul, Nat.mul_comm (p.s j)]
  unfold e eIndex
  omega

theorem quotient_fits (p : Plan) (j : ℕ) : p.s j + p.s j ≤ p.e j := by
  have hj := arity_pos j
  have h := Nat.mul_le_mul_left (p.s j+p.s j) hj
  have hz := p.z_low j
  omega

namespace Valid

variable {p : Plan} (hp : p.Valid)

include hp

theorem pos : 1 ≤ p.A := by
  have := hp.scales
  have : 0 < 2^p.t := by positivity
  omega

theorem size : p.A + scale p.n ≤ p.M := by
  have h := Nat.mul_le_mul_left p.A hp.depth
  have := hp.budget
  omega

theorem t_bound : p.t ≤ p.M := by
  have h := Nat.mul_le_mul_right p.t hp.pos
  have := hp.budget
  omega

theorem bits_bound : p.t ≤ Nat.clog 2 (2*p.M) := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  exact (hp.scales.trans (by have := hp.size; omega : 2*p.A ≤ 2*p.M)).trans
    (Nat.le_pow_clog (by decide) _)

omit hp in
theorem order {j : ℕ} (hj : j < p.t) : arity j ≤ 2^p.t :=
  Nat.pow_le_pow_right (by decide) hj

theorem t_fits (j : ℕ) : p.t ≤ p.s j := by
  apply le_trans _ (large (p.precision j + 40 + Nat.clog 2 (2*p.M)))
  have := hp.bits_bound
  omega

theorem key_count {j : ℕ} (hj : j < p.t) : arity j ≤ 2^p.s j :=
  (order hj).trans (Nat.pow_le_pow_right (by decide) (hp.t_fits j))

theorem key_width {j : ℕ} (hj : j < p.t) : p.b ≤ p.s j := by
  have H := (p.precision_price j).1.trans (Nat.mul_le_mul_left _ (order hj))
  have ht : p.b ≤ p.precision j + p.t := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (2:ℕ)^p.t by positivity)
    rw [Nat.mul_add, Nat.mul_comm _ (p.precision j)]
    have := hp.suffix
    omega
  apply le_trans ht
  apply le_trans _ (large (p.precision j + 40 + Nat.clog 2 (2*p.M)))
  have := hp.bits_bound
  omega

end Valid
end Plan

end PolylogExtractors.MultiShift

end

/-! ## Summing the interpolation widths over all scales -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

theorem arity_sum (t : ℕ) : (∑ j : Fin t, arity j.val) ≤ 2*2^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, arity_double, pow_succ] at *
    omega

namespace Plan

theorem width_at (p : Plan) (j : ℕ) :
    p.s j * arity j ≤ 768*p.A + (252 + 6*Nat.clog 2 (2*p.M)) * arity j := by
  have hx := Nat.mul_le_mul_right (arity j) (small (p.precision j + 40 + Nat.clog 2 (2*p.M)))
  apply hx.trans
  have h := (p.precision_price j).2
  nlinarith

namespace Valid

variable {p : Plan} (hp : p.Valid)

include hp

theorem log_price : 2^p.t * Nat.clog 2 (2*p.M) ≤ 4*p.M := by
  have hlo : 0 < (2:ℕ)^p.t := by positivity
  have hc : Nat.clog 2 (2*p.M) ≤ p.t + 2*p.M / 2^p.t := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_add]
    have h := Nat.div_add_mod (2*p.M) (2^p.t)
    have hu := Nat.mod_lt (2*p.M) hlo
    have := Nat.mul_le_mul_left (2^p.t) (Nat.lt_two_pow_self (n := 2*p.M / 2^p.t))
    rw [Nat.mul_succ] at this
    omega
  refine (Nat.mul_le_mul_left _ hc).trans ?_
  rw [Nat.mul_add]
  have ht := Nat.mul_le_mul_right p.t hp.scales
  rw [Nat.mul_assoc] at ht
  have hb := Nat.div_mul_le_self (2*p.M) (2^p.t)
  rw [Nat.mul_comm] at hb
  have := hp.budget
  omega

theorem total : (∑ j : Fin p.t, p.s j.val * arity j.val) ≤ 2048*p.M := by
  refine (sum_le_sum (fun (j : Fin p.t) _ => p.width_at j.val)).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum]
  refine (Nat.add_le_add_left (Nat.mul_le_mul_left _ (arity_sum p.t)) _).trans ?_
  have h := hp.scales
  have h1 := hp.log_price
  have h2 := hp.size
  have h3 := hp.budget
  nlinarith

end Valid
end Plan

end PolylogExtractors.MultiShift

end

/-! ## Bounds for the address, prefix and line field -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

namespace Plan

variable (p : Plan)

theorem addr_low : p.v+p.v ≤ p.addr := Nat.le_add_right _ _

theorem v_low : 512*(p.A+scale p.n) ≤ p.v := by
  apply le_trans _ (large _)
  omega

theorem d_low : p.b ≤ p.d := Nat.le_add_right _ _

theorem z_bound : p.zStart p.t ≤ p.L := by
  apply le_trans _ (large _)
  omega

theorem d_le_L : p.d ≤ p.L :=
  (Nat.le_add_right _ _).trans p.z_bound

theorem L_low : 512*p.A ≤ p.L := by
  have := p.d_le_L
  have := p.v_low
  have := p.addr_low
  unfold d at *
  omega

theorem L_pos : 0 < p.L := degree_pos _

theorem e_high (j : ℕ) : p.eSize j ≤ 12*(128*p.A + p.s j * arity j + 1) := by
  rw [eSize, Nat.mul_comm (p.s j)]
  have := small (128*p.A + arity j * p.s j)
  unfold e eIndex
  omega

namespace Valid

variable {p : Plan} (hp : p.Valid)

include hp

theorem v_le : p.v ≤ 2048*p.M := by
  apply le_trans (small _) _
  have := hp.size
  have := hp.pos
  omega

theorem suffix_le : p.b ≤ 3*p.M := by
  suffices p.b ≤ 2*p.A+p.t by
    have := hp.size
    have := hp.t_bound
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2:ℕ)^p.t by positivity)
  rw [Nat.mul_add]
  exact hp.suffix.trans <| Nat.add_le_add_right
    (Nat.le_mul_of_pos_left _ (by positivity)) _

theorem addr_le : p.addr ≤ 8192*p.M := by
  have hs := hp.total
  have hv := hp.v_le
  simp only [addr, aStart, aSize, add_mul, sum_add_distrib]
  omega

theorem d_le : p.d ≤ 2^32*p.M := by
  have := hp.addr_le
  have := hp.suffix_le
  unfold d
  omega

theorem z_le : p.zStart p.t ≤ 65536*p.M := by
  have he := sum_le_sum (s := univ) fun (j : Fin p.t) _ => p.e_high j.val
  rw [← mul_sum, sum_add_distrib, sum_add_distrib] at he
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_one] at he
  have := hp.total
  have := hp.suffix_le
  have := hp.addr_le
  have := hp.t_bound
  have := hp.budget
  unfold zStart d
  nlinarith

theorem L_le : p.L ≤ 2^32*p.M := by
  apply le_trans (small _) _
  have := hp.z_le
  have := hp.t_bound
  have := hp.depth
  omega

end Valid
end Plan

end PolylogExtractors.MultiShift

end

/-! ## The rounded scale of the observation classes -/

section

open Classical Finset

namespace PolylogExtractors.JointCells
open Real Border
variable {J R L H B : ℕ} {p : CellCase} {m : Mode} {A : Obs p} {a : ℝ}

theorem layers_pos (p : CellCase) (m : Mode) : 1 ≤ layers p m :=
  Nat.clog_pos (by decide) (by omega)

theorem layers_range (h : 4 ≤ p.H) (m : Mode) :
    min p.H (volume p m) ≤ 2^layers p m ∧ 2^layers p m ≤ 2*p.H := by
  let v := max 2 (min p.H (volume p m))
  have hv : 1 < v := by unfold v;omega
  have hu : v ≤ p.H := by unfold v;omega
  have ht := layers_pos p m
  have ht' : 2^(layers p m - 1) < v := Nat.pow_pred_clog_lt_self _ hv
  refine ⟨le_trans (le_max_right _ _) (Nat.le_pow_clog (by decide) v),?_⟩
  rw [show layers p m = (layers p m - 1)+1 by omega, pow_succ,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (ht'.le.trans hu)

theorem height_cost (h : 4 ≤ p.H) (m : Mode) :
    suffix p m ≤ bits p m + layers p m := by
  have hu := (layers_range h m).1
  have hh : min (Nat.log 2 p.H) (suffix p m) ≤ layers p m := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    refine le_trans (le_min ?_ ?_) hu
    · exact (Nat.pow_le_pow_right (by decide) (min_le_left _ _)).trans
        (Nat.pow_log_le_self 2 (by omega))
    exact Nat.pow_le_pow_right (by decide) (min_le_right _ _)
  unfold bits
  omega

theorem plan_valid (h : 4 ≤ p.H) (m : Mode) : (plan p m).Valid := by
  have hl := (layers_range h m).2
  have he := Nat.le_mul_of_pos_right p.H (bits_one p m)
  refine ⟨layers_pos p m,show 2^layers p m ≤ 2*(p.H*bits p m) by omega,le_rfl,?_⟩
  refine le_trans (Nat.mul_le_mul_left (2^layers p m) (height_cost h m)) ?_
  rw [Nat.mul_add]
  exact Nat.add_le_add_right ((Nat.mul_le_mul_right (bits p m) hl).trans_eq
    (Nat.mul_assoc _ _ _)) _

end PolylogExtractors.JointCells

end

/-! ## Packing and unpacking field coordinates without leftovers -/

section

open Classical Finset

namespace PolylogExtractors.Matched
local notation "𝔽" => ZMod 2
open Tower
variable {q n m l j : ℕ}

variable {E : Type} [Field E] [Algebra 𝔽 E]

/-- Split a binary word into `q` blocks and decode each as a field element. -/
@[expose] def view (e : E ≃ₗ[𝔽] Word l) (q : ℕ) : Word (q*l) ≃ₗ[𝔽] (Fin q → E) where
  toFun x i := e.symm (Strip.unpack x i)
  invFun y := Strip.pack (fun i => e (y i))
  map_add' x y := by
    funext i
    change e.symm (Strip.unpack x i + Strip.unpack y i) = _
    exact map_add _ _ _
  map_smul' c x := by
    funext i
    change e.symm (c • Strip.unpack x i) = _
    exact map_smul _ _ _
  left_inv := by
    intro x
    simp only [LinearEquiv.apply_symm_apply]
    funext i
    change x (finProdFinEquiv (finProdFinEquiv.symm i)) = _
    rw [Equiv.apply_symm_apply]
  right_inv := by
    intro x
    simp only [Strip.read,LinearEquiv.symm_apply_apply]

theorem view_apply (e : E ≃ₗ[𝔽] Word l) (x : Word (q*l)) (i : Fin q) :
    view e q x i = e.symm (window l (i.val*l) x) := by
  change e.symm (Strip.unpack x i) = _
  rw [Strip.block,mul_comm l]

/-- Field dot product of the decoded blocks of two words. -/
@[expose] def pair (e : E ≃ₗ[𝔽] Word l) (x y : Word (q*l)) :=
  ∑ i, view e q x i * view e q y i

theorem pair_swap (e : E ≃ₗ[𝔽] Word l) (x y : Word (q*l)) : pair e x y = pair e y x :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem pair_add (e : E ≃ₗ[𝔽] Word l) (x y z : Word (q*l)) :
    pair e (x+y) z = pair e x z + pair e y z := by
  simp only [pair,map_add,Pi.add_apply,add_mul,sum_add_distrib]

end PolylogExtractors.Matched

end

/-! ## The sum of matched products and its polar form -/

section

open Classical Finset

namespace PolylogExtractors.Matched
local notation "𝔽" => ZMod 2
open Tower
variable {q n m l j : ℕ}

variable {E : Type} [Field E] [Algebra 𝔽 E] (e : E ≃ₗ[𝔽] Word l)

/-- Evaluate the quadratic form pairing the two components of a word pair. -/
@[expose] def form (X : WordPair (q*l)) := pair e X.1 X.2
/-- Polar form obtained by adding the two cross pairings. -/
@[expose] def polar (X Y : WordPair (q*l)) :=
  pair e X.1 Y.2 + pair e X.2 Y.1

theorem polar_add (X Y Z : WordPair (q*l)) :
    polar e (X+Y) Z = polar e X Z + polar e Y Z := by
  simp only [polar,Prod.fst_add,Prod.snd_add,pair_add]
  ac_rfl

theorem form_add (X Y : WordPair (q*l)) :
    form e (X+Y) = form e X + form e Y + polar e X Y := by
  simp only [form,polar,Prod.fst_add,Prod.snd_add,pair_add]
  rw [pair_swap e X.1,pair_swap e Y.1,pair_add,pair_add,
    pair_swap e X.2 X.1, pair_swap e Y.2 Y.1,pair_swap e Y.2 X.1]
  ac_rfl

end PolylogExtractors.Matched

end

/-! ## Two equal runs of whole field elements in a tail -/

section

open Classical Finset

namespace PolylogExtractors.Matched
local notation "𝔽" => ZMod 2
open Tower
variable {q n m l j : ℕ}
variable {E : Type} [Field E] [Algebra 𝔽 E]

/-- Read the first two consecutive `b`-bit blocks, padding missing bits with zeros. -/
@[expose] def ends (b : ℕ) (x : Word n) : WordPair b := (window b 0 x,window b b x)

theorem ends_add (b : ℕ) (x y : Word n) : ends b (x+y) = ends b x + ends b y := by
  simp only [ends,Window.add,Prod.mk_add_mk]

/-- Pair the first two blocks of `q` field elements in one word. -/
@[expose] def blocks (e : E ≃ₗ[𝔽] Word l) (q : ℕ) (x : Word n) :=
  form e (ends (q*l) x)

/-- Evaluate the polar form on the leading block pairs of two words. -/
@[expose] def against (e : E ≃ₗ[𝔽] Word l) (q : ℕ) (x : Word n) (y : Word m) :=
  polar e (ends (q*l) x) (ends (q*l) y)

end PolylogExtractors.Matched

end
