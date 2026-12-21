module

public import PEJointChangesScale

public section
noncomputable section

/-! # The sizes of the two allowed alphabets -/

section

open Classical Finset
namespace PolylogExtractors.JointChanges.Plan

variable {v : Plan}

theorem share_keep (v : Plan) : (v.keep:ℝ) = v.share true * 2^v.d := by
  simp only [share,ite_true,div_mul_cancel₀ _ (by positivity : (2:ℝ)^v.d ≠ 0)]

namespace Setup

theorem kept_half (h : v.Setup) : 2^v.d + 2 ≤ 2*v.keep := by
  have b := h.accuracy
  have d := h.ordered.2.1
  have p := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show v.d-v.b+1 ≤ v.d by omega)
  rw [pow_succ] at p
  have r := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 1 ≤ v.d by omega)
  have g (D E j : ℕ) (a : E*2 ≤ D) (b : 2 ≤ D) :
      D+2 ≤ 2*(D-(E-(j+1))) := by omega
  exact g _ _ _ p r

theorem keep_bounds (h : v.Setup) : 0 < v.keep ∧ v.keep ≤ 2^v.d := by
  have k := h.kept_half
  have r : 2 ≤ 2*v.keep := (Nat.le_add_left _ _).trans k
  exact ⟨by omega,Nat.sub_le _ _⟩

theorem half_keep (h : v.Setup) : 1/2 + 1/2^v.d ≤ v.share true := by
  have k : (2:ℝ)^v.d + 2 ≤ 2*(v.keep:ℝ) := by exact_mod_cast h.kept_half
  rw [v.share_keep] at k
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (2:ℝ)^v.d)).mp
  rw [add_mul,div_mul_cancel₀ _ (by positivity)]
  linarith

theorem share_bounds (h : v.Setup) (a : Bool) : 1/2 ≤ v.share a ∧ v.share a ≤ 1 := by
  cases a
  · norm_num [share]
  refine ⟨le_trans (le_add_of_nonneg_right (by positivity)) h.half_keep,?_⟩
  simp only [share,ite_true,div_le_one (by positivity : 0 < (2:ℝ)^v.d)]
  exact_mod_cast h.keep_bounds.2
theorem extra_short (h : v.Setup) (y : Word v.e) (x : Word v.d) :
    v.parse true y = x ↔ number y % v.keep = number x := by
  have f := (Nat.mod_lt (number y) h.keep_bounds.1).trans_le h.keep_bounds.2
  change ListCase.unpack v.d (number y % v.keep) = x ↔ _
  rw [ListCase.unpack_iff,Nat.mod_eq_of_lt f]

end Setup

end PolylogExtractors.JointChanges.Plan

end

/-! ## Resetting the low bit of a uniform name -/

section

open Classical Finset
namespace PolylogExtractors.JointChanges.Plan

variable {d : ℕ}

open ListCase

theorem mark_unit (s : Word d) : |mark s| = 1 := by
  unfold mark
  split <;> norm_num

theorem reset_value (s : Word d) : number (reset s) = number s - number s % 2 := by
  rw [reset,unpack_value,Nat.mod_eq_of_lt ((Nat.sub_le _ _).trans_lt (Place.number_bound s))]

theorem single (s : Word d) :
    (avg fun x => if x = s then (1:ℝ) else 0) = 1/2^d := by
  simp [avg]

theorem reset_prob (n : 1 ≤ d) (s : Word d) :
    (avg fun x => if reset x = s then (1:ℝ) else 0) = (1+mark s)/2^d := by
  by_cases a : number s % 2 = 0
  · have bd : 2^d % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega))
    have lt := Place.number_bound s
    let y := unpack d (number s+1)
    have u : number y = number s+1 :=
      (unpack_value _ _).trans (Nat.mod_eq_of_lt (by omega))
    have e (x : Word d) : (if reset x = s then (1:ℝ) else 0) =
        (if x = s then 1 else 0)+(if x = y then 1 else 0) := by
      simp only [← Place.inj.eq_iff,reset_value,u]
      split_ifs <;> norm_num <;> omega
    simp only [e,Avg.add,single,mark,a,ite_true,add_div]
  have e (x : Word d) : reset x ≠ s := by
    rw [ne_eq,← Place.inj.eq_iff,reset_value]
    omega
  simp [e,mark,a,Avg.czero]

theorem reset_rate {j : ℕ} (hj : j ≤ d) :
    (avg fun x : Word d => if number x % 2^j = 0 then (1:ℝ) else 0) = 1/2^j := by
  rw [avg,sum_boole,TV.card_real]
  change ((residues d (2^j) 0).card:ℝ) / 2^d = _
  rw [residue_bits (by positivity) hj,Nat.cast_pow,Nat.cast_ofNat,
    div_eq_div_iff (by positivity) (by positivity),← pow_add,Nat.sub_add_cancel hj,one_mul]

end PolylogExtractors.JointChanges.Plan

end

/-! ## Exact probability under the tilted parser -/

section

open Classical Finset
namespace PolylogExtractors.JointChanges.Plan

variable {v : Plan}

open ListCase

theorem ordinary (x y : Word v.d) : v.parse false (Fin.append x y) =
    if v.exactLength ∧ number y % 2^(10*v.B) = 0 then reset x else x := by
  have e : unpack v.d (number (Fin.append x y)) = x := by
    rw [unpack_iff,Strip.concat,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (Place.number_bound x)]
  change (if v.exactLength ∧ number (Fin.append x y) / 2^v.d % 2^(10*v.B) = 0
      then reset (unpack v.d (number (Fin.append x y))) else
      unpack v.d (number (Fin.append x y))) = _
  rw [e,Strip.concat,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (Place.number_bound x),zero_add]

theorem Setup.ordinary_prob (h : v.Setup) (s : Word v.d) :
    (avg fun z => if v.parse false z = s then (1:ℝ) else 0) =
      (1+v.τ false*mark s)/2^v.d := by
  have a := h.ordered
  let f := fun z => if v.parse false z = s then (1:ℝ) else 0
  have e := Avg.reindex (Fin.appendEquiv v.d v.d) f
  rw [Avg.product,Avg.interchange] at e
  change avg f = _
  refine e.symm.trans ?_
  change (avg fun y => avg fun x => if v.parse false (Fin.append x y) = s then (1:ℝ) else 0) = _
  by_cases b : v.exactLength
  · let g := fun y : Word v.d => if number y % 2^(10*v.B) = 0 then (1:ℝ) else 0
    have r (y : Word v.d) :
        (avg fun x => if v.parse false (Fin.append x y) = s then (1:ℝ) else 0) =
        (1+g y*mark s)/2^v.d := by
      by_cases t : number y % 2^(10*v.B) = 0
      · simpa only [ordinary,b,true_and,t,ite_true,g,one_mul] using
          (reset_prob (show 1 ≤ v.d by omega) s)
      simp only [ordinary,b,true_and,ite_eq_right t,g,zero_mul,add_zero,single]
    simp only [r,Avg.div,Avg.add,Avg.const,Avg.mulc,τ,b,and_self,ite_true]
    rw [show avg g = 1/2^(10*v.B) from reset_rate (by omega)]
  simp [ordinary,b,single,Avg.const,τ]

end PolylogExtractors.JointChanges.Plan

end

/-! ## Every allowed seed name occurs -/

section

open Classical Finset
namespace PolylogExtractors.JointChanges.Plan

variable {v : Plan}

open ListCase

theorem mark_avg {d : ℕ} (h : 1 ≤ d) : avg (mark (d := d)) = 0 := by
  have g (s : Word d) : mark s = 2*(if number s % 2^1 = 0 then (1:ℝ) else 0) - 1 := by
    rw [mark,pow_one]
    split <;> norm_num
  simp only [show mark (d := d) = _ from funext g,Avg.sub,Avg.cmul,Avg.const,reset_rate h]
  norm_num

theorem Setup.mem (h : v.Setup) (a : Bool) (s : Word v.d) :
    s ∈ Set.range (v.parse a) ↔ number s < v.slots a := by
  have u := h.ordered
  cases a
  · refine iff_of_true ?_ (Place.number_bound s)
    let y := unpack v.d 1
    refine ⟨Fin.append s y,?_⟩
    have g : 1 < 2^(10*v.B) := one_lt_pow₀ (by decide) (by have := v.basic; omega)
    have l : 1 < 2^v.d := one_lt_pow₀ (by decide) (by omega)
    rw [ordinary,show number y = 1 from (unpack_value _ _).trans (Nat.mod_eq_of_lt l),
      Nat.mod_eq_of_lt g,ite_eq_right (by omega)]
  constructor
  · rintro ⟨y,rfl⟩
    exact ((h.extra_short _ _).mp rfl).symm.trans_lt (Nat.mod_lt _ h.keep_bounds.1)
  intro l
  change number s < v.keep at l
  refine ⟨unpack v.e (number s),(h.extra_short _ _).mpr ?_⟩
  have f := (Place.number_bound s).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) u.2.2.1)
  rw [unpack_value,Nat.mod_eq_of_lt f,Nat.mod_eq_of_lt l]

end PolylogExtractors.JointChanges.Plan

end

/-! ## Encoding an allowed name and the trailing hash -/

section

open Classical Finset
namespace PolylogExtractors.JointChanges.Plan

open ListCase
variable {p : Plan} {a : Bool} {l : ℕ}

@[expose] def pack (s : Word p.d) (w : Word (l-p.d)) : Word l :=
  unpack l (number s + 2^p.d*number w)

theorem packed (g : p.d ≤ l) (s : Word p.d) (w : Word (l-p.d)) :
    number (pack (p := p) (l := l) s w) = number s + 2^p.d*number w := by
  rw [pack,unpack_value]
  apply Nat.mod_eq_of_lt
  have a : number w + 1 ≤ 2^(l-p.d) := Place.number_bound _
  have b := Nat.mul_le_mul_left (2^p.d) a
  rw [Nat.mul_succ,← pow_add,Nat.add_sub_of_le g] at b
  have := Place.number_bound s
  omega

theorem low_bits (g : p.d ≤ l) (s : Word p.d) (w : Word (l-p.d)) :
    number (pack (p := p) (l := l) s w) % 2^p.d = number s := by
  rw [packed g,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (Place.number_bound s)]

theorem Setup.allowed (h : p.Setup) (g : p.d ≤ l) (a : Bool) (x : Word l) :
    p.legal a (number x) ↔
      ∃ s ∈ Set.range (p.parse a), ∃ w, pack (p := p) s w = x := by
  constructor
  · intro t
    let s := unpack p.d (number x)
    let w := unpack (l-p.d) (number x / 2^p.d)
    have b : number x / 2^p.d < 2^(l-p.d) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_add,Nat.sub_add_cancel g]
      exact Place.number_bound _
    refine ⟨s,(h.mem _ s).mpr ?_,w,Place.inj ?_⟩
    · rw [show number s = _ from unpack_value p.d (number x)]
      exact t
    rw [packed g]
    unfold s w
    rw [unpack_value,unpack_value,Nat.mod_eq_of_lt b]
    exact Nat.mod_add_div _ _
  rintro ⟨s,t,w,rfl⟩
  rw [legal,low_bits g]
  exact (h.mem _ _).mp t

end PolylogExtractors.JointChanges.Plan

end
