module

public import PEChangeCurveBudgetDye

public section
noncomputable section

open PolylogExtractors.Tail renaming cdf → trunc

/-! # Readiness at fixed positive load for sufficiently fine grids within the budget -/

section

open Classical Finset

namespace PolylogExtractors.ChangeCurve.Ticket
open Hybrid
variable {b : Ticket}

/-- Common threshold for group size and logarithmic width covering seed and test costs. -/
@[expose] def reserve (t J : ℕ) :=
  (4*t+8)*(t+1)+2 + 32*(t+1)^2 + 32*(Trial.firstFee t+1) +
  200*J + 100*J*(2*t+2)^4 + bill t J + 32*(Trial.secondFee t J+1)

theorem ready (valid : b.p.Valid) (fit : b.fits) (he : 1 ≤ b.e)
    (low : 1/(2:ℝ)^b.e ≤ b.p.ratio) (high : b.p.ratio ≤ (2:ℝ)^b.e)
    (log : reserve b.t b.J ≤ b.g) (wide : reserve b.t b.J*b.g^3 ≤ b.w) :
    b.Ready := by
  obtain ⟨hl,hu⟩ := case_window low high
  have hg : 1 ≤ b.g := by unfold reserve at log;omega
  have hw := (Nat.le_mul_of_pos_right _ (show 0 < b.g^3 from Nat.pow_pos hg)).trans wide
  have x : Room b :=
    ⟨valid,fit,he,hl,hu,by unfold reserve at hw;omega,by unfold reserve at hw;omega,
     by unfold reserve at log;omega,
     (Nat.mul_le_mul_right _ (show 200*b.J ≤ reserve b.t b.J by unfold reserve;omega)).trans wide⟩
  have hx : 100*b.J*(2*b.t+2)^4*b.g^3 ≤ b.w :=
    le_trans (Nat.mul_le_mul_right _ (by unfold reserve;omega)) wide
  exact ⟨valid,fit,he,x.data.2.2.2,x.left.1,x.wide,x.slack.1,x.hash.1,x.left.2,
    x.seed_bound.1,x.seed_bound.2,x.seed hx,x.dye,x.hash.2.1.trans x.ns.1,x.small.1,
    x.hash.2.2,x.charge,⟨x.rank.1,x.rank.2.1⟩,x.rank.2.2.1,
    x.colors (by unfold reserve at log;omega),x.masks (by unfold reserve at log;omega),
    x.rents.1,x.rents.2,x.rate⟩

theorem budget (J C t : ℕ) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ U : ℕ, ∀ (p : Case) (mode : Mode) (e : ℕ), p.Valid → p.t = t → p.ratio = Λ →
      U ≤ e → (Ticket.mk p mode J C e).fits → (Ticket.mk p mode J C e).Ready := by
  obtain ⟨L,l⟩ := window hΛ
  obtain ⟨G,g⟩ := logarithmic (reserve t J)
  refine ⟨L+G+1,?_⟩
  intro p mode e hp ht hv he fit
  let b := Ticket.mk p mode J C e
  obtain ⟨lo,hi⟩ := l e (by omega)
  obtain ⟨lg,wd⟩ := g b (show G ≤ e by omega)
  rw [← hv] at lo hi
  rw [← ht] at lg wd
  exact ready hp fit (show 1 ≤ e by omega) lo hi lg wd

end PolylogExtractors.ChangeCurve.Ticket

end

/-! ## Selecting the finest affordable grid by bounded counting -/

section

open Classical Finset

namespace PolylogExtractors.ChangeCurve.Case
open Ticket
variable {p : Case} {e d C t : ℕ}

/-- Count feasible positive exponents through `p.P` to select the finest affordable grid. -/
@[expose] def select (p : Case) (C : ℕ) : ℕ :=
  ∑ i ∈ Finset.range p.P, if (Ticket.mk p .pair 1 C (i+1)).fits then 1 else 0

theorem less_exp (h : e ≤ d) (hd : (Ticket.mk p .pair 1 C d).fits) :
    (Ticket.mk p .pair 1 C e).fits := by
  have hw : (Ticket.mk p .pair 1 C e).w ≤ (Ticket.mk p .pair 1 C d).w :=
    Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 2) h) _
  exact ⟨hw.trans hd.1,(Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hw 17))).trans hd.2⟩

theorem at_pick (he : e ≤ p.P) (h : (Ticket.mk p .pair 1 C e).fits) :
    e ≤ p.select C ∧ (Ticket.mk p .pair 1 C (p.select C)).fits := by
  let f := fun i => (Ticket.mk p .pair 1 C (i+1)).fits
  let S := (range p.P).filter f
  have hf : p.select C = S.card := by
    unfold select S f
    simp only [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hf]
  constructor
  · have hs : range e ⊆ S := by
      intro i hi
      have hi' := mem_range.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (hi'.trans_le he), less_exp hi' h⟩
    exact (card_range e).symm.le.trans (card_le_card hs)
  · by_cases hs : S.Nonempty
    · let j := S.max' hs
      have hm : S ⊆ range (j+1) :=
        fun i hi => mem_range.mpr (Nat.lt_succ_of_le (S.le_max' i hi))
      have hi := mem_filter.mp (S.max'_mem hs)
      exact less_exp ((card_le_card hm).trans (card_range _).le) hi.2
    rw [not_nonempty_iff_eq_empty.mp hs, card_empty]
    exact less_exp (Nat.zero_le _) h

end PolylogExtractors.ChangeCurve.Case

end

/-! ## Poisson expectations for arbitrary image fractions -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve

open Majorant
variable {θ z a b μ ν Λ H : ℝ} {t : ℕ}

theorem deficit_zero (θ : ℝ) : deficit θ 0 = 0 := zero_mul _

theorem deficit_mean (θ : ℝ) (h : 0 ≤ z) :
    Mean z (fun i => pos (θ*z-i)) (deficit θ z) := by
  rcases h.eq_or_lt with h|h
  · subst z
    exact (Mean.const 0 0).cong (fun i => by simp [pos]) (deficit_zero _).symm
  have each (i : ℕ) : z*pos (θ-i/z) = pos (θ*z-i) := by
    rw [pos,pos,mul_max_of_nonneg _ _ h.le,mul_zero,mul_sub,mul_div_cancel₀ _ h.ne',mul_comm z]
  unfold Mean deficit excess
  rw [add_sub_cancel_left,mul_sum]
  simp only [← mul_assoc,each]
  apply hasSum_sum_of_ne_finset_zero
  intro i hi
  rw [mem_range,not_lt] at hi
  have u : θ*z < i := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hi)
  rw [pos,max_eq_right (sub_nonpos.mpr u.le),zero_mul]

theorem deficit_nn (θ : ℝ) (h : 0 ≤ z) : 0 ≤ deficit θ z :=
  (Mean.const z 0).mono (deficit_mean θ h) h (fun _ => le_max_right _ _)

theorem deficit_le (hθ : 0 ≤ θ) (h : 0 ≤ z) : deficit θ z ≤ θ*z :=
  (deficit_mean θ h).mono (Mean.const z (θ*z)) h
    (fun i => max_le (sub_le_self _ (Nat.cast_nonneg i)) (mul_nonneg hθ h))

theorem deficit_mono (h : 0 ≤ z) (e : a ≤ b) : deficit a z ≤ deficit b z :=
  (deficit_mean a h).mono (deficit_mean b h) h
    (fun _ => max_le_max (sub_le_sub_right (mul_le_mul_of_nonneg_right e h) _) le_rfl)

theorem deficit_ratio (h : 0 < θ) (x : 0 < a) (y : a ≤ b) :
    deficit θ b / b ≤ deficit θ a / a := by
  rw [deficit,deficit,mul_div_cancel_left₀ _ (x.trans_le y).ne',mul_div_cancel_left₀ _ x.ne']
  exact sub_le_sub (Tail.second_anti h x y) le_rfl

end PolylogExtractors.ChangeCurve

end

/-! ## Truncated Poisson mass and a first-moment bound -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Mesh

open Majorant
variable {E i j m r k : ℕ} {θ z a b : ℝ}

theorem mass_cap (k : ℕ) (h : 0 ≤ z) :
    0 ≤ trunc k z ∧ trunc k z ≤ 1 ∧ k*(1-trunc k z) ≤ z := by
  have l : Mean z (fun i => if i ≤ k then 1 else 0) (trunc k z) := by
    unfold Mean trunc
    rw [show (∑ i ∈ range (k+1), pois z i) =
      ∑ i ∈ range (k+1), (if i ≤ k then (1:ℝ) else 0)*pois z i by
        exact sum_congr rfl (fun a b => by
          rw [ite_eq_left (Nat.le_of_lt_succ (mem_range.mp b)),one_mul])]
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    rw [mem_range,not_lt] at hi
    simp [show ¬i ≤ k by omega]
  refine ⟨sum_nonneg fun _ _ => Poisson.mass_nonneg h _,Tail.cdf_le h _,?_⟩
  have b := (Mean.const z (k:ℝ)).mono (((Mean.falling z 1).add (l.scale k))) h
  rw [pow_one] at b
  have g : (k:ℝ) ≤ z + k*trunc k z := by
    apply b
    intro t
    simp only [Nat.descFactorial_one]
    split
    · simp
    next e =>
      rw [mul_zero,add_zero]
      exact_mod_cast le_of_not_ge e
  linarith only [g]

theorem mesh_tail (e : 1 ≤ E) (h : 0 ≤ z) (q : z ≤ (E:ℝ)^2) :
    z*(1-trunc (E^6) z) ≤ 1/(E:ℝ) := by
  have a : (1:ℝ) ≤ E := by exact_mod_cast e
  have t := (mass_cap (E^6) h).2.2
  rw [Nat.cast_pow] at t
  have l : 0 < (E:ℝ) := by linarith
  apply le_of_mul_le_mul_left _ (pow_pos l 6)
  calc
    _ = z * ((E:ℝ)^6*(1-trunc (E^6) z)) := by ring
    _ ≤ z*z := mul_le_mul_of_nonneg_left t h
    _ ≤ (E:ℝ)^2*E^2 := mul_self_le_mul_self h q
    _ ≤ (E:ℝ)^6*(1/E) := by
      rw [← pow_add,mul_one_div,le_div_iff₀ l,← pow_succ]
      exact pow_le_pow_right₀ a (by decide)

theorem mass_formula (q : θ*z ≤ k) (h : 0 ≤ z) :
    deficit θ z = ∑ i ∈ range (k+1), pos (θ*z-i)*pois z i := by
  apply HasSum.unique (deficit_mean θ h)
  apply hasSum_sum_of_ne_finset_zero
  intro i hi
  rw [mem_range,not_lt] at hi
  have w : θ*z ≤ i := q.trans (by exact_mod_cast Nat.le_of_succ_le hi)
  simp [pos,max_eq_right (sub_nonpos.mpr w)]

end PolylogExtractors.ChangeCurve.Mesh

end

/-! ## Integer weights for exact comparisons on a rational grid -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Mesh

open Majorant
variable {E i j m r k : ℕ} {θ z a b : ℝ}

/-- Integer weight proportional to Poisson mass at `k ≤ E^6` with mean `r/E`. -/
@[expose] def packets (E r k : ℕ) :=
  ((E^6).factorial/k.factorial) * (E^(E^6-k) * r^k)

/-- Sum of the integer Poisson weights through count `E^6`. -/
@[expose] def normalizer (E r : ℕ) := ∑ k ∈ range (E^6+1), packets E r k

/-- Integer weighted shortfall below `i*r/E²` after clearing the factor `E²`. -/
@[expose] def numerator (E i r : ℕ) :=
  ∑ k ∈ range (E^6+1), (i*r - E^2*k)*packets E r k

/-- Factor converting integer weights through `E^6` to Poisson probabilities. -/
@[expose] def unitFee (E r : ℕ) : ℝ :=
  Real.exp (-(r/(E:ℝ)))/((E^6).factorial * (E:ℝ)^(E^6))

theorem unit_pos (p : 1 ≤ E) (r : ℕ) : 0 < unitFee E r := by
  unfold unitFee
  have := Nat.factorial_pos (E^6)
  have u : 0 < E := p
  positivity

theorem scaled (p : 1 ≤ E) (r : ℕ) (t : k ≤ E^6) :
    pois (r/E:ℝ) k = unitFee E r * packets E r k := by
  have v : 0 < E := p
  have a := Nat.factorial_pos (E^6)
  have c := Nat.factorial_pos k
  rw [pois,unitFee,packets,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    Nat.cast_div (Nat.factorial_dvd_factorial t) (by positivity),div_pow,
    pow_sub₀ _ (by positivity : (E:ℝ) ≠ 0) t]
  field_simp

theorem scale_mass (p : 1 ≤ E) (r : ℕ) :
    trunc (E^6) (r/E:ℝ) = unitFee E r * normalizer E r := by
  rw [trunc,normalizer,Nat.cast_sum,mul_sum]
  exact sum_congr rfl fun k h => scaled p r (Nat.le_of_lt_succ (mem_range.mp h))

theorem short_packet (p : 1 ≤ E) (i r k : ℕ) :
    pos (i/(E:ℝ)*(r/E)-k) = ((i*r-E^2*k:ℕ):ℝ)/E^2 := by
  have d : 0 < E := p
  rw [show (i/(E:ℝ)*(r/E)-k) = (i*(r:ℝ)-E^2*k)/E^2 by field_simp]
  rcases le_total (E^2*k) (i*r) with h|h
  · rw [Nat.cast_sub h,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,pos]
    exact max_eq_left (div_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) (by positivity))
  rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div,pos]
  exact max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
    (by exact_mod_cast h)) (by positivity))

end PolylogExtractors.ChangeCurve.Mesh

end

/-! ## Testing a proposed supporting line using integers -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Mesh

open Majorant
variable {E i j m r k : ℕ} {θ z a b : ℝ}

/-- Integer test of the proposed affine bound against the truncated law at mean `r/E`. -/
@[expose] def accepts (E i j m r : ℕ) :=
  numerator E i r ≤ (E*m+j*r)*normalizer E r

theorem grid_range (p : 1 ≤ E) (q : i ≤ E) (h : r ≤ E^3) :
    (i/(E:ℝ))*(r/E) ≤ E^2 ∧ (r/(E:ℝ)) ≤ E^2 := by
  have a : (0:ℝ) < E := by exact_mod_cast p
  have c : (r/(E:ℝ)) ≤ E^2 := by
    rw [div_le_iff₀ a,← pow_succ]
    exact_mod_cast h
  exact ⟨(mul_le_of_le_one_left (by positivity)
    ((div_le_one a).mpr (by exact_mod_cast q))).trans c,c⟩

theorem grid_le (p : 1 ≤ E) (q : i ≤ E) (h : r ≤ E^3) :
    (i/(E:ℝ))*(r/E) ≤ (↑(E^6 : ℕ):ℝ) := by
  rw [Nat.cast_pow]
  exact (grid_range p q h).1.trans (pow_le_pow_right₀ (by exact_mod_cast p) (by decide))

theorem numerator_formula (p : 1 ≤ E) (q : i ≤ E) (h : r ≤ E^3) :
    deficit (i/E) (r/E) = (unitFee E r / E^2)*numerator E i r := by
  have e : (0:ℝ) < E := by exact_mod_cast p
  rw [mass_formula (grid_le p q h) (by positivity),numerator,Nat.cast_sum,mul_sum]
  refine sum_congr rfl fun k b => ?_
  rw [short_packet p,scaled p r (Nat.le_of_lt_succ (mem_range.mp b)),Nat.cast_mul]
  ring

theorem accepts_iff (p : 1 ≤ E) (q : i ≤ E) (h : r ≤ E^3) :
    accepts E i j m r ↔
      deficit (i/E) (r/E) ≤ (m/(E:ℝ) + j/E*(r/E))*trunc (E^6) (r/E) := by
  rw [numerator_formula p q h,scale_mass p r,
    show ((m:ℝ)/E + j/E*(r/E))*(unitFee E r*normalizer E r) =
      unitFee E r/E^2 * ((E*m+j*r:ℕ)*normalizer E r:ℕ) by
        push_cast
        have b : (0:ℝ) < E := by exact_mod_cast p
        field_simp,
    mul_le_mul_iff_right₀ (div_pos (unit_pos p r) (by have : 0 < E := p; positivity))]
  unfold accepts
  exact_mod_cast Iff.rfl

end PolylogExtractors.ChangeCurve.Mesh

end

/-! ## Counting failed intercepts gives the first successful one -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Mesh

open Majorant
variable {E i j m r k : ℕ} {θ z a b : ℝ}

/-- The proposed intercept and slope pass every grid test through mean `E²`. -/
@[expose] def good (E i j m : ℕ) :=
  ∀ r < E^3+1, accepts E i j m r

/-- Count failed intercept indices below `E³` to find the first passing index. -/
@[expose] def height (E i j : ℕ) :=
  ∑ m ∈ range (E^3), if good E i j m then 0 else 1

theorem monotone {n : ℕ} (h : good E i j m) (l : m ≤ n) : good E i j n := by
  intro r hr
  exact (h r hr).trans (Nat.mul_le_mul_right _
    (Nat.add_le_add_right (Nat.mul_le_mul_left E l) _))

theorem height_eq (E i j : ℕ) :
    height E i j = ((range (E^3)).filter fun m => ¬good E i j m).card := by
  rw [height,← Nat.cast_id ((range (E^3)).filter fun m => ¬good E i j m).card,← sum_boole]
  exact sum_congr rfl fun a _ => by by_cases g : good E i j a <;> simp [g]

theorem height_le (q : good E i j m) : height E i j ≤ m := by
  rw [height_eq]
  refine (card_le_card (t:=range m) ?_).trans (card_range _).le
  intro k h
  exact mem_range.mpr (lt_of_not_ge fun b => (mem_filter.mp h).2 (monotone q b))

theorem top (p : i ≤ E) (j : ℕ) : good E i j (E^3) := by
  intro r h
  have u := Nat.mul_le_mul p (Nat.le_of_lt_succ h)
  rw [accepts,numerator,normalizer,mul_sum]
  exact sum_le_sum fun k _ => Nat.mul_le_mul_right _
    ((Nat.sub_le _ _).trans (u.trans (Nat.le_add_right _ _)))

theorem height_good (q : i ≤ E) (j : ℕ) : good E i j (height E i j) := by
  have l := height_le (top q j)
  rcases l.eq_or_lt with e|e
  · rw [e]
    exact top q _
  by_contra b
  have t : range (height E i j+1) ⊆ (range (E^3)).filter fun m => ¬good E i j m := by
    intro k u
    have l := Nat.le_of_lt_succ (mem_range.mp u)
    exact mem_filter.mpr ⟨mem_range.mpr (l.trans_lt e),fun g => b (monotone g l)⟩
  have s := card_le_card t
  rw [card_range,← height_eq] at s
  omega

end PolylogExtractors.ChangeCurve.Mesh

end
