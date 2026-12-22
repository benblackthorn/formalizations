module

public import PEChangeCurveLineSearch

public section
noncomputable section

open PolylogExtractors.Tail renaming cdf → trunc

/-! # Any valid real supporting line supplies a nearby integer test -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Mesh

open Majorant
variable {E i j m r k : ℕ} {θ z a b : ℝ}

theorem normalized (p : 1 ≤ E) (q : i ≤ E) (h : r ≤ E^3) :
    deficit (i/E) (r/E) ≤ (r/(E:ℝ))*trunc (E^6) (r/E) := by
  have e : (0:ℝ) < E := by exact_mod_cast p
  have u : 0 ≤ (r:ℝ)/E := by positivity
  have d := mul_le_of_le_one_left u ((div_le_one e).mpr (by exact_mod_cast q :
    (i:ℝ) ≤ E))
  rw [mass_formula (grid_le p q h) u,trunc,mul_sum]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
    (max_le ((sub_le_self _ (Nat.cast_nonneg k)).trans d) u) (Poisson.mass_nonneg u _)

theorem nearby (p : 1 ≤ E) (q : i ≤ E) (h : r ≤ E^3) {V : ℝ}
    (e : deficit (i/E) (r/E) ≤ V) :
    deficit (i/E) (r/E) ≤ (V + 1/E)*trunc (E^6) (r/E) := by
  have z : 0 ≤ r/(E:ℝ) := by positivity
  obtain ⟨u,l,_⟩ := mass_cap (E^6) z
  have s := mesh_tail p z (grid_range p q h).2
  have g := (mul_le_mul_of_nonneg_right (normalized p q h) (sub_nonneg.mpr l)).trans
    (by rw [mul_right_comm])
  linarith only [g,mul_le_mul_of_nonneg_right e u,mul_le_mul_of_nonneg_right s u]

theorem fit (p : 1 ≤ E) (q : i ≤ E)
    (line : ∀ x : ℝ, 0 ≤ x → deficit (i/E) x ≤ a + b*x)
    (u : a + 1/E ≤ (m:ℝ)/E) (v : b ≤ (j:ℝ)/E) : good E i j m := by
  intro r h
  have c := Nat.le_of_lt_succ h
  have w : 0 ≤ r/(E:ℝ) := by positivity
  rw [accepts_iff p q c]
  apply (nearby p q c (line _ w)).trans
  apply mul_le_mul_of_nonneg_right _ (mass_cap _ w).1
  linarith only [u,mul_le_mul_of_nonneg_right v w]

end PolylogExtractors.ChangeCurve.Mesh

end

/-! ## The square-root cap on the Poisson shortfall -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve

open Majorant
variable {θ z a b μ ν Λ H : ℝ} {t : ℕ}

theorem deficit_linear (y : θ ≤ 1) (h : 0 ≤ z) (p : 0 ≤ H) :
    4*H*deficit θ z ≤ z+H^2 := by
  have c := ((Mean.falling z 1).scale (-2*H)).add (Mean.const z (2*H*z+H^2))
  have d := (square z).add c
  have e := ((deficit_mean θ h).scale (4*H)).mono d h
  rw [pow_one] at e
  refine le_trans (e ?_) (le_of_eq (by ring))
  intro i
  simp only [Nat.descFactorial_one]
  unfold pos
  rcases le_total 0 (θ*z-i) with k|k
  · rw [max_eq_left k]
    have f := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h y) p
    linarith only [f,sq_nonneg ((i:ℝ)-z+H)]
  rw [max_eq_right k]
  linarith only [sq_nonneg ((i:ℝ)-z-H)]

theorem deficit_large (y : θ ≤ 1) (h : 0 ≤ z) (p : 0 < H) :
    deficit θ z ≤ z/H+H := by
  apply le_of_mul_le_mul_right _ p
  rw [add_mul,div_mul_cancel₀ _ p.ne']
  linarith only [deficit_linear y h p.le,h,sq_nonneg H]

end PolylogExtractors.ChangeCurve

end

/-! ## Extending the integer test to every nonnegative mean -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Mesh

open Majorant
variable {E i j m r k : ℕ} {θ z a b : ℝ}

/-- Raise the least successful grid intercept by one mesh step to cover intermediate means. -/
@[expose] def intercept (E i j : ℕ) : ℝ := (height E i j+1:ℝ)/E
/-- Increase the grid slope by `1/E` to cover means beyond the grid. -/
@[expose] def gradient (E j : ℕ) : ℝ := (j+1:ℝ)/E

theorem ordinate (p : 1 ≤ E) (q : i ≤ E) (h : r ≤ E^3) (j : ℕ) :
    deficit (i/E) (r/E) ≤ (height E i j:ℝ)/E + j/E * (r/(E:ℝ)) := by
  have e := (accepts_iff p q h).mp (height_good q j r (Nat.lt_succ_of_le h))
  exact e.trans (mul_le_of_le_one_right (by positivity)
    (mass_cap (E^6) (by positivity : 0 ≤ (r:ℝ)/E)).2.1)

theorem rise (p : 0 < θ) (q : θ ≤ 1) (s : 0 ≤ a) (u : a ≤ b) :
    deficit θ b ≤ deficit θ a + (b-a) := by
  rcases s.eq_or_lt with e|e
  · rw [← e,deficit_zero,zero_add,sub_zero]
    exact (deficit_le p.le (s.trans u)).trans (mul_le_of_le_one_left (s.trans u) q)
  have c := (div_le_div_iff₀ (e.trans_le u) e).mp (deficit_ratio p e u)
  have h := (deficit_le p.le s).trans (mul_le_of_le_one_left s q)
  apply le_of_mul_le_mul_right _ e
  linarith only [c,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr u)]

theorem extends_line (p : 1 ≤ E) (l : 1 ≤ i) (q : i ≤ E) (j : ℕ) (u : 0 ≤ z) :
    deficit (i/E) z ≤ intercept E i j + gradient E j*z := by
  have e : (0:ℝ) < E := by exact_mod_cast p
  have s : (0:ℝ) < i := by exact_mod_cast l
  have b : (i:ℝ)/E ≤ 1 := (div_le_one e).mpr (by exact_mod_cast q)
  rcases le_total z ((E:ℝ)^2) with g|g
  · let m := ⌊z*(E:ℝ)⌋₊
    have t : m ≤ E^3 := by
      have x := (Nat.floor_le (mul_nonneg u e.le)).trans (mul_le_mul_of_nonneg_right g e.le)
      rw [← pow_succ] at x
      exact_mod_cast x
    have a : (m:ℝ)/E ≤ z := (div_le_iff₀ e).mpr (Nat.floor_le (by positivity))
    have x := rise (div_pos s e) b (by positivity) a
    have h : z ≤ (m:ℝ)/E + 1/E := by
      rw [← add_div,le_div_iff₀ e]
      exact (Nat.lt_floor_add_one _).le
    have d : (j:ℝ)/E*(m/E) ≤ ((j+1:ℝ)/E)*z :=
      mul_le_mul (div_le_div_of_nonneg_right (by linarith) e.le) a (by positivity) (by positivity)
    rw [intercept,gradient,add_div]
    linarith only [d,h,x,ordinate p q t j]
  have a : deficit (i/E) z ≤ 1/(E:ℝ)*z := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ e]
    linarith only [deficit_linear b u e.le,g,u]
  exact a.trans ((mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by simp : (1:ℝ) ≤ j+1) e.le) u).trans
    (le_add_of_nonneg_left (by unfold intercept; positivity)))

end PolylogExtractors.ChangeCurve.Mesh

end

/-! ## An integer scan for the least score -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Mesh

open Majorant
variable {E i j m r k : ℕ} {θ z a b : ℝ}

/-- Largest index minimizing `f` from zero through the supplied bound. -/
@[expose] def scan (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => let j := scan f n
           if f (n+1) ≤ f j then n+1 else j

theorem scan_le (f : ℕ → ℕ) (n : ℕ) : scan f n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n h => rw [scan]; dsimp; split <;> omega

theorem best (f : ℕ → ℕ) (n : ℕ) (h : i ≤ n) : f (scan f n) ≤ f i := by
  induction n with
  | zero => rw [show i = 0 by omega,scan]
  | succ n ih =>
    rw [scan]
    dsimp
    split
    · next u =>
      rcases h.eq_or_lt with e|e
      · rw [e]
      exact u.trans (ih (by omega))
    next u =>
      rcases h.eq_or_lt with e|e
      · rw [e]
        exact le_of_not_ge u
      exact ih (by omega)

/-- Last zero-based index of the grid of alphabet fractions and slopes. -/
@[expose] def columns (E : ℕ) := E*(E+1)-1
/-- Decode the numerator of the alphabet fraction, with values from one through `E`. -/
@[expose] def index (E r : ℕ) := r%E+1
/-- Decode the zero-based slope index from a grid position. -/
@[expose] def tilt (E r : ℕ) := r/E

theorem limits (p : 1 ≤ E) (h : r ≤ columns E) :
    1 ≤ index E r ∧ index E r ≤ E ∧ tilt E r ≤ E := by
  have a := Nat.mod_lt r p
  unfold index tilt
  unfold columns at h
  have s := Nat.mul_le_mul p (by omega : 1 ≤ E+1)
  refine ⟨by omega, by omega, ?_⟩
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul p,mul_comm,Nat.succ_eq_add_one]
  omega

theorem address (p : 1 ≤ E) (l : 1 ≤ i) (q : i ≤ E) (t : j ≤ E) :
    ∃ r ≤ columns E, index E r = i ∧ tilt E r = j := by
  let r := i-1+E*j
  have g : i-1 < E := by omega
  refine ⟨r,?_,?_,?_⟩
  · have a := Nat.mul_le_mul_left E t
    unfold columns r
    rw [mul_add,mul_one]
    omega
  · unfold index r
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt g]
    omega
  rw [tilt]
  dsimp [r]
  rw [Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt g,zero_add]

end PolylogExtractors.ChangeCurve.Mesh

end

/-! ## A common denominator for every line score -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Mesh

open Majorant
variable {E i j m r k : ℕ} {θ z a b : ℝ}

variable (p : Case)

/-- Integer numerator of the affine objective after clearing a common denominator. -/
@[expose] def score (E i j : ℕ) :=
  (E-i+(j+1))*2^p.k*E^(p.t+1) +
    (height E i j+1)*2^p.obs*(2^p.l)^(p.t+1)*i^(p.t+1)

/-- Missing alphabet fraction plus the affine deficit bound normalized by the effective mean. -/
@[expose] def value (θ a b : ℝ) := 1-θ+b + a*θ^(p.t+1)/p.ratio
/-- Score the fraction and slope encoded by one grid position. -/
@[expose] def scoreAt (E r : ℕ) := score p E (index E r) (tilt E r)
/-- Last grid position attaining the minimum integer score. -/
@[expose] def chosen (E : ℕ) := scan (scoreAt p E) (columns E)
/-- Numerator of the selected fraction of the output alphabet. -/
@[expose] def num (E : ℕ) := index E (chosen p E)
/-- Selected integer slope index before the extra mesh step. -/
@[expose] def slope (E : ℕ) := tilt E (chosen p E)
/-- Fraction of the output alphabet retained by the minimizing grid choice. -/
@[expose] def theta (E : ℕ) : ℝ := num p E/(E:ℝ)
/-- Intercept of the selected affine upper bound on the Poisson deficit. -/
@[expose] def fee (E : ℕ) := intercept E (num p E) (slope p E)
/-- Slope of the selected affine upper bound after extending beyond the grid. -/
@[expose] def rate (E : ℕ) := gradient E (slope p E)

theorem scales (u : 1 ≤ E) (r : i ≤ E) (j : ℕ) :
    value p (i/E) (intercept E i j) (gradient E j) =
      score p E i j / ((E:ℝ)*2^p.k*E^(p.t+1)) := by
  have v : 0 < E := u
  unfold value Case.ratio intercept gradient score
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_sub r]
  push_cast
  rw [div_pow]
  field_simp

theorem num_range (u : 1 ≤ E) :
    1 ≤ num p E ∧ num p E ≤ E ∧ slope p E ≤ E :=
  limits u (scan_le _ _)

theorem optimal (u : 1 ≤ E) (l : 1 ≤ i) (r : i ≤ E) (t : j ≤ E) :
    value p (theta p E) (fee p E) (rate p E) ≤
      value p (i/E) (intercept E i j) (gradient E j) := by
  obtain ⟨a,h,o,b⟩ := address u l r t
  have e : score p E (num p E) (slope p E) ≤ score p E i j := by
    rw [← o,← b]
    exact best (scoreAt p E) (columns E) h
  rw [theta,fee,rate,scales p u (num_range p u).2.1,scales p u r]
  exact div_le_div_of_nonneg_right (by exact_mod_cast e) (by positivity)

theorem theta_range (u : 1 ≤ E) : 0 < theta p E ∧ theta p E ≤ 1 := by
  have d : (0:ℝ) < E := by exact_mod_cast u
  obtain ⟨a,b,_⟩ := num_range p u
  have m : (0:ℝ) < num p E := by exact_mod_cast a
  exact ⟨div_pos m d,(div_le_one d).mpr (by exact_mod_cast b)⟩

theorem line (u : 1 ≤ E) (z : ℝ) (h : 0 ≤ z) :
    deficit (theta p E) z ≤ fee p E + rate p E*z :=
  extends_line u (num_range p u).1 (num_range p u).2.1 _ h

end PolylogExtractors.ChangeCurve.Mesh

end

/-! ## Rounding first the alphabet and then the supporting line -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Mesh

open Majorant
variable {E i j m r k : ℕ} {θ z a b : ℝ}

theorem nearby_line (u : 1 ≤ E) (s : a ≥ 0) (b0 : 0 ≤ b) (t : b ≤ 1)
    (o : 1 ≤ θ*E) (h : θ ≤ 1)
    (g : ∀ z, 0 ≤ z → deficit θ z ≤ a+b*z) :
    ∃ i j : ℕ, 1 ≤ i ∧ i ≤ E ∧ j ≤ E ∧
      (i:ℝ)/E ≤ θ ∧ θ ≤ (i:ℝ)/E + 1/E ∧
      intercept E i j ≤ a+3/E ∧ gradient E j ≤ b+2/E := by
  have p : (0:ℝ) < E := by exact_mod_cast u
  let i := ⌊θ*E⌋₊
  let j := ⌈b*E⌉₊
  let m := ⌈a*E⌉₊+1
  have l : 1 ≤ i := (Nat.le_floor (by simpa using o))
  have r : i ≤ E := Nat.floor_le_of_le (mul_le_of_le_one_left p.le h)
  have c : j ≤ E := Nat.ceil_le.mpr (mul_le_of_le_one_left p.le t)
  have d : (i:ℝ)/E ≤ θ := (div_le_iff₀ p).mpr (Nat.floor_le (by linarith))
  have a' : a+1/E ≤ (m:ℝ)/E := by
    rw [le_div_iff₀ p,add_mul,div_mul_cancel₀ _ p.ne']
    exact_mod_cast add_le_add_left (Nat.le_ceil (a*E)) (1:ℝ)
  have b' : b ≤ (j:ℝ)/E := (le_div_iff₀ p).mpr (Nat.le_ceil _)
  have t' := fit u r (fun z hz => (deficit_mono hz d).trans (g z hz)) a' b'
  refine ⟨i,j,l,r,c,d,?_,?_,?_⟩
  · rw [← add_div,le_div_iff₀ p]
    exact (Nat.lt_floor_add_one _).le
  · rw [intercept,div_le_iff₀ p,add_mul,div_mul_cancel₀ _ p.ne']
    have x : (height E i j:ℝ) ≤ ⌈a*E⌉₊ + (1:ℝ) := by exact_mod_cast height_le t'
    linarith only [x,Nat.ceil_lt_add_one (mul_nonneg s p.le)]
  rw [gradient,div_le_iff₀ p,add_mul,div_mul_cancel₀ _ p.ne']
  have y : (j:ℝ) < b*E+1 := Nat.ceil_lt_add_one (mul_nonneg b0 p.le)
  linarith only [y]

end PolylogExtractors.ChangeCurve.Mesh

end

/-! ## The two-mean formula and the cost of a prescribed fraction -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve

open Majorant
variable {θ z a b μ ν Λ H : ℝ} {t : ℕ}

theorem values_zero (θ : ℝ) (h : 0 ≤ a) : 0 ∈ values θ a :=
  ⟨0,0,0,le_rfl,zero_le_one,le_rfl,le_rfl,by simpa,by simp [deficit_zero]⟩

theorem values_le (p : 0 ≤ θ) {r : ℝ} (u : r ∈ values θ a) : r ≤ θ*a := by
  rcases u with ⟨w,x,y,g,f,hx,hy,m,rfl⟩
  have e := mul_le_mul_of_nonneg_left (deficit_le p hx) g
  have l := mul_le_mul_of_nonneg_left (deficit_le p hy) (sub_nonneg.mpr f)
  linarith only [e,l,mul_le_mul_of_nonneg_left m p]

theorem le_hull (p : 0 ≤ θ) {r : ℝ} (u : r ∈ values θ a) : r ≤ hull θ a :=
  le_csSup ⟨θ*a,fun _ v => values_le p v⟩ u

theorem hull_nn (p : 0 ≤ θ) (h : 0 ≤ a) : 0 ≤ hull θ a :=
  le_hull p (values_zero _ h)

theorem hull_upper (p : 0 ≤ θ) (h : 0 ≤ a) : hull θ a ≤ θ*a :=
  csSup_le ⟨0,values_zero θ h⟩ (fun _ v => values_le p v)

theorem single_le (p : 0 ≤ θ) (h : 0 ≤ z) (g : z ≤ a) :
    deficit θ z ≤ hull θ a :=
  le_hull p ⟨1,z,0,zero_le_one,le_rfl,h,le_rfl,by simpa,by simp⟩

theorem cost_range (t : ℕ) (k : 0 < Λ) (h : 0 < θ) :
    1-θ ≤ cost t Λ θ ∧ cost t Λ θ ≤ 1 := by
  have g : 0 < Λ / θ^(t+1) := by positivity
  exact ⟨le_add_of_nonneg_right (div_nonneg (hull_nn h.le g.le) g.le),
    (add_le_add le_rfl ((div_le_iff₀ g).mpr (hull_upper h.le g.le))).trans_eq
      (sub_add_cancel _ _)⟩

theorem inf_le (t : ℕ) (k : 0 < Λ) (h : 0 < θ) (e : θ ≤ 1) :
    limitValue t Λ ≤ cost t Λ θ := by
  refine csInf_le ⟨0,?_⟩ ⟨θ,⟨h,e⟩,rfl⟩
  rintro _ ⟨x,⟨i,j⟩,rfl⟩
  exact (sub_nonneg.mpr j).trans (cost_range t k i).1

theorem limit_le (t : ℕ) (k : 0 < Λ) : limitValue t Λ ≤ 1 :=
  (inf_le t k zero_lt_one le_rfl).trans (cost_range t k zero_lt_one).2

end PolylogExtractors.ChangeCurve

end
