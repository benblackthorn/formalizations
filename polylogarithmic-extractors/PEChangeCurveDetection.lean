module

public import PEChangeCurveHull

public section
noncomputable section

/-! # A supporting line valid for all Poisson means -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve

open Majorant
variable {θ z a b μ ν Λ H : ℝ} {t : ℕ}

private theorem secant (p : 0 ≤ θ) (u : 0 ≤ a) (h : a < μ) (e : μ < b) :
    (deficit θ b-hull θ μ)/(b-μ) ≤ (hull θ μ-deficit θ a)/(μ-a) := by
  have f : 0 < b-a := sub_pos.mpr (h.trans e)
  have r : 0 ≤ (μ-a)/(b-a) := div_nonneg (sub_nonneg.mpr h.le) f.le
  have s : (μ-a)/(b-a) ≤ 1 := (div_le_one f).mpr (by linarith)
  have m : (μ-a)/(b-a)*b+(1-(μ-a)/(b-a))*a ≤ μ := by
    apply le_of_eq
    field_simp
    ring
  have l := le_hull p (a := μ) (r := (μ-a)/(b-a)*deficit θ b+
    (1-(μ-a)/(b-a))*deficit θ a) ⟨_,b,a,r,s,u.trans (h.trans e).le,u,m,rfl⟩
  have w := mul_le_mul_of_nonneg_right l f.le
  rw [div_le_div_iff₀ (sub_pos.mpr e) (sub_pos.mpr h)]
  field_simp at w
  linarith only [w]

theorem supporting (p : 0 ≤ θ) (h : 0 < μ) :
    ∃ s : ℝ, 0 ≤ s ∧ ∀ z : ℝ, 0 ≤ z → deficit θ z ≤ hull θ μ+s*(z-μ) := by
  let C := (fun x => (hull θ μ-deficit θ x)/(μ-x)) '' Set.Ico 0 μ
  have ne : C.Nonempty := ⟨_,0,⟨le_rfl,h⟩,rfl⟩
  have nn : 0 ∈ lowerBounds C := by
    rintro _ ⟨x,⟨j,k⟩,rfl⟩
    exact div_nonneg (sub_nonneg.mpr (single_le p j k.le)) (sub_nonneg.mpr k.le)
  refine ⟨sInf C,le_csInf ne nn,?_⟩
  intro z e
  rcases lt_trichotomy z μ with l|l|l
  · have u := (le_div_iff₀ (sub_pos.mpr l)).mp
      (csInf_le (s := C) ⟨0,nn⟩ ⟨z,⟨e,l⟩,rfl⟩)
    linarith only [u]
  · rw [l,sub_self,mul_zero,add_zero]
    exact single_le p h.le le_rfl
  have g : (deficit θ z-hull θ μ)/(z-μ) ≤ sInf C := by
    apply le_csInf ne
    rintro _ ⟨y,⟨i,j⟩,rfl⟩
    exact secant p i j l
  exact sub_le_iff_le_add'.mp ((div_le_iff₀ (sub_pos.mpr l)).mp g)

end PolylogExtractors.ChangeCurve

end

/-! ## A nonnegative supporting price with bounded slope -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Mesh

open Majorant
variable {E i j m r k : ℕ} {θ z a b : ℝ}

theorem positive_line {μ : ℝ} (p : 0 < θ) (e : θ ≤ 1) (h : 0 < μ) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ b ≤ 1 ∧
      (∀ z : ℝ, 0 ≤ z → deficit θ z ≤ a+b*z) ∧ hull θ μ = a+b*μ := by
  obtain ⟨b,g,r⟩ := supporting p.le h
  have s := r 0 le_rfl
  rw [deficit_zero] at s
  have t : b ≤ 1 := by
    apply le_of_mul_le_mul_right _ h
    linarith only [s,hull_upper p.le h.le,mul_le_of_le_one_left h.le e]
  refine ⟨hull θ μ-b*μ,b,by linarith only [s],g,t,?_,by ring⟩
  exact fun z hz => (r z hz).trans_eq (by ring)

theorem ratio_pos (p : Case) : 0 < p.ratio := by unfold Case.ratio; positivity

theorem loss_bound (p : Case) (u : 1 ≤ E) (x : 0 ≤ a)
    (d : (i:ℝ)/E ≤ θ) (h : θ ≤ 1) (s : θ ≤ (i:ℝ)/E+1/E)
    (v : intercept E i j ≤ a+3/E) (c : gradient E j ≤ b+2/E) :
    value p (i/E) (intercept E i j) (gradient E j) ≤
      value p θ a b + (3 + 3/p.ratio)/E := by
  have l : (0:ℝ) < E := by exact_mod_cast u
  have y := ratio_pos p
  have w : intercept E i j * ((i:ℝ)/E)^(p.t+1) ≤ a*θ^(p.t+1) + 3/E := by
    refine (mul_le_mul_of_nonneg_right v (by positivity)).trans ?_
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) d _) x)
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) (d.trans h)))
  have g := div_le_div_of_nonneg_right w y.le
  rw [add_div] at g
  rw [value,value,add_div 3 (3/p.ratio),div_right_comm (3:ℝ) p.ratio]
  linarith only [s,g,c,show (3:ℝ)/E = 1/E+2/E by ring]

end PolylogExtractors.ChangeCurve.Mesh

end

/-! ## Computable near-optimal affine prices -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Mesh

open Majorant
variable {E i j m r k : ℕ} {θ z a b : ℝ}

variable (p : Case)
/-- Objective value at the alphabet fraction and affine bound chosen by the grid search. -/
@[expose] def answer (E : ℕ) := value p (theta p E) (fee p E) (rate p E)

theorem cheap (u : 1 ≤ E) : answer p E ≤ 1 + (1+1/p.ratio)/E := by
  have e : (0:ℝ) < E := by exact_mod_cast u
  have v : (1:ℝ)/E ≤ 1 := (div_le_one e).mpr (by exact_mod_cast u)
  have r : good E 1 1 0 := by
    intro m _
    simp only [accepts,numerator,normalizer,mul_zero,zero_add,one_mul,mul_sum]
    exact sum_le_sum (fun k _ => Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  apply (optimal p u le_rfl u u).trans
  rw [value,intercept,gradient,Nat.eq_zero_of_le_zero (height_le r),Nat.cast_zero,
    zero_add,Nat.cast_one,add_div,add_div 1 (1/p.ratio),div_right_comm 1 p.ratio]
  have g := div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (by positivity : 0 ≤ 1/(E:ℝ))
      (pow_le_one₀ (by positivity) v (n:=p.t+1))) (ratio_pos p).le
  linarith only [g]

theorem against (u : 1 ≤ E) (x : 0 < θ) (h : θ ≤ 1) :
    answer p E ≤ cost p.t p.ratio θ + (3+3/p.ratio)/E := by
  have y := ratio_pos p
  have e : (0:ℝ) < E := by exact_mod_cast u
  have z : 0 < p.ratio/θ^(p.t+1) := by positivity
  rcases le_total 1 (θ*E) with l|l
  · obtain ⟨a,b,g,t,b1,d,f⟩ := positive_line x h z
    obtain ⟨i,j,i₁,i₂,j₂,u₁,u₂,v,c⟩ := nearby_line u g t b1 l h d
    have w : cost p.t p.ratio θ = value p θ a b := by
      simp only [cost,value]
      rw [f]
      field_simp
      ring
    rw [w]
    exact (optimal p u i₁ i₂ j₂).trans (loss_bound p u g u₁ h u₂ v c)
  have k : 1-θ ≤ cost p.t p.ratio θ :=
    le_add_of_nonneg_right (div_nonneg (hull_nn x.le z.le) z.le)
  apply (cheap p u).trans
  have f : θ ≤ 1/(E:ℝ) := (le_div_iff₀ e).mpr l
  have j : (1+1/p.ratio)/E + 1/E ≤ (3+3/p.ratio)/E := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by field_simp; linarith) e.le
  linarith only [j,k,f]

theorem calibrated (u : 1 ≤ E) :
    answer p E ≤ limitValue p.t p.ratio + (3+3/p.ratio)/E := by
  rw [← sub_le_iff_le_add]
  apply le_csInf
  · exact ⟨_,1,⟨zero_lt_one,le_rfl⟩,rfl⟩
  rintro _ ⟨θ,⟨x,h⟩,rfl⟩
  exact sub_le_iff_le_add.mpr (against p u x h)

end PolylogExtractors.ChangeCurve.Mesh

end

/-! ## Uniform bounds for the selected affine functional -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Mesh

open Majorant
variable {E i j m r k : ℕ} {θ z a b : ℝ}

variable (p : Case)
/-- Reciprocal of the effective mean at the selected alphabet fraction. -/
@[expose] def density (E : ℕ) := theta p E^(p.t+1)/p.ratio

theorem density_le (u : 1 ≤ E) : density p E ≤ 1/p.ratio :=
  div_le_div_of_nonneg_right (pow_le_one₀ (theta_range p u).1.le
    (theta_range p u).2) (ratio_pos p).le

theorem density_nn (u : 1 ≤ E) : 0 ≤ density p E :=
  div_nonneg (pow_nonneg (theta_range p u).1.le _) (ratio_pos p).le

theorem rate_nn (E : ℕ) : 0 ≤ rate p E := by unfold rate gradient; positivity
theorem fee_nn (E : ℕ) : 0 ≤ fee p E := by unfold fee intercept; positivity

theorem fee_le (u : 1 ≤ E) : fee p E ≤ 2*(E:ℝ)^2 := by
  have v : (1:ℝ) ≤ E := by exact_mod_cast u
  have e : (0:ℝ) < E := by linarith
  have z : (height E (num p E) (slope p E):ℝ) ≤ (E:ℝ)^3 :=
    by exact_mod_cast height_le (top (num_range p u).2.1 _)
  rw [fee,intercept,div_le_iff₀ e]
  linarith only [z,one_le_pow₀ (n:=3) v]

theorem net (u : 1 ≤ E) : fee p E * density p E ≤ 2+1/p.ratio := by
  have h := cheap p u
  have v : (1:ℝ) ≤ E := by exact_mod_cast u
  have q := ratio_pos p
  have d := div_le_self (by positivity : 0 ≤ 1+1/p.ratio) v
  rw [answer,value] at h
  rw [density,← mul_div_assoc]
  linarith only [h,d,(theta_range p u).2,rate_nn p E]

end PolylogExtractors.ChangeCurve.Mesh

end

/-! ## The observation, first answers and colors of a translated row -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}

/-- Actual observation and reported cells, marking each unchanged sum by `none`. -/
@[expose] def label (q : Trial) (x y : q.X) : q.Label :=
  (q.obs x y,fun i => if q.changed i x y = q.source x y then none else
    some (q.seed (q.changed i x y),q.H (q.seed (q.changed i x y)) (q.f i x)))

/-- Complete row obtained by attaching the actual reported colors to the label. -/
@[expose] def row (q : Trial) (x y : q.X) : q.Row :=
  ⟨q.label x y,q.tones (q.label x y) x y⟩

theorem entry_eq (q : Trial) (j : q.Label) (i : q.Sites j) :
    j.2 i.val = some (q.entry j i) := (Option.some_get _).symm

theorem actual_entry (q : Trial) (x y : q.X) (i : q.Sites (q.label x y)) :
    q.entry (q.label x y) i =
      (q.seed (q.changed i.val x y),q.H (q.seed (q.changed i.val x y)) (q.f i.val x)) := by
  have a := q.entry_eq (q.label x y) i
  change (if q.changed i.val x y = q.source x y then none else
    some (q.seed (q.changed i.val x y),q.H (q.seed (q.changed i.val x y)) (q.f i.val x))) = _ at a
  split at a
  · contradiction
  exact (Option.some.inj a).symm

theorem located (q : Trial) (x y : q.X) :
    q.compatible (q.label x y) x ∧ q.agrees (q.label x y) x y := by
  refine ⟨fun i => ?_,rfl,fun i => ?_,fun i => ?_⟩
  · rw [actual_entry]
  · by_cases h : q.changed i x y = q.source x y <;> simp [label,h]
  rw [actual_entry]

theorem specified {x y : q.X} (a : q.compatible j x) (b : q.agrees j x y) :
    q.label x y = j := by
  refine Prod.ext b.1 ?_
  funext i
  dsimp only [label]
  by_cases h : q.changed i x y = q.source x y
  · rw [ite_eq_left h,(b.2.1 i).mpr h]
  have ne : j.2 i ≠ none := fun e => h ((b.2.1 i).mp e)
  let r : q.Sites j := ⟨i,Option.isSome_iff_ne_none.mpr ne⟩
  have c : q.seed (q.changed i x y) = (q.entry j r).1 := b.2.2 r
  rw [ite_eq_right h,c]
  have g : q.H (q.entry j r).1 (q.f i x) = (q.entry j r).2 := a r
  rw [g]
  exact (q.entry_eq j r).symm

theorem in_row (q : Trial) (j : q.Label) (β : q.Reports j) (x y : q.X) :
    x ∈ q.candidates j ∧ q.matchesRow j β x y ↔ q.row x y = ⟨j,β⟩ := by
  simp only [candidates,mem_filter,mem_univ,true_and,row]
  constructor
  · rintro ⟨a,b,rfl⟩
    exact congrArg (fun l => (⟨l,q.tones l x y⟩ : q.Row)) (specified a b)
  intro e
  obtain rfl := Sigma.mk.inj e |>.1
  exact ⟨(q.located x y).1,(q.located x y).2,eq_of_heq (Sigma.mk.inj e).2⟩

end PolylogExtractors.ChangeCurve.Trial

end

/-! ## Candidate multiplicities and total number of subcells -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}

/-- Observation, markers and reported names with the hash values omitted. -/
abbrev Shape (q : Trial) := Word q.u × (Fin q.t → Option q.Name)

/-- Drop the reported hashes while preserving observation, names and equality markers. -/
@[expose] def erase (q : Trial) (j : q.Label) : q.Shape :=
  (j.1,fun i => (j.2 i).map Prod.fst)

theorem fills {x : q.X} (b : q.compatible j x) (i : Fin q.t) :
    ((q.erase j).2 i).map (fun s => (s,q.H s (q.f i x))) = j.2 i := by
  cases c : j.2 i with
  | none => simp [erase,c]
  | some z =>
    let r : q.Sites j := ⟨i,by simp [c]⟩
    have u : q.entry j r = z := Option.some.inj ((q.entry_eq j r).symm.trans c)
    have e : q.H z.1 (q.f i x) = z.2 := by
      have g := b r
      rw [u] at g
      exact g
    simp [erase,c,e]

theorem candidates_bound (q : Trial) (x : q.X) :
    (univ.filter (fun j => x ∈ q.candidates j)).card ≤ Fintype.card q.Shape := by
  rw [← Fintype.card_coe]
  apply Fintype.card_le_of_injective (fun j => q.erase j.val)
  intro a b e
  have u : q.compatible a.val x := (mem_filter.mp (mem_filter.mp a.property).2).2
  have v : q.compatible b.val x := (mem_filter.mp (mem_filter.mp b.property).2).2
  change q.erase a.val = q.erase b.val at e
  have z := congrArg Prod.fst e
  refine Subtype.ext (Prod.ext z (funext fun i => ?_))
  rw [← fills u i,← fills v i,e]

theorem total_candidates (q : Trial) :
    (∑ j, (q.candidates j).card) ≤ Fintype.card q.X * Fintype.card q.Shape := by
  calc
    _ = ∑ j, ∑ x, if x ∈ q.candidates j then 1 else 0 := by simp
    _ = ∑ x, (univ.filter (fun j => x ∈ q.candidates j)).card := by
      rw [sum_comm]
      simp
    _ ≤ ∑ _ : q.X, Fintype.card q.Shape := sum_le_sum fun x _ => q.candidates_bound x
    _ = _ := by simp

/-- Total number of buckets summed over all labels and proposed original names. -/
@[expose] def area (q : Trial) : ℕ :=
  ∑ j : q.Label, ∑ s, Fintype.card (q.Bucket j s)

theorem area_le (q : Trial) :
    q.area*q.R ≤ Fintype.card q.Label*q.D*2^q.m*q.R +
      Fintype.card q.X*Fintype.card q.Shape*q.D := by
  have a (j : q.Label) (s : q.Name) : Fintype.card (q.Bucket j s)*q.R ≤
      2^q.m*q.R + (q.candidates j).card := by
    apply (Nat.mul_le_mul_right _ (card_bounds _ _ _).2).trans
    rw [add_mul]
    simp only [Word,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    exact Nat.add_le_add_left (Nat.div_mul_le_self _ _) _
  rw [area,sum_mul]
  simp_rw [sum_mul]
  apply (sum_le_sum fun j _ => sum_le_sum fun s _ => a j s).trans
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Name,Fintype.card_fin,← mul_sum]
  have t := Nat.mul_le_mul_right q.D q.total_candidates
  convert Nat.add_le_add_left t (Fintype.card q.Label*q.D*2^q.m*q.R) using 1
  simp only [Nat.cast_id]
  ring

end PolylogExtractors.ChangeCurve.Trial

end

/-! ## Detecting membership of the active address set -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}
variable {X' : Type}

theorem shift (q : Trial) (i : Fin q.t) (l r : X' → q.X) :
    Easy q.n (fun b y => q.changed i (r b) y = q.source (l b) y) 7 := by
  apply (Easy.eq (fun b => q.f i (r b)-q.l (l b)) (fun y => q.r y-q.g i y)).congr
  intro b y
  rw [sub_eq_sub_iff_add_eq_add,add_comm (q.r y)]
  rfl

theorem label_easy (q : Trial) (j : q.Label) : Easy q.n (q.marks j) (price q.t 7) := by
  refine Easy.all (fun i x y => j.2 i = none ↔ q.changed i x y = q.source x y)
    (Fintype.card_fin q.t).le ?_
  intro i
  by_cases c : j.2 i = none
  · exact (q.shift i id id).congr (fun _ _ => by simp [c])
  exact (q.shift i id id).neg.congr (fun _ _ => by simp [c])

theorem Valid.names_fine (e : q.Valid w h v) (j : q.Label) :
    Hybrid.Fine q.n (q.names j) (h+12) ((v+1)*q.t+1) := by
  apply Hybrid.Fine.all (fun i x y => q.seed (q.changed i.val x y) = (q.entry j i).1)
    (q.sites j)
  intro i
  exact ((e.fine (fun z => q.parse z = (q.entry j i).1)).sub (q.f i.val) (q.g i.val)).mono
    (by have := e.margin; omega) le_rfl

/-- Occupied slots with the specified label and original name before testing colors. -/
@[expose] def active (q : Trial) (j : q.Label) (s : q.Name) (p : q.Slots j s)
    (b : q.Bucket j s) (y : q.X) :=
  univ.filter (fun i => p.filled i b ∧ q.agrees j (p.slot i b) y ∧ q.actual (p.slot i b) y = s)

theorem active_iff {p : q.Slots j s} {b : q.Bucket j s} {y : q.X} {i : Fin q.R} :
    i ∈ q.active j s p b y ↔
    p.filled i b ∧ q.agrees j (p.slot i b) y ∧ q.actual (p.slot i b) y = s :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem Valid.detect (e : q.Valid w h v) (p : q.Slots j s) (i : Fin q.R) :
    Hybrid.Fine q.n (fun b y => i ∈ q.active j s p b y) (h+4) (maskFee q.t q.ρ v h) := by
  have a := Hybrid.Fine.level (n:=q.n) (by omega : 4 ≤ q.u+4)
    (by have := e.short; omega : q.u+4 ≤ h+10) (e.observation j.1)
  have c := a.and (((q.label_easy j).fine (by omega : 1 ≤ h+12)).and (e.names_fine j))
  have d := ((e.fine (fun z => q.parse z = s)).sub (q.l ∘ p.slot i) q.r).mono
    (by have := e.margin; omega : h+8 ≤ q.S.a+2) le_rfl
  have u := (Easy.left (n:=q.n) (Y:=q.X) (fun b => p.filled i b)).fine
    (by omega : 1 ≤ h+6)
  rw [maskFee,show 32*8*(h+6) = (7+1)*(32*(h+6)) by ring]
  apply (u.and ((c.sub (p.slot i) id).and d)).congr
  intro b y
  exact active_iff.symm

end PolylogExtractors.ChangeCurve.Trial

end
