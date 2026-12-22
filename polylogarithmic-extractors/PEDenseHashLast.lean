module

public import PEDenseControl
import Mathlib.Data.Nat.Factorial.Cast

public section
noncomputable section

/-! # Completing invalid addresses with the original coordinate -/

section

namespace PolylogExtractors.Dense.Hashing
open Finset Classical JointCells JointCells.Frame Ordered

variable {p : CellCase} {m : Mode} {q : Frame p m} {j : ℕ} {A : Obs p}
  {ok : q.Key → Prop} {w : q.Key → p.Row m → ℝ}

/-- Select the addressed first coordinate when its slot is live, otherwise preserve it. -/
@[expose] def first (q : Frame p m) (s : q.Key) (t : q.ListAt j) : Changes p.k₁ j :=
  fun i y => if (slots q.U (q.fst s 0 y)).live (t i).1 then q.getX s t 0 i y else y

/-- Substitute the addressed second coordinate, falling back to the original at inactive slots. -/
@[expose] def second (q : Frame p m) (s : q.Key) (t : q.ListAt j) : Changes p.k₂ j :=
  fun i x => if (slots q.U (q.snd s 0 x)).live (t i).2 then q.getY s t 0 i x else x

theorem first_live (s : q.Key) (t : q.ListAt j) (o : Fin q.U) (y : Word p.k₁)
    (e : q.loadX s t o 0 y ≠ 0) (i : Fin j) : first q s t i y = q.getX s t 0 i y := by
  have h : (slots q.U (q.fst s 0 y)).live (t i).1 := by
    by_contra hn
    exact e (ite_eq_right fun z => hn (z.2.2 i))
  exact ite_eq_left h

theorem second_live (s : q.Key) (t : q.ListAt j) (o : Fin q.U) (x : Word p.k₂)
    (W : p.Row m → ℝ) (i : Word p.u) (e : q.loadY s t o W i 0 x ≠ 0) (a : Fin j) :
    second q s t a x = q.getY s t 0 a x := by
  have h : (slots q.U (q.snd s 0 x)).live (t a).2 := by
    by_contra hn
    exact e (ite_eq_right fun z => hn (z.2 a))
  exact ite_eq_left h

theorem fallback (hq : q.g = 0) (s : q.Key) (i : Word p.u)
    (W : p.Row m → ℝ) (l : Fin (j+1)) (t : q.ListAt j) (v : Fin q.U)
    (x : Word p.k₂) (y : Word p.k₁) :
    ballot q (base p) A W s i l t v (y,x) =
      address (base p) (fun y x => q.β (y,x)) A (second q s t) (first q s t)
        s i l (q.loadX s t v 0) (q.loadY s t v W i 0) x y := by
  have h₀ (u : Word q.g) : u = 0 := funext fun j => False.elim (by have := j.isLt;omega)
  simp only [ballot,address,entry,h₀ (q.left s _),h₀ (q.right s _),Function.comp_def]
  by_cases e : q.loadX s t v 0 y = 0
  · simp [e]
  by_cases f : q.loadY s t v W i 0 x = 0
  · simp [f]
  simp only [first_live s t v y e,second_live s t v x W i f]

end PolylogExtractors.Dense.Hashing

end

/-! ## Testing the two moments under the kernel-slice hypothesis -/

section

namespace PolylogExtractors.Dense.Hashing
open Finset Classical JointCells JointCells.Frame Ordered

variable {p : CellCase} {m : Mode} {q : Frame p m} {j : ℕ} {A : Obs p}
  {ok : q.Key → Prop} {w : q.Key → p.Row m → ℝ}

variable {r t k G R : ℕ} {a : Word p.k₂ → Word p.n} {b : Word p.k₁ → Word p.n}

/-- No label bits, injective embeddings, tilted reciprocal keys, room for two moment tests and
singleton second fibers for sums. -/
structure Window (q : Frame p m) (a : Word p.k₂ → Word p.n) (b : Word p.k₁ → Word p.n)
    (R G k t r : ℕ) : Prop extends Basis q where
  hx : Function.Injective a
  hy : Function.Injective b
  tests : Tests p.n p.k₂ k q.key.d R G p.ρ
  blank : q.g = 0
  exponent : q.key.a = 40*q.key.d
  cost : 2*t+r+k+40*q.key.d ≤ p.k₁
  raw_name : ∀ y x, q.β (y,x) = draw (base p) (raw R q.key.d m (a x) (b y))
  fixed : m = .sum → ∀ s x x', x' ∈ q.snd s 0 x → x' = x

theorem Window.control (h : Window q a b R G k t r)
    (bad : (avg fun s => if ok s then (0:ℝ) else 1) ≤ 2*δ p)
    (shifts : ∀ s, ok s → ∃ D : Finset (Word p.n), D.card ≤ 2^r ∧
      ∀ y y', y' ∈ q.fst s 0 y → b y' + b y ∈ D)
    {c : Word p.k₁ → Word t} (ho : OnParts c (fun x y => A y x) p.ρ) : Control q ok A := by
  refine ⟨h.toBasis,bad,?_⟩
  intro s hs j hj W hw i l z v
  obtain ⟨D,hD,hShift⟩ := shifts s hs
  have hx (e : m = .sum) (i x) : second q s z i x = x := by
    unfold second
    split
    · next hi => exact h.fixed e _ _ _ (live_member _ _ hi)
    rfl
  have hy (y i) : b (first q s z i y) + b y ∈ D := by
    apply hShift
    unfold first
    split
    · next hi => exact live_member _ _ hi
    have hy := q.present s 0 (y,0)
    rw [q.base_owner,mem_product] at hy
    have h₀ : q.right s 0 = 0 := funext fun j => False.elim
      (by have := j.isLt;have := h.blank;omega)
    simpa only [h₀] using hy.1
  rw [Avg.product,Avg.interchange,h.exponent]
  simp only [fallback h.blank]
  exact h.tests.partition h.hx h.hy hj hx h.raw_name h.toBasis.pos h.toBasis.reset s i l
    (q.loadX_ok s z v 0) (q.loadY_ok s z v hw i 0) ho hD hy h.cost

end PolylogExtractors.Dense.Hashing

end

/-! ## The complete replacement on retained cells -/

section

namespace PolylogExtractors.Dense.Hashing
open Finset Classical JointCells JointCells.Frame Ordered

variable {p : CellCase} {m : Mode} {q : Frame p m} {j : ℕ} {A : Obs p}
  {ok : q.Key → Prop} {w : q.Key → p.Row m → ℝ}

/-- Ratio of the trial key's tilted mass to its uniform mass. -/
abbrev shift (q : Frame p m) (z : p.Trial m) := rate (base p) (q.index z.2)

theorem Control.hybrid (h : Control q ok A) (hw : ∀ s, Weight (w s))
    (cut : ∀ s, ¬ok s → ∀ x, w s x = 0) (v : j ≤ 2) :
    |avg fun z => if q.keep z then w (q.index z.2) z.1 *
      (((q.hits A z).descFactorial j : ℝ) - (shift q z)^j*q.reduced A j z)
      else 0| ≤ (j:ℝ) * ε p ^ 2 := by
  refine hybrid_bound (j:=j) (phaseAt q (base p) A w j) ?_ ?_
  · intro z
    by_cases c : q.keep z
    · simp only [phaseAt,c,ite_true,finish_tilt,start_tilt,hits,reduced,shift,prob,div_pow]
      ring
    simp [phaseAt,c]
  intro t a
  cases j with
  | zero => omega
  | succ m => exact h.increment hw cut ⟨t,a⟩ v

end PolylogExtractors.Dense.Hashing

end

/-! ## The two weighted moments on retained cells -/

section

namespace PolylogExtractors.Dense.Hashing
open Finset Classical JointCells JointCells.Frame Ordered

variable {p : CellCase} {m : Mode} {q : Frame p m} {j : ℕ} {A : Obs p}
  {ok : q.Key → Prop} {w : q.Key → p.Row m → ℝ}

theorem Control.accepted (h : Control q ok A) (hw : ∀ s, Weight (w s))
    (cut : ∀ s, ¬ok s → ∀ x, w s x = 0) (v : j ≤ 2) :
    |avg fun z => if q.keep z then w (q.index z.2) z.1 *
      (((q.hits A z).descFactorial j : ℝ) - (shift q z * CellTable.target p m A z)^j)
      else 0| ≤ 3*ε p := by
  have hj : j ≤ p.H := by rw [h.four]; omega
  let W (z : p.Trial m) := w (q.index z.2) z.1 * (shift q z)^j / 4
  have hW : Weight W := by
    intro z
    unfold W
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4),div_le_iff₀ (by norm_num),one_mul,
      abs_mul,abs_pow]
    refine (mul_le_of_le_one_left (by positivity) (hw _ _)).trans ?_
    refine (pow_le_pow_left₀ (abs_nonneg _) (rate_abs _ _) j).trans ?_
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) v).trans (by norm_num)
  have h₁ := (h.hybrid hw cut v).trans (fine h.four.ge (order_le hj))
  have h₂ := trial_falling (q:=q) (A:=A) h.four.ge hW hj h.wide
  have h₃ := trial_powers (A:=A) h.four.ge h.small h.fresh hW hj
  have e (z) : (if q.keep z then w (q.index z.2) z.1 *
      (((q.hits A z).descFactorial j : ℝ) - (shift q z * CellTable.target p m A z)^j)
      else 0) =
      (if q.keep z then w (q.index z.2) z.1 *
        (((q.hits A z).descFactorial j : ℝ) - (shift q z)^j*q.reduced A j z) else 0)
      + 4 * (if q.keep z then W z * (q.reduced A j z - q.expected A z ^ j) else 0)
      + 4 * (if q.keep z then W z * (q.expected A z ^ j - CellTable.target p m A z ^ j)
        else 0) := by
    by_cases a : q.keep z <;> simp only [a,W,mul_pow,↓reduceIte] <;> ring
  simp only [e,Avg.add,Avg.cmul]
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith

end PolylogExtractors.Dense.Hashing

end

/-! ## The cost of both kinds of discarded cells -/

section

namespace PolylogExtractors.Dense.Hashing
open Finset Classical JointCells JointCells.Frame Ordered

variable {p : CellCase} {m : Mode} {q : Frame p m} {j : ℕ} {A : Obs p}
  {ok : q.Key → Prop} {w : q.Key → p.Row m → ℝ}

/-- The trial passes the cell filter and its key satisfies `ok`. -/
@[expose] def retain (q : Frame p m) (ok : q.Key → Prop) (z : p.Trial m) :=
  q.keep z ∧ ok (q.index z.2)

theorem Control.excluded (h : Control q ok A) :
    (avg fun z => if retain q ok z then (0:ℝ) else 1) ≤ 42*M p*δ p := by
  have hn : (avg fun z : p.Trial m => if ok (q.index z.2) then (0:ℝ) else 1) ≤ 2*δ p := by
    rw [Avg.product]
    apply Avg.le; intro _
    exact (h.uniform (fun s => if ok s then 0 else 1)).le.trans h.bad
  have he (z : p.Trial m) : (if retain q ok z then (0:ℝ) else 1) ≤
      (if q.keep z then 0 else 1) + (if ok (q.index z.2) then 0 else 1) := by
    unfold retain
    split_ifs <;> first | norm_num1;done | tauto
  refine (Avg.mono he).trans ?_
  rw [Avg.add]
  have a := mul_le_mul_of_nonneg_right (M_ge p) (by unfold δ;positivity : 0 ≤ δ p)
  linarith only [a,hn,h.fresh.tail h.small]

theorem Control.tail (h : Control q ok A) (hw : ∀ s, Weight (w s)) (v : j ≤ 2) :
    |avg fun z => if retain q ok z then 0 else
      w (q.index z.2) z.1 * (shift q z * CellTable.target p m A z)^j| ≤ ε p / 4 := by
  have hj : j ≤ p.H := by rw [h.four];omega
  have hm := M_pos p
  have hb (z : p.Trial m) :
      |(if retain q ok z then 0 else w (q.index z.2) z.1 *
          (shift q z * CellTable.target p m A z)^j)| ≤
      (2*M p)^p.H * (if retain q ok z then 0 else 1) := by
    by_cases t : retain q ok z
    · simp [t]
    simp only [t,ite_false,mul_one,abs_mul,abs_pow]
    have ha := (mean_bounds A z.1).1
    rw [target_eq,abs_of_nonneg ha]
    refine (mul_le_of_le_one_left (by positivity) (hw _ _)).trans ?_
    exact (pow_le_pow_left₀ (by positivity) (mul_le_mul (rate_abs _ _)
      (mean_bounds A z.1).2 (mean_bounds A z.1).1 (by norm_num)) _).trans
        (pow_le_pow_right₀ (large p) hj)
  refine (Avg.abs_le _).trans ((Avg.mono hb).trans ?_)
  rw [Avg.cmul]
  refine (mul_le_mul_of_nonneg_left h.excluded (by positivity)).trans ?_
  rw [← mul_assoc]
  refine le_trans ?_ (fine h.four.ge (x:=(2*M p)^p.H*(42*M p)) ?_)
  · exact mul_le_mul_of_nonneg_left (delta_fine p) (by positivity)
  rw [momentAllowance, mul_comm _ ((2*M p)^p.H),mul_assoc,h.four]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith only [le_self_pow₀ (M_ge p) (by decide : 2 ≠ 0),hm]

end PolylogExtractors.Dense.Hashing

end

/-! ## The masked moments against every bounded row and name test -/

section

namespace PolylogExtractors.Dense.Hashing
open Finset Classical JointCells JointCells.Frame Ordered

variable {p : CellCase} {m : Mode} {q : Frame p m} {j : ℕ} {A : Obs p}
  {ok : q.Key → Prop} {w : q.Key → p.Row m → ℝ}

/-- Count hits on retained trials and assign zero elsewhere. -/
@[expose] def clipped (q : Frame p m) (ok : q.Key → Prop) (A : Obs p) (z : p.Trial m) :=
  if retain q ok z then q.hits A z else 0

theorem Control.moment (h : Control q ok A) (hj : 1 ≤ j) (v : j ≤ 2) :
    Last.Cost q.index (fun z : p.Trial m => ((clipped q ok A z).descFactorial j : ℝ) -
      (Last.goal (Last.tau (base p)) JointChanges.Plan.mark q.index (mean A) z)^j)
      (Last.err (base p)) := by
  intro Q hQ
  let u (s : q.Key) (i : p.Row m) := Q i s
  let W (s : q.Key) (i : p.Row m) := if ok s then Q i s else 0
  have hW (s) : Weight (W s) := fun i => by
    dsimp only [W]
    split
    · exact hQ _ _
    simp
  have h₁ := h.accepted hW (fun s e x => ite_eq_right e) v
  have h₂ := h.tail (w:=u) (fun s i => hQ i s) v
  have he (z : p.Trial m) : Q z.1 (q.index z.2) * (((clipped q ok A z).descFactorial j : ℝ)
      - (Last.goal (Last.tau (base p)) JointChanges.Plan.mark q.index (mean A) z)^j) =
      (if q.keep z then W (q.index z.2) z.1 * (((q.hits A z).descFactorial j : ℝ)
         - (shift q z * CellTable.target p m A z)^j) else 0) -
      (if retain q ok z then 0 else u (q.index z.2) z.1 *
        (shift q z * CellTable.target p m A z)^j) := by
    by_cases f : q.keep z <;> by_cases l : ok (q.index z.2) <;>
      simp [W,u,clipped,retain,f,l,Last.goal,shift,rate,target_eq,Nat.descFactorial_of_lt hj]
  simp_rw [he]
  rw [Avg.sub,Last.err,← h.toBasis.len]
  have he' : 0 ≤ ε p := by unfold ε;positivity
  change _ ≤ 16*ε p
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

end PolylogExtractors.Dense.Hashing

end

/-! ## The saving at a half-integral precision parameter -/

section

namespace PolylogExtractors.Dense.Hashing
open Finset Classical JointCells JointCells.Frame Ordered

variable {p : CellCase} {m : Mode} {q : Frame p m} {j : ℕ} {A : Obs p}
  {ok : q.Key → Prop} {w : q.Key → p.Row m → ℝ}

theorem Control.saving (h : Control q ok A) :
    4*Real.sqrt (load p) * avg (fun z : p.Trial m =>
      pos (CellTable.target p m A z - q.hits A z)) ≤ 2*load p := by
  have h₁ := h.moment (j:=1) le_rfl (by decide)
  have h₂ := h.moment (j:=2) (by decide) le_rfl
  simp only [Nat.descFactorial_one,pow_one] at h₁
  simp only [Nat.cast_descFactorial_two] at h₂
  have h₃ := Last.parameters (B:=base p) (r:=p.r) (m:=p.u+p.r)
    (by unfold base JointCells.height scale;omega) (by omega)
    (by unfold base JointCells.height;omega)
  have hm : avg (fun z : p.Trial m => mean A z.1) = Real.sqrt (load p)^2 := by
    rw [Real.sq_sqrt (by unfold load;positivity)]
    exact (Avg.cong fun z => (target_eq A z).symm).trans (total_mean A m)
  have hz : avg (fun u => JointChanges.Plan.mark (q.index u)) = 0 :=
    (h.uniform JointChanges.Plan.mark).trans (JointChanges.Plan.mark_avg h.toBasis.pos)
  have hz' := Last.total h₃ (mean_bounds (m:=m) A) hm JointChanges.Plan.mark_unit hz h₁ h₂
  rw [Real.sq_sqrt (by positivity : 0 ≤ (2:ℝ)^p.r)] at hz'
  refine le_trans (mul_le_mul_of_nonneg_left (Avg.mono fun z => ?_) (by positivity)) hz'
  rw [target_eq,pos,pos]
  refine max_le_max (sub_le_sub_left (Nat.cast_le.mpr ?_) _) le_rfl
  unfold clipped
  split <;> omega

theorem exact_half {r : ℕ} {e v : ℝ} (he : 0 ≤ e)
    (hr : (2:ℝ)^(r+2)*e^2 = 1) (hv : 4*Real.sqrt (2^r)*v ≤ 2*2^r) : v/(2:ℝ)^r ≤ e := by
  have hp : (0:ℝ) < 2^r := by positivity
  have hs : 2*Real.sqrt (2^r)*e = 1 := by
    apply (sq_eq_sq₀ (by positivity) zero_le_one).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt hp.le,one_pow,mul_comm _ ((2:ℝ)^r),← pow_add]
    exact hr
  rw [div_le_iff₀ hp]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 4*Real.sqrt (2^r))
  rw [←mul_assoc,show 4*Real.sqrt (2^r)*e = 2 by linarith only [hs]]
  exact hv

end PolylogExtractors.Dense.Hashing

end
