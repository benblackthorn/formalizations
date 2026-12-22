module

public import PEChangeCurveRates

public section
noncomputable section

/-! # The finite estimate in terms of the target ratio -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Bill

/-- Coefficient of the finite error term for `t` changes and density bound `γ`. -/
@[expose] def constant (t : ℕ) (γ : ℝ) :=
  (3+t) + (t+1:ℝ)*2 + (2^t*(2+γ)+4*(1+2^t)*γ+6) + 2

theorem total (q : Trial) {w u : ℕ} {a b c x γ : ℝ}
    (i : 1 ≤ x) (h : x^2 ≤ q.E) (s : q.E^2 ≤ 2^u) (v : (2:ℝ)^u ≤ q.D)
    (l : 0 ≤ a) (g : a ≤ 2*q.E^2) (j : 0 ≤ c) (m : c ≤ γ) (z : a*c ≤ 2+γ)
    (area : q.E^(q.t+1)*(q.area/q.K) ≤ (1+2^q.t/q.E)*c + 1/q.E^4)
    (r : q.colorFee w ≤ 1/q.E)
    (e : (q.R:ℝ)^2*(2*Hybrid.Chart.error (2*q.t+1) q.S) ≤ 1)
    (k : (w:ℝ) = q.E^(4*(q.t+1))) :
    q.estimate w u a b (1/x) (1/2^u) ≤ b+a*c+constant q.t γ/x := by
  have p : 0 < q.E := by linarith only [i,square i h]
  have f : 0 < q.K := q.K_pos
  have d : 1/(2:ℝ)^u ≤ 1 := div_le_self zero_le_one (one_le_pow₀ (by norm_num))
  have A := product i h l g (by positivity) j m z area
  have J : q.E^q.t*(q.area/q.K*(1/2^u+q.rent w a (1/x))) ≤
      a*c + (2^q.t*(2+γ)+4*(1+2^q.t)*γ+6)/x := by
    have R : 1/2^u+q.rent w a (1/x) ≤ q.E*(a+4/x) := local_price i h d r e
    refine le_trans ?_ A
    rw [pow_succ]
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left R (by positivity : 0 ≤ q.E^q.t*((q.area:ℝ)/q.K))).trans_eq ?_
    ring
  have L := report_price i h s v (Nat.cast_nonneg q.t)
  have F := trunc_price q.t i h g
  rw [Trial.estimate,Trial.countPrice,k,mul_add (q.E^q.t)]
  simp only [constant,div_eq_mul_inv] at J L F ⊢
  linarith only [J,L,F]

end PolylogExtractors.ChangeCurve.Bill

end

/-! ## Normalizing the slots by the flat source size -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

theorem area_real (q : Trial) :
    (q.area:ℝ)*q.R ≤ (2:ℝ)^q.u*(q.M+1)^q.t*q.M*q.R +
      q.K*(2^q.u*((q.D:ℝ)+1)^q.t)*q.D := by
  have c (m : ℕ) : Fintype.card (Word m) = 2^m := TV.card m
  have h := q.area_le
  simp only [Label,Cell,Shape,Name,X,Fintype.card_prod,c,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_option] at h
  rw [mul_assoc _ q.D (2^q.m)] at h
  unfold M C K X
  rw [c]
  exact_mod_cast h

theorem holes (t : ℕ) {M E : ℝ} (h : 1 ≤ E) (k : E ≤ M) :
    (M+1)^t ≤ (1 + 2^t/E)*M^t := by
  have e : 0 < E := by linarith
  have x : 0 < M := e.trans_le k
  have f : 1 ≤ M := h.trans k
  let y := 1/M
  have l : 0 ≤ y := by unfold y; positivity
  have u : y ≤ 1 := (div_le_one x).mpr f
  have p : (1+y)^t ≤ 1 + (2^t-1)*y := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ,pow_succ]
      refine le_trans (mul_le_mul_of_nonneg_right ih (by positivity)) ?_
      have a := one_le_pow₀ (n:=t) (by norm_num : (1:ℝ)≤2)
      have b := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right l u) (sub_nonneg.mpr a)
      linarith only [b]
  have a : M+1 = (1+y)*M := by unfold y; field_simp
  rw [a,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply p.trans
  rw [show (2:ℝ)^t/E = 2^t*(1/E) by ring]
  exact add_le_add le_rfl (mul_le_mul (by linarith) (one_div_le_one_div_of_le e k) l
    (by positivity))

end PolylogExtractors.ChangeCurve.Trial

end

/-! ## A bound for the two classes of slots -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

theorem area_price (q : Trial) {c : ℝ}
    (e : 1 ≤ q.E) (m : q.E ≤ q.M)
    (k : q.E^(q.t+1)*(2^q.u*q.M^(q.t+1)) = c*q.K)
    (s : q.E^(q.t+5)*(2^q.u*((q.D:ℝ)+1)^q.t)*q.D ≤ q.R)
    (r : 0 < q.R) :
    q.E^(q.t+1)*(q.area/q.K) ≤ (1+2^q.t/q.E)*c + 1/q.E^4 := by
  have h : 0 < q.E := by linarith
  have p : (0:ℝ) < q.R := by exact_mod_cast r
  have l : 0 < q.K := by unfold K X; rw [TV.card_real]; positivity
  rw [← mul_div_assoc,div_le_iff₀ l]
  apply le_of_mul_le_mul_right _ p
  rw [mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left q.area_real (by positivity)) ?_
  rw [mul_add,add_mul,add_mul]
  refine add_le_add ?_ ?_
  · have a : (2:ℝ)^q.u*(q.M+1)^q.t*q.M*q.R ≤
        2^q.u*((1+2^q.t/q.E)*q.M^q.t)*q.M*q.R :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (holes _ e m) (by positivity))
        (h.le.trans m)) p.le
    refine (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ q.E^(q.t+1))).trans_eq ?_
    rw [mul_assoc _ c q.K,← k,pow_succ q.M]
    ring
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
  have b := mul_le_mul_of_nonneg_left s l.le
  rw [show q.t+5 = (q.t+1)+4 by omega,pow_add] at b
  linarith only [b]

end PolylogExtractors.ChangeCurve.Trial

end

/-! ## Source-independent requests at the calibrated parameters -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Ticket

open Hybrid JointCells
variable {b : Ticket}

/-- A feasible parameter choice with calibrated joint seeds and a strong linear hash family. -/
structure Plan (b : Ticket) where
  ok : b.Ready
  /-- Uniform seed construction supporting high-precision predictions of all output predicates. -/
  seed : PreciseSeed
  cost : b.J = seed.C
  /-- Strong linear extractor family whose seed length is controlled by `b.C`. -/
  long : LongRead b.C

theorem Ready.dim (h : b.Ready) : 1 ≤ b.n :=
  h.valid.1.trans_le (Disclosure.ambient_bounds b.mode b.p.n).1

theorem P_low (b : Ticket) : 20 ≤ b.p.P := by unfold Case.P; omega

theorem Ready.d_low (h : b.Ready) : 1 ≤ b.d := by
  have := h.narrow
  have := b.P_low
  omega

namespace Plan
variable (a : b.Plan)

/-- Admissible request for the first seed that supplies the name. -/
@[expose] def primary : SeedDomain a.seed.C :=
  ⟨b.main,a.ok.dim,by change 1 ≤ b.d+b.d; have := a.ok.d_low; omega,a.ok.first,
    by rw [← a.cost]; exact a.ok.seed⟩

/-- Admissible request for the second seed that supplies the color. -/
@[expose] def secondary : SeedDomain a.seed.C :=
  ⟨b.color,a.ok.dim,a.ok.exponent,a.ok.second,by rw [← a.cost]; exact a.ok.dye⟩

/-- First generator with its joint guarantee for double-width seed words. -/
@[expose] def first : Wheel b.n (b.d+b.d) :=
  ⟨a.seed.G a.primary,b.main.k,b.main.a,b.main.R,b.main.ρ,a.seed.guarantee a.primary⟩

/-- Color generator with its comparison guarantee for groups of substituted arguments. -/
@[expose] def second : Wheel b.n b.e :=
  ⟨a.seed.G a.secondary,b.color.k,b.color.a,b.color.R,b.color.ρ,a.seed.guarantee a.secondary⟩

/-- Strong hash request at the chosen entropy and precision thresholds. -/
@[expose] def request : LongRequest :=
  ⟨⟨b.n,b.rk,b.p.P,a.ok.dim,a.ok.hash,by have := b.P_low; omega⟩,
    a.ok.scale,by change 8*b.p.P ≤ b.rk; have := a.ok.length; omega⟩

/-- Take the first `b.m` output bits of the padded strong extractor. -/
@[expose] def read (s : Word b.d) (x : Word b.n) : Word b.m :=
  PolylogExtractors.window b.m 0 (a.long.padded a.request b.d s x)

theorem strong : Strong a.read b.rk b.p.P := by
  have l := a.long.padded_law (i := a.request) (d := b.d) a.ok.pay
  refine ⟨fun s x y => ?_,Readout.prefix_sound l.2 ?_⟩
  · exact (congrArg (PolylogExtractors.window b.m 0) (l.1 s x y)).trans (Window.add _ _ _ _)
  change b.m ≤ b.rk - 8*b.p.P
  have := a.ok.length
  omega

end Plan

end PolylogExtractors.ChangeCurve.Ticket

end

/-! ## The occupied names as a subset of the binary seed alphabet -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Ticket

open Hybrid JointCells
variable {b : Ticket}

/-- Number of names retained by the grid’s chosen alphabet fraction. -/
@[expose] def D (b : Ticket) := Mesh.num b.p b.E * 2^(b.d-b.e)

theorem E_pos (b : Ticket) : 1 ≤ b.E :=
  Nat.one_le_pow _ _ (by decide)

theorem w_pos (b : Ticket) : 1 ≤ b.w :=
  Nat.one_le_pow _ _ b.E_pos

theorem D_low (b : Ticket) : 2^(b.d-b.e) ≤ b.D :=
  Nat.le_mul_of_pos_left _ (Mesh.num_range b.p b.E_pos).1

theorem D_pos (b : Ticket) : 0 < b.D := lt_of_lt_of_le (by positivity) b.D_low

theorem Ready.depth (a : b.Ready) : 2^b.p.P ≤ b.D :=
  (Nat.pow_le_pow_right
    (by decide : 0 < (2:ℕ)) (by have := a.narrow; omega : b.p.P ≤ b.d-b.e)).trans b.D_low

theorem Ready.sum (a : b.Ready) : b.e + b.m + b.d = b.p.l := by
  have := a.long
  unfold m
  omega

theorem Ready.D_hi (a : b.Ready) : b.D ≤ 2^b.d := by
  have z := a.narrow
  refine (Nat.mul_le_mul_right _ (Mesh.num_range b.p b.E_pos).2.1).trans_eq ?_
  rw [E,← pow_add,Nat.add_sub_of_le (by omega : b.e ≤ b.d)]

theorem Ready.D_size (a : b.Ready) : 2^b.d ≤ b.E * b.D := by
  have z := a.narrow
  refine le_trans ?_ (Nat.mul_le_mul_left b.E b.D_low)
  rw [E,← pow_add,Nat.add_sub_of_le (by omega : b.e ≤ b.d)]

open ListCase
/-- Reduce the double-width first seed modulo the number of retained names. -/
@[expose] def parse (b : Ticket) (z : Word (b.d+b.d)) : Fin b.D :=
  ⟨number z % b.D,Nat.mod_lt _ b.D_pos⟩

/-- Write the selected name in binary for use as a hash seed. -/
@[expose] def send (b : Ticket) (s : Fin b.D) := unpack b.d s.val

theorem Ready.value (a : b.Ready) (s : Fin b.D) : number (b.send s) = s.val :=
  (unpack_value _ _).trans (Nat.mod_eq_of_lt (s.isLt.trans_le a.D_hi))

theorem Ready.inj (a : b.Ready) : Function.Injective b.send := by
  intro s t z
  exact Fin.ext ((a.value s).symm.trans ((congrArg number z).trans (a.value t)))

end PolylogExtractors.ChangeCurve.Ticket

end

/-! ## The complete translated cell including the honest color -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}

/-- Output triple consisting of a name, a hash value and a color. -/
abbrev Result (q : Trial) := q.Cell × Word q.e

/-- Actual name, hash of the left summand and color of the original sum. -/
@[expose] def target (q : Trial) (x y : q.X) : q.Result :=
  ((q.actual x y,q.hash (q.actual x y) x),q.T.G (q.source x y))

theorem result_card (q : Trial) :
    (Fintype.card q.Result:ℝ) = q.M*q.E := by
  simp only [Result,Cell,Name,Word,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,ZMod.card,
    M,C,E,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem histogram (q : Trial) (j : q.Label) (β : q.Reports j) (y : q.X) (z : q.Result) :
    q.Z' j β z.1.1 y z.1.2 z.2 =
      (((q.population j β y).filter fun x => q.target x y = z).card : ℝ) := by
  unfold Z' first pool
  congr 2
  ext x
  rcases z with ⟨⟨s,c⟩,z⟩
  simp only [target,mem_filter,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨r,h⟩,e⟩,t⟩
    exact ⟨r,⟨e,e.symm ▸ h⟩,t⟩
  rintro ⟨r,⟨e,h⟩,t⟩
  exact ⟨⟨⟨r,e ▸ h⟩,e⟩,t⟩

theorem translate_cost (q : Trial) (j : q.Label) (β : q.Reports j) (y : q.X)
    (f : q.Result → ℝ) :
    (∑ x ∈ q.population j β y, f (q.target x y)) =
      ∑ z : q.Result, q.Z' j β z.1.1 y z.1.2 z.2*f z := by
  rw [← sum_fiberwise (q.population j β y) (fun x => q.target x y)]
  refine sum_congr rfl fun z _ => ?_
  rw [histogram,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun _ e => congrArg f (mem_filter.mp e).2

theorem column_total (q : Trial) (j : q.Label) (β : q.Reports j) (y : q.X) :
    (∑ z : q.Result, q.Z' j β z.1.1 y z.1.2 z.2) = q.N j β y := by
  simpa only [sum_const,nsmul_eq_mul,mul_one,N] using
    (q.translate_cost j β y (fun _ => 1)).symm

end PolylogExtractors.ChangeCurve.Trial

end

/-! ## The test advantage of an embedded alphabet -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}

variable {l : ℕ}

theorem one_price (f a b : ℝ) (x : 0 ≤ f) (y : f ≤ 1) :
    a*f ≤ b*f + (a-b) + pos (b-a) := by
  rcases le_total a b with h|h
  · linarith only [mul_le_mul_of_nonneg_right h x,show b-a ≤ pos (b-a) from le_max_left _ _]
  linarith only [mul_le_of_le_one_right (sub_nonneg.mpr h) y,
    show 0 ≤ pos (b-a) from le_max_right _ _]

theorem advantage {I : Type} [Fintype I] (N : I → ℝ) (f : Word l → ℝ) (j : I → Word l)
    (e : Function.Injective j) (t : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (n : ℝ) (h : 0 ≤ n) (s : ∑ i, N i = n) :
    (∑ i, N i*f (j i)) - n*avg f ≤
      (1-Fintype.card I/(2:ℝ)^l)*n + ∑ i, pos (n/(2:ℝ)^l-N i) := by
  have p := sum_le_sum (s:=univ) fun i _ => one_price (f (j i)) (N i) (n/(2:ℝ)^l)
    (t _).1 (t _).2
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,s] at p
  have u : ∑ i, f (j i) ≤ ∑ i, f i := by
    rw [← sum_image e.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (t i).1)
  have c := mul_le_mul_of_nonneg_left u (div_nonneg h (by positivity : (0:ℝ) ≤ 2^l))
  rw [avg,show (Fintype.card (Word l):ℝ) = 2^l by simp [Word]]
  simp only [div_eq_mul_inv] at p c ⊢
  linarith only [p,c]

theorem threshold_eq {θ : ℝ} (f : θ = q.M*q.E/(2:ℝ)^l) (r : ℝ) :
    θ*(r/q.M * Color.atom q.e) = r/(2:ℝ)^l := by
  rw [f,Color.atom,show (2:ℝ)^q.e = q.E from rfl]
  have m := q.M_pos
  have n := q.E_pos
  field_simp

theorem bill_eq (q : Trial) (θ : ℝ) (j : q.Label) (β : q.Reports j) :
    q.due θ j β = ∑ y, ∑ z : q.Result,
      pos (θ*(q.N j β y/q.M * Color.atom q.e) - q.Z' j β z.1.1 y z.1.2 z.2) := by
  rw [due,sum_comm]
  simp only [Result,Cell,Fintype.sum_prod_type,ordinary]

end PolylogExtractors.ChangeCurve.Trial

end

/-! ## The complete translated test -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}

variable {l : ℕ} {θ : ℝ}

theorem row_bill (j : q.Label) (β : q.Reports j) (f : q.X → Word l → ℝ)
    (m : q.X → q.Result → Word l) (u : ∀ y, Function.Injective (m y))
    (t : ∀ y z, 0 ≤ f y z ∧ f y z ≤ 1) (e : θ = q.M*q.E/(2:ℝ)^l) :
    (∑ y, ∑ x ∈ q.population j β y, (f y (m y (q.target x y)) - avg (f y))) ≤
      (1-θ)*q.paid j β + q.due θ j β := by
  rw [bill_eq,paid,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have g := advantage _ (f y) (m y) (u y) (t y) _ (q.N_nn j β y) (q.column_total j β y)
  rw [q.result_card,← e] at g
  rw [sum_sub_distrib,q.translate_cost j β y (fun z => f y (m y z)),
    sum_const,nsmul_eq_mul]
  simp_rw [threshold_eq e]
  exact g

theorem rows (q : Trial) (F : q.X → q.Row → q.X → ℝ) :
    (∑ x, ∑ y, F y (q.row x y) x) =
    ∑ j, ∑ β, ∑ y, ∑ x ∈ q.population j β y, F y ⟨j,β⟩ x := by
  rw [sum_comm]
  conv_rhs =>
    arg 2
    ext j
    rw [sum_comm]
  rw [sum_comm (s:=(univ : Finset q.Label))]
  refine sum_congr rfl fun y _ => ?_
  rw [← q.sum_rows y (fun x => F y (q.row x y) x)]
  refine sum_congr rfl fun j _ => sum_congr rfl fun β _ => ?_
  rw [← sum_filter]
  refine sum_congr rfl fun x h => ?_
  rw [(q.in_row j β x y).mp (mem_filter.mp h)]

theorem whole_bill (f : q.X → q.Row → Word l → ℝ)
    (m : q.X → q.Result → Word l) (u : ∀ y, Function.Injective (m y))
    (t : ∀ y r z, 0 ≤ f y r z ∧ f y r z ≤ 1) (e : θ = q.M*q.E/(2:ℝ)^l) :
    (∑ x, ∑ y, (f y (q.row x y) (m y (q.target x y)) - avg (f y (q.row x y)))) ≤
      (1-θ)*(q.K*q.K) + q.bill θ := by
  rw [rows q (fun y r x => f y r (m y (q.target x y)) - avg (f y r))]
  have g := sum_le_sum (s:=univ) fun j _ => sum_le_sum (s:=univ) fun β _ =>
    row_bill j β (fun y => f y ⟨j,β⟩) m u (fun y => t y ⟨j,β⟩) e
  simpa only [sum_add_distrib,← mul_sum,bill,paid,row_sum,K] using g

end PolylogExtractors.ChangeCurve.Trial

end

/-! # Restoring the concealed-side and the changed hashes -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}

variable {l d k u : ℕ}

theorem Reader.linear (r : q.Reader d k u) (s : q.Name) (x y : Word q.n) :
    q.H s (x+y) = q.H s x + q.H s y := by
  obtain ⟨H,f,h,_,e⟩ := r.family
  rw [← e s,h.1]

variable (F : q.Result → Word l)

/-- Encode the name, hash and color computed on a single input word. -/
@[expose] def eval (q : Trial) (F : q.Result → Word l) (x : Word q.n) :=
  F ((q.seed x,q.H (q.seed x) x),q.T.G x)

/-- Add the right summand’s hash to the stored hash before encoding. -/
@[expose] def move (q : Trial) (F : q.Result → Word l) (y : Word q.n) (c : q.Result) :=
  F ((c.1.1,c.1.2 + q.H c.1.1 y),c.2)

/-- Recover one report from the disclosed second index and row, preserving equality markers. -/
@[expose] def reveal (q : Trial) (F : q.Result → Word l) (y : q.X) (z : q.Row)
    (i : Fin q.t) : Option (Word l) :=
  if h : (z.1.2 i).isSome then some (q.move F (q.g i y)
    (q.entry z.1 ⟨i,h⟩,z.2 ⟨i,h⟩)) else none

theorem Reader.encode (r : Function.Injective F) (y : Word q.n) :
    Function.Injective (q.move F y) := by
  rintro ⟨⟨s,c⟩,z⟩ ⟨⟨s',c'⟩,z'⟩ h
  obtain ⟨a,b⟩ := Prod.mk.inj (r h)
  obtain ⟨i,g⟩ := Prod.mk.inj a
  change s = s' at i
  subst s'
  exact Prod.ext (Prod.ext rfl (add_right_cancel g)) b

theorem Reader.target (r : q.Reader d k u) (x y : q.X) :
    q.move F (q.r y) (q.target x y) = q.eval F (q.source x y) := by
  simp only [move,Trial.target,hash,actual,eval,source,r.linear]

theorem Reader.reveal (r : q.Reader d k u) (x y : q.X) (i : Fin q.t) :
    q.reveal F y (q.row x y) i =
      if q.changed i x y = q.source x y then none else some (q.eval F (q.changed i x y)) := by
  rw [Trial.reveal]
  split
  · next h =>
    have t : q.changed i x y ≠ q.source x y := by
      intro t
      simp [row,label,t] at h
    rw [ite_eq_right t]
    let o : q.Sites (q.label x y) := ⟨i,h⟩
    change some (q.move F (q.g i y) (q.entry (q.label x y) o,q.tones (q.label x y) x y o)) = _
    rw [actual_entry]
    simp only [o,tones,eval,changed,move,r.linear]
  next h =>
    have t : q.changed i x y = q.source x y := by
      by_contra z
      simp [row,label,z] at h
    rw [ite_eq_left t]

end PolylogExtractors.ChangeCurve.Trial

end

/-! ## The finite error criterion for a single disclosure -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}

variable {l d k u : ℕ} {θ a b ε δ ξ : ℝ}

/-- A finite certificate can be checked without mentioning any particular test. -/
@[expose] def Certified (q : Trial) (l : ℕ) (F : q.Result → Word l) (ξ : ℝ) : Prop :=
  Function.Injective F ∧ ∃ (w h v d k u : ℕ) (θ a b ε δ : ℝ),
    q.Valid w h v ∧ q.Reader d k u ∧ θ = q.M*q.E/(2:ℝ)^l ∧
    0 ≤ θ ∧ θ ≤ 1 ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 < ε ∧
    (∀ z, 0 ≤ z → deficit θ z ≤ a + b*z) ∧
    (2:ℝ)^k ≤ δ*q.M ∧ 1-θ + q.estimate w u a b ε δ ≤ ξ

theorem Certified.flat {F : q.Result → Word l} (e : q.Certified l F ξ)
    (R : q.X → q.X → Fin q.t → Option (Word l))
    (p : ∀ x y i, R x y i = if q.changed i x y = q.source x y then none
      else some (q.eval F (q.changed i x y)))
    (T : q.X → Word q.u → (Fin q.t → Option (Word l)) → Word l → ℝ)
    (t : ∀ j u b z, 0 ≤ T j u b z ∧ T j u b z ≤ 1) :
    avg (fun x => avg fun y =>
      T y (q.obs x y) (R x y) (q.eval F (q.source x y)) - avg (T y (q.obs x y) (R x y))) ≤ ξ := by
  obtain ⟨f,w,h,v,d,k,u,θ,a,b,ε,δ,g,r,o,i,j,m,n,s,z,pay,bound⟩ := e
  let B (y : q.X) (z : q.Row) := T y z.1.1 (q.reveal F y z)
  have c := whole_bill B (fun y => q.move F (q.r y)) (fun y => Reader.encode F f (q.r y))
    (fun _ _ _ => t _ _ _ _) o
  have hq (x y : q.X) : q.reveal F y (q.row x y) = R x y := by
    funext i
    rw [p]
    exact r.reveal F x y i
  have l (x y : q.X) : B y (q.row x y) = T y (q.obs x y) (R x y) := by
    unfold B
    rw [hq]
    rfl
  simp only [l,r.target] at c
  apply le_trans _ bound
  have d := q.K_pos
  rw [avg]
  conv_lhs =>
    arg 1
    arg 2
    ext x
    rw [avg]
  rw [← sum_div]
  change _ / q.K / q.K ≤ _
  rw [div_le_iff₀ d,div_le_iff₀ d]
  exact c.trans ((add_le_add le_rfl (g.estimate r i j m n s z pay)).trans_eq (by ring))

end PolylogExtractors.ChangeCurve.Trial

end

/-! ## Designs independent of both supports, all changes and the observation -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve

open Hybrid

/-- Seed generators, parser, hash family and encoder fixed independently of sources and
substitutions. -/
structure Design (p : Case) (n : ℕ) where
  /-- Number of bits in the raw seed word from which names are parsed. -/
  d : ℕ
  /-- Color width supplied by the second generator. -/
  e : ℕ
  /-- Size of the alphabet of names selecting hashes. -/
  D : ℕ
  /-- Number of hash bits included in each encoded result. -/
  m : ℕ
  /-- Slot capacity used to subdivide each hash fiber in the analysis. -/
  R : ℕ
  /-- First generator providing the raw word for hash selection. -/
  S : Wheel n d
  /-- Second generator providing the color appended to each cell. -/
  T : Wheel n e
  /-- Rule mapping first-seed words to indices of the hash family. -/
  parse : Word d → Fin D
  /-- Family of hashes indexed by the name parsed from the first generator. -/
  H : Fin D → Word n → Word m
  /-- Encode a name, hash value and color as the requested output word. -/
  write : (Fin D × Word m) × Word e → Word p.l

namespace Design
variable {p : Case} {n : ℕ}

/-- Instantiate the counting experiment with indexed supports, substitutions and a joint
observation. -/
@[expose] def run (r : Design p n) (X Y : Word p.k → Word n)
    (f g : Fin p.t → Word p.k → Word n) (A : Word p.k → Word p.k → Word p.obs) : Trial :=
  ⟨n,p.k,p.t,p.obs,p.ρ,r.d,r.e,r.D,r.m,r.R,r.S,r.T,r.parse,r.H,X,Y,f,g,A⟩

/-- Compute both seeds and encode the name, selected hash and color. -/
@[expose] def eval (r : Design p n) (x : Word n) :=
  let s := r.parse (r.S.G x)
  r.write ((s,r.H s x),r.T.G x)

/-- Every trial with injective source tables and admissible observation is certified at error
`ξ`. -/
@[expose] def Sound (r : Design p n) (ξ : ℝ) :=
  ∀ (X Y : Word p.k → Word n), Function.Injective X → Function.Injective Y →
    ∀ (A : Word p.k → Word p.k → Word p.obs), Observed A p.ρ →
    ∀ (f g : Fin p.t → Word p.k → Word n), (r.run X Y f g A).Certified p.l r.write ξ

end Design

end PolylogExtractors.ChangeCurve

end

/-! ## A reversible encoding of each occupied triple -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Ticket

open Hybrid JointCells
variable {b : Ticket}

private theorem combine {a b c d : ℕ} (f : a < c) (g : b < d) :
    a + c*b < c*d := by
  have s := Nat.mul_le_mul_left c (show b+1 ≤ d from g)
  rw [Nat.mul_succ] at s
  omega

private theorem separate {a b c d e : ℕ} (f : a < e) (g : b < e)
    (s : a + e*c = b + e*d) : a = b ∧ c = d := by
  have t := congrArg (· % e) s
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt f,Nat.mod_eq_of_lt g] at t
  subst b
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel s)⟩

/-- Name, hash and color to be packed into one output. -/
abbrev Triple (b : Ticket) := (Fin b.D × Word b.m) × Word b.e

/-- Pack the name into the low bits, followed by hash and color. -/
@[expose] def code (b : Ticket) (y : b.Triple) :=
  y.1.1.val + 2^b.d*(number y.1.2 + 2^b.m*number y.2)

/-- Encode the packed integer in the requested number of binary coordinates. -/
@[expose] def write (b : Ticket) (y : b.Triple) : Word b.p.l :=
  ListCase.unpack b.p.l (b.code y)

theorem Ready.packed (a : b.Ready) (y : b.Triple) : number (b.write y) = b.code y := by
  rw [write,ListCase.unpack_value]
  apply Nat.mod_eq_of_lt
  have t := combine (y.1.1.isLt.trans_le a.D_hi)
    (combine (Place.number_bound y.1.2) (Place.number_bound y.2))
  rw [← pow_add,← pow_add,show b.d+(b.m+b.e) = b.p.l by have := a.sum; omega] at t
  exact t

theorem Ready.write_inj (a : b.Ready) : Function.Injective b.write := by
  rintro ⟨⟨s,x⟩,y⟩ ⟨⟨r,w⟩,z⟩ e
  have t := congrArg number e
  rw [a.packed,a.packed] at t
  obtain ⟨i,j⟩ := separate (s.isLt.trans_le a.D_hi) (r.isLt.trans_le a.D_hi) t
  obtain ⟨u,v⟩ := separate (Place.number_bound x) (Place.number_bound w) j
  change number y = number z at v
  rw [Fin.ext i,Place.inj u,Place.inj v]

/-- Assemble both generators, modular parsing, the restricted hash family and the encoder. -/
@[expose] def Plan.design (a : b.Plan) : Design b.p b.n :=
  ⟨b.d+b.d,b.e,b.D,b.m,2^b.h,a.first,a.second,b.parse,fun s => a.read (b.send s),b.write⟩

end PolylogExtractors.ChangeCurve.Ticket

end

/-! ## The mod reduction and the restricted reader -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Ticket

open Hybrid JointCells
variable {b : Ticket}
namespace Plan
variable (a : b.Plan)
variable (X Y : Word b.p.k → Word b.n)
variable (f g : Fin b.p.t → Word b.p.k → Word b.n)
variable (A : Word b.p.k → Word b.p.k → Word b.p.obs)

include a in
theorem lower (s : Fin b.D) :
    (1-1/(2:ℝ)^b.p.P)/b.D ≤ avg (hit (fun z => b.parse z = s)) := by
  have v : (univ.filter fun z => b.parse z = s) =
      ListCase.residues (b.d+b.d) b.D s.val := by
    ext x
    simp [ListCase.residues,Fin.ext_iff,parse]
  have p : (0:ℝ) < b.D := by exact_mod_cast b.D_pos
  have d : (b.D:ℝ)*2^b.p.P ≤ 2^(b.d+b.d) := by
    have u := a.ok.narrow
    rw [pow_add]
    exact mul_le_mul (by exact_mod_cast a.ok.D_hi)
      (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
  have e : (1:ℝ)/2^(b.d+b.d) ≤ 1/2^b.p.P/b.D := by
    rw [div_div,mul_comm ((2:ℝ)^b.p.P)]
    exact one_div_le_one_div_of_le (by positivity) d
  have j := (abs_le.mp (ListCase.residue_near (n := b.d+b.d) s.isLt)).1
  rw [avg]
  have I : (∑ x, hit (fun z => b.parse z = s) x) = ((ListCase.residues
    (b.d+b.d) b.D s.val).card:ℝ) := by
    rw [← v,← sum_boole]
    refine sum_congr rfl fun z _ => ?_
    by_cases h : b.parse z = s <;> simp [hit,h]
  rw [I,TV.card_real,sub_div]
  linarith only [j,e]

theorem reader : (a.design.run X Y f g A).Reader b.d b.rk b.p.P := by
  refine ⟨⟨a.read,b.send,a.strong,a.ok.inj,fun _ => rfl⟩,?_,a.lower⟩
  change (2:ℝ)^b.d ≤ 2^b.e*b.D
  exact_mod_cast a.ok.D_size

end Plan

end PolylogExtractors.ChangeCurve.Ticket

end

/-! ## Passing the calibrated seed bounds to the finite experiment -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Ticket

open Hybrid JointCells
variable {b : Ticket}
namespace Plan
variable (a : b.Plan)
variable (X Y : Word b.p.k → Word b.n)
variable (f g : Fin b.p.t → Word b.p.k → Word b.n)
variable (A : Word b.p.k → Word b.p.k → Word b.p.obs)

theorem valid (hx : Function.Injective X) (hy : Function.Injective Y)
    (ha : Observed A b.p.ρ) :
    (a.design.run X Y f g A).Valid b.w b.h b.v := by
  refine ⟨hx,hy,ha,a.ok.valid.2.2,?_,a.ok.width,a.ok.law,le_rfl,?_,?_,
    a.ok.ranks.1,a.ok.ranks.2,?_,?_,?_,a.ok.paid,a.ok.colors,b.w_pos,le_rfl,
    a.ok.margin,?_,?_,a.ok.tests⟩
  · change 2 ≤ (2:ℕ)^b.h
    have := a.ok.d_low
    have s : 0 < b.h := by unfold h; positivity
    exact Nat.le_self_pow (by omega) _
  · change 2*b.t+1 ≤ (b.w+2)*(b.t+1)
    rw [add_mul]
    omega
  · change b.w*b.d ≤ b.w^2*b.d
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
  · change b.p.obs ≤ b.main.a
    have c : b.p.obs ≤ b.p.P := by unfold Case.P; omega
    exact c.trans ((Nat.le_add_left _ b.e).trans (a.ok.narrow.trans
      (Nat.le_mul_of_pos_left _ b.w_pos)))
  · intro P
    unfold v
    rw [a.cost]
    exact a.seed.low a.primary P
  · intro P
    unfold v
    rw [a.cost]
    exact Hybrid.seed_fine a.seed a.primary id id P
  · change b.p.obs ≤ b.h
    have c : b.p.obs ≤ b.p.P := by unfold Case.P; omega
    exact c.trans ((Nat.le_add_left _ b.e).trans (a.ok.narrow.trans
      (Nat.le_mul_of_pos_left _ (by omega))))
  change b.w+b.w*b.t ≤ (b.w+2)*(b.t+1)
  rw [add_mul,mul_add,mul_one]
  omega

end Plan

end PolylogExtractors.ChangeCurve.Ticket

end

/-! ## Relating the binary lengths to the alphabet fraction -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Ticket

open Hybrid JointCells
variable {b : Ticket}

theorem Ready.D_scale (a : b.Ready) :
    (b.D:ℝ)*2^b.e = Mesh.num b.p b.E * (2:ℝ)^b.d := by
  have := a.narrow
  rw [D,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc,← pow_add,
    Nat.sub_add_cancel (by omega : b.e ≤ b.d)]

theorem Ready.theta (a : b.Ready) :
    Mesh.theta b.p b.E = (b.D:ℝ)*2^b.m*2^b.e/2^b.p.l := by
  rw [Mesh.theta, E, Nat.cast_pow,Nat.cast_ofNat]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  rw [mul_right_comm (b.D:ℝ),a.D_scale]
  calc
    _ = (Mesh.num b.p b.E:ℝ) * 2^(b.d+b.m+b.e) := by
      rw [show b.d+b.m+b.e = b.p.l by have := a.sum; omega]
      rfl
    _ = _ := by rw [pow_add,pow_add]; ring

theorem Ready.charge (a : b.Ready) :
    (2:ℝ)^b.rk ≤ 1/2^b.p.P * ((b.D:ℝ)*2^b.m) := by
  have h := a.narrow
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity),← pow_add]
  have d : (2:ℝ)^(b.d-b.e) ≤ b.D := by exact_mod_cast b.D_low
  refine le_trans ?_ (mul_le_mul_of_nonneg_right d (by positivity))
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by unfold rk; omega)

theorem Ready.cash (a : b.Ready) : ((2:ℝ)^b.e)^2 ≤ 2^b.p.P := by
  rw [← pow_mul,mul_comm b.e]
  exact pow_le_pow_right₀ (by norm_num) a.deep

theorem Ready.large (a : b.Ready) : (2:ℝ)^b.p.P ≤ b.D :=
  by exact_mod_cast a.depth

end PolylogExtractors.ChangeCurve.Ticket

end

/-! # The slots arising from the incomplete final blocks -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Ticket

open Hybrid JointCells
variable {b : Ticket}

theorem Ready.spare (a : b.Ready) :
    ((2:ℝ)^b.e)^(b.t+5)*(2^b.p.obs*((b.D:ℝ)+1)^b.t)*b.D ≤ 2^b.h := by
  have q : (b.D:ℝ) ≤ 2^b.d := by exact_mod_cast a.D_hi
  have u : (b.D:ℝ)+1 ≤ 2^(b.d+1) := by
    rw [pow_succ]
    linarith only [q,one_le_pow₀ (n:=b.d) (by norm_num : (1:ℝ)≤2)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) u b.t) (by positivity))
    (by positivity)) q (by positivity) (by positivity)).trans ?_
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have r := a.narrow
  have x := b.P_low
  have y : b.p.obs ≤ b.p.P := by unfold Case.P; omega
  have k := Nat.mul_le_mul_left b.t (show b.e+1 ≤ b.d by omega)
  unfold h
  nlinarith only [k,r,y]

theorem Ready.card_identity (a : b.Ready) :
    ((2:ℝ)^b.e)^(b.t+1)*(2^b.p.obs*((b.D:ℝ)*2^b.m)^(b.t+1)) =
      Mesh.theta b.p b.E^(b.t+1)/b.p.ratio * 2^b.p.k := by
  rw [a.theta,Case.ratio,div_pow,mul_pow ((b.D:ℝ)*2^b.m)]
  unfold t
  field_simp

theorem Ready.enough (a : b.Ready) : (2:ℝ)^b.e ≤ b.D*2^b.m := by
  have i : (2:ℝ)^b.e ≤ 2^b.p.P :=
    pow_le_pow_right₀ (by norm_num) (by have := a.deep; omega)
  exact (i.trans a.large).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))

end PolylogExtractors.ChangeCurve.Ticket

end

/-! ## Quantitative precision of the two seed calls -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Ticket

open Hybrid JointCells
variable {b : Ticket}

theorem Ready.color (a : b.Ready) :
    ((2:ℝ)^b.h+1)^(b.w+1) * (b.w * (2*(1/2^b.color.a))) ≤ 1/2^b.e := by
  have w : (b.w:ℝ) ≤ 2^b.w := by exact_mod_cast Nat.lt_two_pow_self.le
  have r : (2:ℝ)^b.h+1 ≤ 2^(b.h+1) := by
    rw [pow_succ]
    linarith only [one_le_pow₀ (n:=b.h) (by norm_num : (1:ℝ) ≤ 2)]
  have h := pow_le_pow_left₀ (by positivity) r (b.w+1)
  refine (mul_le_mul h (mul_le_mul_of_nonneg_right w (by positivity)) (by positivity)
    (by positivity)).trans ?_
  rw [← pow_mul]
  have k : (2:ℝ)^((b.h+1)*(b.w+1)+1+b.w+b.e) ≤ 2^b.color.a :=
    pow_le_pow_right₀ (by norm_num) a.rate
  rw [pow_add,pow_add,pow_succ] at k
  field_simp
  linarith only [k]

theorem Ready.error (a : b.Ready) :
    ((2:ℝ)^b.h)^2*(2*(8*Chart.factor (2*b.t+1)*(1/2^b.main.a))) ≤ 1 := by
  have f : Chart.factor (2*b.t+1) ≤ ((2:ℝ)^(2*b.t+5))^(2*b.t+1) := by
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast (show 2*b.t+1+4 ≤ 2^(2*b.t+5) by
      rw [show 2*b.t+1+4=2*b.t+5 by omega]
      exact Nat.lt_two_pow_self.le)
  have z : (2:ℝ)^(4+2*b.h+(2*b.t+1)*(2*b.t+5)) ≤ 2^b.main.a :=
    pow_le_pow_right₀ (by norm_num) a.rent
  rw [pow_add,pow_add,mul_comm 2 b.h,pow_mul,mul_comm (2*b.t+1),pow_mul] at z
  have l := (mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ (2:ℝ)^4*(2^b.h)^2)).trans z
  field_simp
  linarith only [l]

end PolylogExtractors.ChangeCurve.Ticket

end

/-! ## All observations use the same two seeds and occupancy -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Ticket

open Hybrid JointCells
variable {b : Ticket}
namespace Plan
variable (a : b.Plan)
variable (X Y : Word b.p.k → Word b.n)
variable (f g : Fin b.p.t → Word b.p.k → Word b.n)
variable (A : Word b.p.k → Word b.p.k → Word b.p.obs)

open Mesh

theorem slots :
    let q := a.design.run X Y f g A
    q.E^(q.t+1)*(q.area/q.K) ≤
      (1+2^q.t/q.E)*density b.p b.E + 1/q.E^4 := by
  intro q
  apply Trial.area_price
  · exact one_le_pow₀ (by norm_num)
  · exact a.ok.enough
  · unfold Trial.K Trial.X
    rw [TV.card_real]
    exact a.ok.card_identity
  · rw [show q.R = 2^b.h by rfl,Nat.cast_pow,Nat.cast_ofNat]
    exact a.ok.spare
  · change 0 < (2:ℕ)^b.h
    positivity

theorem estimated {x : ℝ} (lo : 1 ≤ x) (hi : x^2 ≤ 2^b.e) :
    let q := a.design.run X Y f g A
    1-theta b.p b.E + q.estimate b.w b.p.P (fee b.p b.E) (rate b.p b.E)
        (1/x) (1/2^b.p.P) ≤
      answer b.p b.E + Bill.constant b.t (1/b.p.ratio)/x := by
  intro q
  have e : (b.E:ℝ) = q.E := by rw [E,Nat.cast_pow,Nat.cast_ofNat]; rfl
  have feeBound := fee_le b.p b.E_pos
  rw [e] at feeBound
  have r : q.colorFee b.w ≤ 1/q.E := by
    rw [Trial.colorFee,show q.R = 2^b.h by rfl,Nat.cast_pow,Nat.cast_ofNat]
    exact a.ok.color
  have s : (q.R:ℝ)^2*(2*Chart.error (2*q.t+1) q.S) ≤ 1 := by
    rw [show q.R = 2^b.h by rfl,Nat.cast_pow,Nat.cast_ofNat]
    exact a.ok.error
  have k : (b.w:ℝ) = q.E^(4*(q.t+1)) := by rw [w,Nat.cast_pow,e]; rfl
  have c := Bill.total q (b := rate b.p b.E) lo hi a.ok.cash a.ok.large
    (fee_nn b.p b.E) feeBound (density_nn b.p b.E_pos) (density_le b.p b.E_pos)
    (net b.p b.E_pos) (a.slots X Y f g A) r s k
  refine (add_le_add le_rfl c).trans_eq ?_
  rw [answer,value,density,← mul_div_assoc,show q.t = b.t by rfl]
  ring

end Plan

end PolylogExtractors.ChangeCurve.Ticket

end

/-! ## Lifting the test to arbitrary independent input laws -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Design

open Hybrid
variable {p : Case} {n : ℕ} {r : Design p n} {ξ : ℝ}

variable {X Y : Word p.n → Word n} {μ ν : Word p.n → ℝ}
  {R : Word p.n → Word p.n → Fin p.t → Option (Word p.l)}

theorem Sound.right (h : r.Sound ξ) (k : p.k ≤ p.n) (i : Function.Injective X)
    (j : Function.Injective Y) (b : Source μ p.k) (c : Source ν p.k)
    (A : Word p.n → Word p.n → Word p.obs) (hA : Observed A p.ρ) (f g : Changes p.n p.t)
    (w : ∀ x y l, R x y l = if X (f l x)+Y (g l y) = X x+Y y then none
      else some (r.eval (X (f l x)+Y (g l y)))) :
    distance μ ν (fun _ _ => 1) (fun x y => (y,A x y,R x y))
      (fun x y => r.eval (X x+Y y)) ≤ ξ := by
  obtain ⟨T,d,t⟩ := TV.optimal μ ν (fun _ _ => 1) (fun x y => (y,A x y,R x y))
    (fun x y => r.eval (X x+Y y))
  have l : 2^p.k ≤ Fintype.card (Word p.n) := by
    rw [TV.card]
    exact Nat.pow_le_pow_right (by decide) k
  let V := fun x y => T (y,A x y,R x y) (r.eval (X x+Y y)) - avg (T (y,A x y,R x y))
  obtain ⟨P,Q,u,s,e⟩ := Supports.select2 μ ν b c l l V
  rw [← t,TV.score]
  simp only [mul_one]
  apply e.trans
  have fit := h (X ∘ P) (Y ∘ Q) (i.comp u) (j.comp s) (fun x y => A (P x) (Q y))
    (fun z => JointCells.pull_level (hA z) P Q)
      (fun a x => X (f a (P x))) (fun a y => Y (g a (Q y)))
  exact fit.flat (fun x y => R (P x) (Q y)) (fun x y => w (P x) (Q y))
    (fun y z a => T (Q y,z,a)) (fun _ _ _ _ => d _ _)

theorem Sound.both (h : r.Sound ξ) (k : p.k ≤ p.n) (i : Function.Injective X)
    (j : Function.Injective Y) (mode : Mode) (F : p.Map)
    (u : ∀ x y, F (read mode x y) = r.eval (X x+Y y))
    (d : ∀ x y z w, read mode x y = read mode z w ↔ X x+Y y = X z+Y w) :
    p.protects mode F ξ := by
  intro μ ν b c A hA f g
  simp only [changeError,u]
  apply max_le
  · rw [TV.flip]
    have t : (fun y x => r.eval (X x+Y y)) = fun y x => r.eval (Y y+X x) :=
      funext fun _ => funext fun _ => congrArg _ (add_comm _ _)
    rw [t]
    refine h.right k j i c b (fun y x => A x y) (fun z => (hA z).flip) g f ?_
    intro y x l
    simp only [reports,d,u,add_comm (Y _)]
  refine h.right k i j b c A hA f g ?_
  intro x y l
  simp only [reports,d,u]

end PolylogExtractors.ChangeCurve.Design

end

/-! ## The same finite criterion for pairs and sums -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Design

open Hybrid
variable {p : Case} {n : ℕ} {r : Design p n} {ξ : ℝ}

open Disclosure

/-- Apply the design to the concatenated pair or binary sum according to mode. -/
@[expose] def output (mode : Mode) {p : Case} (r : Design p (ambient mode p.n)) : p.Map :=
  fun z => r.eval (first mode p.n z.1 + last mode p.n z.2)

theorem protects (mode : Mode) {p : Case} (r : Design p (ambient mode p.n))
    (h : r.Sound ξ) (b : p.k ≤ p.n) :
    p.protects mode (output mode r) ξ := by
  apply h.both b (first_inj mode _) (last_inj mode _) mode _ _ (read_eq _)
  intro x y
  apply congrArg r.eval
  cases mode
  · rfl
  exact add_zero (x+y)

end PolylogExtractors.ChangeCurve.Design

end

/-! ## Finite security at the limiting value plus an explicit vanishing error -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Ticket

open Hybrid JointCells
variable {b : Ticket}

namespace Plan
open Mesh
variable (a : b.Plan)

theorem sound {x : ℝ} (lo : 1 ≤ x) (hi : x^2 ≤ 2^b.e) :
    a.design.Sound (answer b.p b.E + Bill.constant b.t (1/b.p.ratio)/x) := by
  intro X Y hx hy A ha f g
  obtain ⟨l,u⟩ := theta_range b.p b.E_pos
  have p : 0 < x := by linarith
  exact ⟨a.ok.write_inj,b.w,b.h,b.v,b.d,b.rk,b.p.P,theta b.p b.E,
    fee b.p b.E,rate b.p b.E,1/x,1/2^b.p.P,
    a.valid X Y f g A hx hy ha,a.reader X Y f g A,a.ok.theta,l.le,u,fee_nn _ _,
    rate_nn _ _,by positivity,line b.p b.E_pos,a.ok.charge,a.estimated X Y f g A lo hi⟩

/-- Extractor on input pairs obtained from the plan’s design in the chosen mode. -/
@[expose] def map : b.p.Map := Design.output b.mode a.design

/-- Combined coefficient of grid approximation and finite counting errors above the limiting
profile. -/
@[expose] def slack (t : ℕ) (Λ : ℝ) := 3+3/Λ+Bill.constant t (1/Λ)

theorem accurate {x : ℝ} (lo : 1 ≤ x) (hi : x^2 ≤ 2^b.e) :
    b.p.protects b.mode a.map (limitValue b.t b.p.ratio + slack b.t b.p.ratio / x) := by
  have s := Design.protects b.mode a.design (a.sound lo hi) a.ok.valid.2.1
  have l : x ≤ b.E := by
    rw [E,Nat.cast_pow,Nat.cast_ofNat]
    exact Bill.square lo hi
  have d := ratio_pos b.p
  have y := div_le_div_of_nonneg_left (by positivity : 0 ≤ 3+3/b.p.ratio)
    (by linarith : 0 < x) l
  have c := calibrated b.p b.E_pos
  intro μ ν hμ hν A u f g
  refine (s μ ν hμ hν A u f g).trans ?_
  rw [slack,add_div]
  unfold t
  linarith only [y,c]

end Plan

end PolylogExtractors.ChangeCurve.Ticket

end

/-! ## A single algorithm for both binary input models -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve

open JointCells

/-- Joint seed and strong linear extractor families shared across both input modes. -/
structure Engine where
  /-- Uniform joint generator with high-precision rank bounds for its output predicates. -/
  seed : PreciseSeed
  /-- Positive coefficient bounding the seed length for the strong linear extractor. -/
  C : ℕ
  pos : 1 ≤ C
  /-- Uniform linear extractor family used to hash the combined input. -/
  long : LongRead C

namespace Engine

theorem available : Nonempty Engine := by
  obtain ⟨u⟩ := preciseSeed
  obtain ⟨C,hc,_,b,e,r,Q,s,t⟩ := staggered_reads
  exact ⟨⟨u,C,hc,⟨b,e,r,Q,s,t⟩⟩⟩

variable (H : Engine) (m : Mode) (p : Case)

/-- Combine the case and mode with the construction constants and selected grid exponent. -/
@[expose] def ticket : Ticket := ⟨p,m,H.seed.C,H.C,p.select H.C⟩

/-- The selected parameters meet every seed, hash and comparison requirement. -/
@[expose] def admits : Prop := (H.ticket m p).Ready

/-- Instantiate the common generator and extractor families at an admissible parameter choice. -/
@[expose] def plan (v : H.admits m p) : (H.ticket m p).Plan := ⟨v,H.seed,rfl,H.long⟩

/-- Evaluate the constructed map on admissible cases and return zero otherwise. -/
@[expose] def run : p.Map :=
  if v : H.admits m p then (H.plan m p v).map else fun _ => 0

theorem equation (v : H.admits m p) : H.run m p = (H.plan m p v).map :=
  dite_eq_left v

end Engine

end PolylogExtractors.ChangeCurve

end

/-! ## Pricing the logarithmic cost of a finer approximation -/

section

namespace PolylogExtractors.ChangeCurve

theorem ratio_growth (A C : ℕ) : ∃ B : ℕ, ∀ P Q k : ℕ, 20 ≤ P → 1 ≤ Q → Q ≤ 2*P^2 →
    B*P^5*Q^4*(Nat.clog 2 P)^5 ≤ k → A*(C*P*(1+Nat.clog 2 k))^5*Q^4 ≤ k := by
  let U := 16*A*C^5
  let D := 32*(Nat.clog 2 U+21)+1
  refine ⟨A*C^5*D^5,?_⟩
  intro P Q k hP _ hQ hk
  by_cases h : 32*(Nat.clog 2 U + 20 + Nat.clog 2 P) < Nat.clog 2 k
  · calc
      _ ≤ A*(C*P*(1+Nat.clog 2 k))^5*(2*P^2)^4 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hQ 4)
      _ = U*P^13*(1+Nat.clog 2 k)^5 := by unfold U;ring
      _ ≤ k := growth_far h
  have hp : 1 ≤ Nat.clog 2 P := Nat.clog_pos (by decide) (by omega)
  have hl : 1 + Nat.clog 2 k ≤ D * Nat.clog 2 P := by
    have hh := Nat.le_mul_of_pos_right (Nat.clog 2 U) hp
    unfold D
    nlinarith
  refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left _ hl) 5))) (le_trans (le_of_eq ?_) hk)
  ring

end PolylogExtractors.ChangeCurve

end
