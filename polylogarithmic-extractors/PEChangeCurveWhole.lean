module

public import PEChangeCurveRates

public section
noncomputable section

/-! # The finite estimate in terms of the target ratio -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Bill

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

structure Plan (b : Ticket) where
  ok : b.Ready
  seed : PreciseSeed
  cost : b.J = seed.C
  long : LongRead b.C

theorem Ready.dim (h : b.Ready) : 1 ≤ b.n := by
  have := h.valid.1
  unfold n Disclosure.ambient
  split <;> omega

theorem P_low (b : Ticket) : 20 ≤ b.p.P := by unfold Case.P; omega

theorem Ready.d_low (h : b.Ready) : 1 ≤ b.d := by
  have := h.narrow
  have := b.P_low
  omega

namespace Plan
variable (a : b.Plan)

@[expose] def primary : SeedDomain a.seed.C :=
  ⟨b.main,a.ok.dim,by change 1 ≤ b.d+b.d; have := a.ok.d_low; omega,a.ok.first,
    by rw [← a.cost]; exact a.ok.seed⟩

@[expose] def secondary : SeedDomain a.seed.C :=
  ⟨b.color,a.ok.dim,a.ok.exponent,a.ok.second,by rw [← a.cost]; exact a.ok.dye⟩

@[expose] def first : Wheel b.n (b.d+b.d) :=
  ⟨a.seed.G a.primary,b.main.k,b.main.a,b.main.R,b.main.ρ,a.seed.guarantee a.primary⟩

@[expose] def second : Wheel b.n b.e :=
  ⟨a.seed.G a.secondary,b.color.k,b.color.a,b.color.R,b.color.ρ,a.seed.guarantee a.secondary⟩

@[expose] def request : LongRequest :=
  ⟨⟨b.n,b.rk,b.p.P,a.ok.dim,a.ok.hash,by have := b.P_low; omega⟩,
    a.ok.scale,by change 8*b.p.P ≤ b.rk; have := a.ok.length; omega⟩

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
@[expose] def parse (b : Ticket) (z : Word (b.d+b.d)) : Fin b.D :=
  ⟨number z % b.D,Nat.mod_lt _ b.D_pos⟩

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

abbrev Result (q : Trial) := q.Cell × Word q.e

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
