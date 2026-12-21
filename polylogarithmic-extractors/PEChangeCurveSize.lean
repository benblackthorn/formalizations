module

public import PEChangeCurveWhole

public section
noncomputable section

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

@[expose] def eval (q : Trial) (F : q.Result → Word l) (x : Word q.n) :=
  F ((q.seed x,q.H (q.seed x) x),q.T.G x)

@[expose] def move (q : Trial) (F : q.Result → Word l) (y : Word q.n) (c : q.Result) :=
  F ((c.1.1,c.1.2 + q.H c.1.1 y),c.2)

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

structure Design (p : Case) (n : ℕ) where
  d : ℕ
  e : ℕ
  D : ℕ
  m : ℕ
  R : ℕ
  S : Wheel n d
  T : Wheel n e
  parse : Word d → Fin D
  H : Fin D → Word n → Word m
  write : (Fin D × Word m) × Word e → Word p.l

namespace Design
variable {p : Case} {n : ℕ}

@[expose] def run (r : Design p n) (X Y : Word p.k → Word n)
    (f g : Fin p.t → Word p.k → Word n) (A : Word p.k → Word p.k → Word p.obs) : Trial :=
  ⟨n,p.k,p.t,p.obs,p.ρ,r.d,r.e,r.D,r.m,r.R,r.S,r.T,r.parse,r.H,X,Y,f,g,A⟩

@[expose] def eval (r : Design p n) (x : Word n) :=
  let s := r.parse (r.S.G x)
  r.write ((s,r.H s x),r.T.G x)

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

abbrev Triple (b : Ticket) := (Fin b.D × Word b.m) × Word b.e

@[expose] def code (b : Ticket) (y : b.Triple) :=
  y.1.1.val + 2^b.d*(number y.1.2 + 2^b.m*number y.2)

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
