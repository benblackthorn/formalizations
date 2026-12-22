module

public import PEChangeGrowth

public section
noncomputable section

/-! # The precision hypothesis eventually admits every fixed grid -/

section

open Classical Finset

namespace PolylogExtractors.ChangeCurve.Case
open Ticket
variable {p : Case} {e d C t : ℕ}

theorem basics (p : Case) : 20 ≤ p.P ∧ 1 ≤ p.Q ∧ p.Q ≤ 2*p.P^2 := by
  have hh := Nat.clog_mono_right 2 (show 2*p.n ≤ 4*p.n by omega)
  have h : scale p.n ≤ p.P := by unfold P scale;omega
  have hl : 1 ≤ scale p.n := by unfold scale;omega
  have hρ : p.ρ ≤ p.P := by unfold P;omega
  unfold Q
  have hw := Nat.one_le_pow 2 (scale p.n) hl
  have ha := Nat.pow_le_pow_left h 2
  have hb := Nat.le_self_pow (by decide : 2 ≠ 0) p.P
  exact ⟨by unfold P;omega, by omega,by omega⟩

theorem force (W B : ℕ) (hp : p.Valid)
    (h : (B+2^W)*p.P^5*p.Q^4*(Nat.clog 2 p.P)^5 ≤ p.k) : W ≤ p.P := by
  obtain ⟨hP,hQ,_⟩ := basics p
  have hh := Nat.clog_pos (b:=2) (by decide) (show 1 < p.P by omega)
  have h1 : 0 < p.P^5 := Nat.pow_pos (by omega)
  have h2 : 0 < p.Q^4 := Nat.pow_pos hQ
  have h3 : 0 < (Nat.clog 2 p.P)^5 := Nat.pow_pos hh
  have hw := (Nat.le_add_left (2^W) B).trans ((Nat.le_mul_of_pos_right _ h1).trans
    ((Nat.le_mul_of_pos_right _ h2).trans ((Nat.le_mul_of_pos_right _ h3).trans (h.trans hp.2.1))))
  have hr := (show p.n ≤ 4*p.n by omega).trans (Nat.le_pow_clog (by decide : 1 < 2) _)
  have hi := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hw.trans hr)
  unfold P
  omega

theorem fixed_fits (C t e : ℕ) :
    ∃ B : ℕ, ∀ p : Case, p.Valid → p.t = t →
      B*p.P^5*p.Q^4*(Nat.clog 2 p.P)^5 ≤ p.k →
        e ≤ p.P ∧ (Ticket.mk p .pair 1 C e).fits := by
  let W := (2^e)^(4*(t+1))
  obtain ⟨B,hB⟩ := ratio_growth (W^17) (100*(C+1))
  refine ⟨B+2^W,?_⟩
  intro p hp ht hk
  have hw := force W B hp hk
  have he : e ≤ W := (Nat.lt_two_pow_self (n:=e)).le.trans
    (Nat.le_self_pow (by omega : 4*(t+1) ≠ 0) _)
  obtain ⟨hP,hQ,hPQ⟩ := basics p
  have hf := hB p.P p.Q p.k hP hQ hPQ
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.le_add_right B (2^W))))).trans hk)
  have heq : (Ticket.mk p .pair 1 C e).w = W := by
    change (2^e)^(4*(p.t+1)) = W
    rw [ht]
  refine ⟨he.trans hw,heq.le.trans hw,?_⟩
  rw [heq]
  exact hf

end PolylogExtractors.ChangeCurve.Case

end

/-! ## Polynomial bounds on the public registers -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Ticket

variable {b : Ticket}
theorem Ready.short (a : b.Ready) : b.d ≤ b.p.k := by
  have q := (Case.basics b.p).2.1
  have g := Nat.le_self_pow (by decide : 5 ≠ 0) b.d
  have w := Nat.pow_pos (n := 17) b.w_pos
  have v := Nat.pow_pos (n := 4) q
  exact g.trans ((Nat.le_mul_of_pos_left _ w).trans
    ((Nat.le_mul_of_pos_right _ v).trans a.fits.2))

theorem Ready.small (a : b.Ready) :
    b.p.k ≤ b.p.n ∧ b.p.t ≤ b.p.n ∧ b.p.obs ≤ b.p.n ∧ b.p.ρ ≤ b.p.n ∧ b.p.l ≤ 3*b.p.n := by
  have u := a.valid.2.1
  have v := a.narrow
  have w := a.short
  have z := a.sum
  have y := a.width
  have j : b.p.obs + b.p.ρ ≤ b.p.P := by unfold Case.P; omega
  exact ⟨u,a.slack.trans (w.trans u),by omega,by omega,by omega⟩

theorem Ready.E_small (a : b.Ready) : b.E ≤ b.p.P :=
  (Nat.le_self_pow (by omega : 4*(b.t+1) ≠ 0) b.E).trans a.fits.1

end PolylogExtractors.ChangeCurve.Ticket

end

/-! ## Short programs for variable powers and factorials -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Mesh

variable {X : Type} {n E i j m r k : X → ℕ} {V : X → ℕ → ℕ}

theorem variable_power (a : Small n V r) (b : Small n V k) :
    Program n V (fun x => r x ^ k x) := by
  let st := fun x j => r x ^ j
  have space : Program.Space n k st := by
    apply Program.Space.bound (Fits.shift (a.b.mul b.b))
    intro x j h
    unfold st
    rw [pow_mul]
    exact (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans
      (Nat.pow_le_pow_right (by positivity) h)
  refine Program.loop st b.p b.b (.const 1) space ?_
  exact ((Program.state space).mul (a.up k st).p).agree fun z => (pow_succ _ _).symm

theorem factorial (a : Small n V r) :
    Program n V (fun x => (r x).factorial) := by
  let st := fun (_ : X) j => Nat.factorial j
  have space : Program.Space n r st := by
    apply Program.Space.bound (Fits.shift (a.b.mul a.b))
    intro x j h
    change j.factorial ≤ 2^(r x * r x)
    rw [pow_mul]
    exact (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left
      (h.trans Nat.lt_two_pow_self.le) _).trans
      (Nat.pow_le_pow_right (by positivity) h))
  refine Program.loop st a.p a.b (.const 1) space ?_
  exact (((a.step st).p.add (.const 1)).mul (Program.state space)).agree
    fun z => (Nat.factorial_succ _).symm

end PolylogExtractors.ChangeCurve.Mesh

end

/-! ## Computing the mesh with nonnegative integer registers -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Mesh

variable {X : Type} {n E i j m r k : X → ℕ} {V : X → ℕ → ℕ}

theorem packet_prog (u : Small n V E) (v : Small n V r) (a : Small n V k) :
    Program n V (fun x => packets (E x) (r x) (k x)) :=
  ((factorial (u.power 6)).div (factorial a)).mul
    ((variable_power u ((u.power 6).sub a)).mul (variable_power v a))

theorem normalizer_prog (u : Small n V E) (v : Small n V r) :
    Program n V (fun x => normalizer (E x) (r x)) := by
  let U := (u.power 6).add (.const 1)
  exact Program.rangeSum (q:=fun x => packets (E x) (r x)) U
    (packet_prog (u.ix _) (v.ix _) U.index)

theorem numerator_prog (u : Small n V E) (v : Small n V i) (a : Small n V r) :
    Program n V (fun x => numerator (E x) (i x) (r x)) := by
  let U := (u.power 6).add (.const 1)
  apply Program.rangeSum (q:=fun x k =>
    (i x*r x - E x^2*k)*packets (E x) (r x) k) U
  exact (((v.mul a).ix _).sub (((u.power 2).ix _).mul U.index)).p.mul
    (packet_prog (u.ix _) (a.ix _) U.index)

theorem failed_prog (u : Small n V E) (a : Small n V i) (b : Small n V j)
    (c : Small n V m) (q : Small n V r) :
    Program n V (fun x => if accepts (E x) (i x) (j x) (m x) (r x) then 0 else 1) := by
  let f := numerator_prog u a q
  let g := ((u.mul c).add (b.mul q)).p.mul (normalizer_prog u q)
  refine (f.chooseLE g (.const 0) (.const 1)).agree fun x => ?_
  unfold accepts
  split <;> simp_all

end PolylogExtractors.ChangeCurve.Mesh

end

/-! ## Scanning failed tests in polynomial time and space -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Mesh

variable {X : Type} {n E i j m r k : X → ℕ} {V : X → ℕ → ℕ}

theorem line_prog (u : Small n V E) (a : Small n V i) (b : Small n V j)
    (c : Small n V m) :
    Program n V (fun x => if good (E x) (i x) (j x) (m x) then 0 else 1) := by
  let U := (u.power 3).add (.const 1)
  let f (x : X) (r : ℕ) := if accepts (E x) (i x) (j x) (m x) r then 0 else 1
  have g := Program.rangeSum (q:=f) U (failed_prog (u.ix _) (a.ix _) (b.ix _) (c.ix _) U.index)
  refine (g.branch (.const 0) (.const 1)).agree fun x => ?_
  have e : (∑ r ∈ range (E x ^ 3 + 1), f x r) = 0 ↔ good (E x) (i x) (j x) (m x) := by
    rw [sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
    simp [f,good]
  rw [ite_congr (propext e) (fun _ => rfl) (fun _ => rfl)]

theorem height_prog (u : Small n V E) (a : Small n V i) (b : Small n V j) :
    Program n V (fun x => height (E x) (i x) (j x)) :=
  Program.rangeSum (q:=fun x m => if good (E x) (i x) (j x) m then 0 else 1)
    (u.power 3) (line_prog (u.ix _) (a.ix _) (b.ix _) (u.power 3).index)

/-- The grid radix and four score parameters are computable from registers and polynomially
bounded. -/
structure Inputs (n : X → ℕ) (V : X → ℕ → ℕ) (p : X → Case) (E : X → ℕ) : Prop where
  radix : Small n V E
  k : Small n V (fun x => (p x).k)
  u : Small n V (fun x => (p x).obs)
  l : Small n V (fun x => (p x).l)
  t : Small n V (fun x => (p x).t)

variable {p : X → Case}

theorem Inputs.score (h : Inputs n V p E) (a : Small n V i) (b : Small n V j) :
    Program n V (fun x => Mesh.score (p x) (E x) (i x) (j x)) := by
  let t := h.t.add (.const 1)
  have v := ((h.radix.sub a).add (b.add (.const 1))).p
  have c := (v.mul h.k.shift).mul (variable_power h.radix t)
  have s := ((height_prog h.radix a b).add (.const 1)).mul h.u.shift
  refine (c.add ((s.mul (h.l.mul t).shift).mul (variable_power a t))).agree ?_
  intro x
  rw [Mesh.score,pow_mul]

end PolylogExtractors.ChangeCurve.Mesh

end

/-! ## Running the finite minimization on the input parameters -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Mesh

variable {X : Type} {n E i j m r k : X → ℕ} {V : X → ℕ → ℕ}

variable {p : X → Case}

theorem Inputs.scoreAt (h : Inputs n V p E) (a : Small n V r) :
    Program n V (fun x => Mesh.scoreAt (p x) (E x) (r x)) :=
  h.score ((a.mod h.radix).add (.const 1)) (a.div h.radix)

theorem Inputs.up (h : Inputs n V p E) (r : X → ℕ) (st : X → ℕ → ℕ) :
    Inputs (fun z : Steps r => n z.1) (Program.localFile V r st)
      (fun z => p z.1) (fun z => E z.1) :=
  ⟨h.radix.up r st,h.k.up r st,h.u.up r st,h.l.up r st,h.t.up r st⟩

theorem Inputs.chosen (h : Inputs n V p E) :
    Small n V (fun x => Mesh.chosen (p x) (E x)) := by
  let r x := columns (E x)
  have c : Small n V r := (h.radix.mul (h.radix.add (.const 1))).sub (.const 1)
  let st x j := scan (Mesh.scoreAt (p x) (E x)) j
  have space : Program.Space n r st :=
    Program.Space.poly c.b fun _ j hj => (scan_le _ j).trans hj
  refine ⟨Program.loop st c.p c.b (.const 0) space ?_, c.b.of_le fun _ => scan_le _ _⟩
  have H := h.up r st
  have prev : Small (fun z : Steps r => n z.1) (Program.localFile V r st)
      (fun z => st z.1 z.2.val) :=
    ⟨Program.state space,(c.b.pull Sigma.fst).of_le fun z => (scan_le _ _).trans z.2.isLt.le⟩
  let here := (c.step st).add (.const 1)
  refine ((H.scoreAt here).chooseLE (H.scoreAt prev) here.p prev.p).agree fun z => ?_
  unfold st
  conv_rhs => rw [scan]

theorem Inputs.num (h : Inputs n V p E) : Small n V (fun x => Mesh.num (p x) (E x)) :=
  (h.chosen.mod h.radix).add (.const 1)

end PolylogExtractors.ChangeCurve.Mesh

end

/-! ## Uniform arithmetic on profiles -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve

/-- All six case parameters are computable from the registers and polynomially bounded. -/
structure Port {X : Type} (N : X → ℕ) (V : X → ℕ → ℕ) (p : X → Case) : Prop where
  dim : Small N V (fun x => (p x).n)
  src : Small N V (fun x => (p x).k)
  steps : Small N V (fun x => (p x).t)
  obs : Small N V (fun x => (p x).obs)
  rank : Small N V (fun x => (p x).ρ)
  width : Small N V (fun x => (p x).l)

namespace Port
variable {X : Type} {N : X → ℕ} {V : X → ℕ → ℕ} {p : X → Case}

theorem ix (h : Port N V p) (r : X → ℕ) :
    Port (fun z : Steps r => N z.1) (Program.indexed V r) (fun z => p z.1) :=
  ⟨h.dim.ix _,h.src.ix _,h.steps.ix _,h.obs.ix _,h.rank.ix _,h.width.ix _⟩

theorem P (h : Port N V p) : Small N V (fun x => (p x).P) :=
  (((Small.const 20).add (((Small.const 4).mul h.dim).clog (by decide : 1<2))).add h.obs).add h.rank

theorem Q (h : Port N V p) : Small N V (fun x => (p x).Q) :=
  h.rank.add (h.dim.scale.power 2)

theorem length (h : Port N V p) (C : ℕ) :
    Small N V (fun x => 100*(C+1)*(p x).P*(1+Nat.clog 2 (p x).k)) :=
  ((Small.const _).mul h.P).mul ((Small.const 1).add (h.src.clog (by decide : 1<2)))

theorem width_power (h : Port N V p) {i : X → ℕ} (u : Small N V i) :
    Program N V (fun x => (2^i x)^(4*((p x).t+1))) :=
  u.shift.exp ((Small.const 4).mul (h.steps.add (.const 1)))

end Port

end PolylogExtractors.ChangeCurve

end

/-! ## Choosing the accuracy at run time -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Port

variable {X : Type} {N : X → ℕ} {V : X → ℕ → ℕ} {p : X → Case} {H : Engine} {m : Mode}

theorem test (h : Port N V p) (C : ℕ) {i : X → ℕ} (u : Small N V i) :
    Program N V (fun x => if (Ticket.mk (p x) .pair 1 C (i x)).fits then 1 else 0) := by
  have w := h.width_power u
  have a := ((w.power 17).mul ((h.length C).power 5).p).mul (h.Q.power 4).p
  have s := a.chooseLE h.src.p (.const 1) (.const 0)
  refine (w.chooseLE h.P.p s (.const 0)).agree fun x => ?_
  simp only [Ticket.fits,Ticket.w,Ticket.E,Ticket.d,Ticket.t]
  split <;> rename_i ha <;> simp [ha]

theorem select (h : Port N V p) (C : ℕ) :
    Small N V (fun x => (p x).select C) := by
  let f (x : X) (i : ℕ) := if (Ticket.mk (p x) .pair 1 C (i+1)).fits then 1 else 0
  refine ⟨Program.rangeSum (q := f) h.P ((h.ix _).test C (h.P.index.add (.const 1))),
    h.P.b.of_le fun x => ?_⟩
  have i : (∑ j ∈ range (p x).P, f x j) ≤ ∑ _ ∈ range (p x).P, 1 :=
    sum_le_sum fun _ _ => by unfold f; split <;> omega
  simp only [sum_const,card_range,smul_eq_mul,mul_one] at i
  exact i

theorem radix (h : Port N V p) (u : ∀ x, H.admits m (p x)) :
    Small N V (fun x => (H.ticket m (p x)).E) :=
  ⟨(h.select H.C).shift,h.P.b.of_le fun x => Ticket.Ready.E_small (u x)⟩

theorem batch (h : Port N V p) (u : ∀ x, H.admits m (p x)) :
    Small N V (fun x => (H.ticket m (p x)).w) :=
  ⟨h.width_power (h.select H.C),h.P.b.of_le fun x => (Ticket.Ready.fits (u x)).1⟩

theorem names (h : Port N V p) (u : ∀ x, H.admits m (p x)) :
    Program N V (fun x => (H.ticket m (p x)).D) := by
  have y : Mesh.Inputs N V p (fun x => (H.ticket m (p x)).E) :=
    ⟨h.radix u,h.src,h.obs,h.width,h.steps⟩
  exact y.num.p.mul ((h.length H.C).sub (h.select H.C)).shift

end PolylogExtractors.ChangeCurve.Port

end

/-! ## Computing both calls in the joint seed program -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Port

variable {X : Type} {N : X → ℕ} {V : X → ℕ → ℕ} {p : X → Case} {H : Engine} {m : Mode}

theorem seed_call (a : PreciseSeed) (i : X → SeedDomain a.C)
    (hn : Small N V (fun x => (i x).val.n)) (hk : Small N V (fun x => (i x).val.k))
    (ha : Small N V (fun x => (i x).val.a)) (hd : Small N V (fun x => (i x).val.d))
    (hR : Small N V (fun x => (i x).val.R)) (hρ : Small N V (fun x => (i x).val.ρ))
    {z : (x : X) → Word (i x).val.n} (hz : Program N V (fun x => number (z x))) :
    Program N V (fun x => number (a.G (i x) (z x))) := by
  refine a.program.runComputed (fun x => ⟨i x,z x⟩) hn.b 7 ?_ ?_
  · intro j
    match j with
    | 0 => exact hn.p
    | 1 => exact hk.p
    | 2 => exact ha.p
    | 3 => exact hd.p
    | 4 => exact hR.p
    | 5 => exact hρ.p
    | 6 => exact hz
    | j+7 => exact .const 0
  intro x j hj
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' hj
  rfl

variable (h : Port N V p) (u : ∀ x, H.admits m (p x))
  {z : (x : X) → Word (Disclosure.ambient m (p x).n)}
include h

theorem primary (j : Program N V (fun x => number (z x))) :
    Program N V (fun x => number ((H.plan m (p x) (u x)).first.G (z x))) := by
  have w := h.batch u
  have d := h.length H.C
  have k := ((w.power 2).mul d).mul (h.Q.power 2)
  have g := h.Q.mul (((Small.const 2).mul w).clog (by decide : 1<2))
  exact seed_call H.seed (fun x => (H.plan m (p x) (u x)).primary)
    (Disclosure.ambient_cost h.dim m) k (w.mul d) (d.add d)
    (((Small.const 2).mul h.steps).add (.const 1)) g (z := z) j

theorem secondary (j : Program N V (fun x => number (z x))) :
    Program N V (fun x => number ((H.plan m (p x) (u x)).second.G (z x))) := by
  have w := h.batch u
  have d := h.length H.C
  have k := ((w.power 16).mul (d.power 5)).mul (h.Q.power 4)
  have g := ((Small.const 2).mul w).clog (by decide : 1<2)
  have r := (((w.power 2).mul (d.power 2)).mul (h.Q.power 2)).mul g
  exact seed_call H.seed (fun x => (H.plan m (p x) (u x)).secondary)
    (Disclosure.ambient_cost h.dim m) k ((w.power 2).mul d) (h.select H.C)
    ((w.add (.const 2)).mul (h.steps.add (.const 1))) r (z := z) j

end PolylogExtractors.ChangeCurve.Port

end
