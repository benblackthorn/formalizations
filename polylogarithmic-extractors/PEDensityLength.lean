module

public import PEDensePrice

public section
noncomputable section

/-! # Replacing all equations in the factorial moment -/

section

namespace PolylogExtractors.Dense.Cells
open Finset Classical JointCells JointCells.Frame Ordered

variable {p : CellCase} {q : Frame p .sum} {t R G k : ℕ} {j : ℕ}
  {A : Obs p} {w : p.Row .sum → ℝ}

theorem Room.increment (h : Room q t R G k) {c : Word p.k₂ → Word t}
    (o : OnParts c A p.ρ) (hw : Weight w)
    (k : Fin (j+1)) (v : j+1 ≤ p.H) :
    |avg (q.stage A w (j+1) (k.val+1)) - avg (q.stage A w (j+1) k.val)| ≤ ε p ^ 2 := by
  rw [stage_group _ _ _ _ h.small]
  refine address_sum (q:=q) h.kH h.big h.strength v
    (fun s i t b => avg (q.ticket A w s i k t b)) ?_
  intro s i t b
  exact h.ticket (Nat.le_of_succ_le v) hw s i k t b o

end PolylogExtractors.Dense.Cells

end

/-! ## All moments in the disclosure cell law -/

section

namespace PolylogExtractors.Dense.Cells
open Classical JointCells JointCells.Frame

variable {p : CellCase} {q : Frame p .sum} {t R G k : ℕ} {A : Obs p}

theorem Room.law (h : Room q t R G k) (wide : 2*p.precision ≤ q.key.d) (f : q.Fresh)
    {c : Word p.k₂ → Word t} (o : OnParts c A p.ρ) : Law p .sum A (q.hits A) q.keep := by
  refine law_of_increments (A:=A) h.kH h.small wide f ?_
  intro j w hw l v
  exact h.increment o hw l v

theorem Room.represents (h : Room q t R G k) (wide : 2*p.precision ≤ q.key.d)
    (f : q.Fresh) {c : Word p.k₂ → Word t} (o : OnParts c A p.ρ) :
    Represents p .sum A (distance (fair p.k₁) (fair p.k₂) (fun _ _ => 1)
      (fun x y => (p.tag .sum y,A x y)) (fun x y => q.run (x,y))) :=
  ⟨_,_,h.law wide f o, q.exact_distance A h.small⟩

end PolylogExtractors.Dense.Cells

end

/-! ## The reciprocal map realizes the dense cell law -/

section

namespace PolylogExtractors.Dense.Cells
open JointCells JointCells.Layout

variable {γ : ℝ} {p : CellCase} {a : Supply} {G R : ℕ}

theorem Fits.works (h : Fits γ a.C G R p) :
    cellWorks γ p (a.box h.shape R).run := by
  refine ⟨h.shape.available,?_⟩
  intro X Y A c ho
  let b := a.box h.shape R
  have hd : 2*p.precision ≤ d p :=
    (Nat.mul_le_mul_right _ (by decide : 2 ≤ 50000)).trans (big p)
  have r : Room (b.frame X Y) (Dense.width γ p.n) R G (target p.n G) :=
    ⟨h.cost,rfl,h.width,fun _ _ _ => rfl,rfl,le_refl _,h.shape.available,h.shape.four,
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans hd,le_refl _⟩
  exact r.represents hd (b.sum_fresh X Y) ho

end PolylogExtractors.Dense.Cells

end

/-! ## Dense sum cells with a disclosed label and all observation levels -/

section

namespace PolylogExtractors.Dense
open Classical Cells

theorem dense_cells {γ : ℝ} (hγ : 0 < γ) : cells γ := by
  obtain ⟨a⟩ := supplied staggered_reads
  obtain ⟨G,h⟩ := margins hγ
  have hg := h.big
  obtain ⟨R,n₀,hs⟩ := Binary.size G (by omega)
  let b := Cells.const a.C G n₀
  have pos : 1 ≤ b := by
    have hG : 0 < G := by omega
    change 0 < b
    unfold b Cells.const
    positivity
  let f (i : cellDomain γ b) := make_fits a.hc h hs i
  refine ⟨b,pos,fun i => (a.box (f i).shape R).run,fun i => (f i).works (a:=a),?_⟩
  exact Cells.run (X:=Calls (fun i : cellDomain γ b => i.val.n)) a (fun z => z.1.val)
    (fun z => f z.1) (fun z => z.2.1) (fun z => z.2.2)

end PolylogExtractors.Dense

end

/-! ## The finite profile sandwich for a dense disclosed summand -/

section

namespace PolylogExtractors.Density
open Classical Finset PolylogExtractors.Dense JointCells Maximum

variable {γ : ℝ} {C : ℕ} {p : CellCase}

theorem lower (a : p.k₁ ≤ p.n) (d : p.k₂ ≤ p.n)
    (f : p.u+p.r ≤ p.small) : ProfileBound p := by
  intro F
  obtain ⟨μ,ν,g,e,h,_,w⟩ := Shortfall.profile (p:=p.toContext) (mode:=.sum) a d f F
  refine ⟨μ,ν,g,e,h,?_⟩
  simpa only [profile, JointCells.Profile, volume, Mode.sum, Mode.pair, Bool.true_eq_false,
    ite_false, add_zero] using w

theorem curve_case (hc : 1 ≤ C) (i : CurveCases γ C) :
    i.val.H < i.val.lack .sum := by
  obtain ⟨_,a,_,_,u,_,v⟩ := i.property
  let p := i.val
  have hl : p.H^2 ≤ p.k₁ :=
    ((Nat.le_mul_of_pos_right _ (show 0 < scale p.n + p.u + p.r by unfold scale;omega)).trans
      (Nat.le_add_right _ _)).trans ((Nat.le_mul_of_pos_left _ hc).trans v)
  have e : p.H < p.H^2 := by
    rw [sq]
    exact lt_of_lt_of_le (show p.H < 2*p.H by change 4 ≤ p.H at u;omega)
      (Nat.mul_le_mul_right _ (le_trans (by decide) u))
  change 2*p.k₁ ≤ p.n at a
  change p.H < p.n - p.k₁ + p.u
  omega

theorem curve (h : 0 < γ) : Curve γ := by
  obtain ⟨C,hc,F,w,r⟩ := dense_cells h
  let t : CurveCases γ C → cellDomain γ C := fun i =>
    ⟨i.val,i.property.1,i.property.2.1,i.property.2.2.1,i.property.2.2.2.1,
      i.property.2.2.2.2.1,i.property.2.2.2.2.2.2⟩
  refine ⟨C,hc,fun i => F (t i),?_,?_⟩
  · intro i
    obtain ⟨_,a,d,_,u,h₂,_⟩ := i.property
    have x : i.val.k₁ ≤ i.val.n := by omega
    have v := w (t i)
    exact ⟨v.1,from_cells v x d u h₂ (curve_case hc i),lower x d v.1⟩
  exact r.lift (fun z : Calls (fun i : CurveCases γ C => i.val.n) => ⟨t z.1,z.2⟩)
    0 (.self _) (fun _ _ => rfl)

end PolylogExtractors.Density

end

/-! ## Absorbing the fixed number of moments -/

section

namespace PolylogExtractors.Density
open Classical Finset PolylogExtractors.Dense JointCells Maximum

variable {γ : ℝ} {C : ℕ}

/-- Entropy coefficient absorbing the quadratic cost of `2^38` factorial moments. -/
abbrev budget (C : ℕ) := C*(2^38)^2

theorem two (h : 1 ≤ C) : 2 ≤ budget C :=
  (show 2 ≤ (2:ℕ)^38 by decide).trans
    ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ h))

theorem covers (i : LengthCases γ (budget C)) :
    C*cellCharge (fixed i.val) ≤ i.val.k₁ := by
  refine le_trans ?_ i.property.2.2.2.2
  change C*((2^38)^2*(scale i.val.n+i.val.u+i.val.r) + 2^38*i.val.ρ) ≤ _
  rw [show budget C*(scale i.val.n+i.val.u+i.val.r+i.val.ρ) =
    C*((2^38)^2*(scale i.val.n+i.val.u+i.val.r) + (2^38)^2*i.val.ρ) by
      unfold budget;ring]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (by decide : (2:ℕ)^38 ≤ (2^38)^2)) _)

/-- Convert a length request into a profile request with `2^38` moments. -/
@[expose] def insert (i : LengthCases γ (budget C)) : CurveCases γ C :=
  ⟨fixed i.val,i.property.1,i.property.2.1,i.property.2.2.1,i.property.2.2.2.1,
    by exact (show 4 ≤ (2:ℕ)^38 by decide),by exact (show 4 ∣ (2:ℕ)^38 by decide),covers i⟩

theorem fit (h : 0 < γ) (hc : 1 ≤ C) (i : LengthCases γ (budget C)) :
    i.val.u+i.val.r+24 ≤ i.val.small ∧ i.val.ρ ≤ i.val.n := by
  obtain ⟨_,a,_,d,hb⟩ := i.property
  have e := ordered h a d
  have s := (Nat.mul_le_mul_right _ (two hc)).trans hb
  unfold scale at s
  unfold Context.small
  omega

end PolylogExtractors.Density

end

/-! ## No extra bit is possible at a deficit of at least four -/

section

namespace PolylogExtractors.Density
open Classical Finset PolylogExtractors.Dense JointCells Maximum

variable {p : Context} {m : Mode} {r l : ℕ} {ε : ℝ}

theorem obstruction (a : p.k₁ ≤ p.n) (d : p.k₂ ≤ p.n)
    (fit : p.u+r+24 ≤ p.small) (lack : 4 ≤ p.lack m)
    (hs : (2:ℝ)^(r+2)*ε^2 = 1) (hm : p.length m r < l)
    (F : Word p.n → Word p.n → Word l) :
    ∃ μ ν, ∃ f : Word p.n → Word p.u,
      Source μ p.k₁ ∧ Source ν p.k₂ ∧ ε < Shortfall.adv m μ ν (fun x _ => f x) F := by
  have top : p.optimalBits m r = p.length m r := by
    simp only [Context.optimalBits,Context.bonus]
    split_ifs <;> omega
  have regular : ¬ Shortfall.exceptional p m r := by
    intro t
    have := t.1
    omega
  obtain ⟨μ,ν,f,hμ,hν,_,u⟩ :=
    Shortfall.unrestricted a d fit hs (top.trans_lt hm) regular F
  exact ⟨μ,ν,f,hμ,hν,u⟩

theorem limit {q : Goal} (a : 2*q.k₁ ≤ q.n) (b : q.k₂ ≤ q.n)
    (fit : q.u+q.r+24 ≤ q.small) : Limit q := by
  have lack : 4 ≤ q.lack .sum := by
    change 4 ≤ q.n - q.k₁ + q.u
    unfold Context.small at fit
    omega
  intro l ε _ hs hm F
  exact obstruction (by omega : q.k₁ ≤ q.n) b fit lack hs hm F

end PolylogExtractors.Density

end

/-! ## Supplying the fixed precision register between input parameters and data -/

section

namespace PolylogExtractors.Density
open Classical

variable {X : Type} {N a b c d e f x y : X → ℕ}

theorem plug (B : ℕ)
    (ha : Fits N a) (hb : Fits N b) (hc : Fits N c)
    (hd : Fits N d) (he : Fits N e) (hx : Fits N x) (hy : Fits N y)
    (P : Program N
      (fun i => registers [N i,a i,b i,c i,d i,e i,B,x i,y i]) f) :
    Program N (fun i => registers [N i,a i,b i,c i,d i,e i,x i,y i]) f := by
  refine P.runComputed id (.self _) 9 ?_ ?_
  · intro j
    match j with
    | 0 => exact Program.reg 0 (fun _ => rfl) (Bounded.self N).fits
    | 1 => exact Program.reg 1 (fun _ => rfl) ha
    | 2 => exact Program.reg 2 (fun _ => rfl) hb
    | 3 => exact Program.reg 3 (fun _ => rfl) hc
    | 4 => exact Program.reg 4 (fun _ => rfl) hd
    | 5 => exact Program.reg 5 (fun _ => rfl) he
    | 6 => exact .const B
    | 7 => exact Program.reg 6 (fun _ => rfl) hx
    | 8 => exact Program.reg 7 (fun _ => rfl) hy
    | _+9 => exact .const 0
  intro _ i hi
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' hi
  rfl

end PolylogExtractors.Density

end

/-! ## A single half-integral length program and the arbitrary-map converse -/

section

namespace PolylogExtractors.Density
open Classical Finset PolylogExtractors.Dense JointCells Maximum

variable {γ : ℝ}

theorem length (h : 0 < γ) : Length γ := by
  obtain ⟨C,hc,F,u,r⟩ := curve h
  let I := LengthCases γ (budget C)
  refine ⟨budget C,le_trans (by decide) (two hc),fun i => F (Density.insert i),?_,?_⟩
  · intro i
    have a := (fit h hc i).1
    refine ⟨a,?_,limit i.property.2.1 i.property.2.2.1 a⟩
    intro ε he hs μ ν hμ hν c A hA
    have l := (u (Density.insert i)).2.1 false (by simp) μ ν hμ hν c A hA
    exact l.trans (exact_bound (p:=i.val) he hs)
  let X := Calls (fun i : I => i.val.n)
  let N (x : X) := x.1.val.n
  let π : X → Calls (fun i : CurveCases γ C => i.val.n) := fun x => ⟨Density.insert x.1,x.2⟩
  let k := Bounded.self N
  have a (x : X) : x.1.val.k₁ ≤ N x := by
    have := x.1.property.2.1
    unfold N
    omega
  have b (x : X) : x.1.val.u + x.1.val.r + 24 ≤ N x :=
    (fit h hc x.1).1.trans ((min_le_left _ _).trans (a x))
  refine plug (N:=N) (f:=fun x => number (F (Density.insert x.1) x.2)) (2^38)
    (k.of_le (f:=fun x => x.1.val.k₁) a).fits
    (k.of_le (f:=fun x => x.1.val.k₂) (fun x => x.1.property.2.2.1)).fits
    (k.of_le (f:=fun x => x.1.val.u) (fun x => by have := b x;omega)).fits
    (k.of_le (f:=fun x => x.1.val.ρ) (fun x => (fit h hc x.1).2)).fits
    (k.of_le (f:=fun x => x.1.val.r) (fun x => by have := b x;omega)).fits
    (k.word fun x => x.2.1) (k.word fun x => x.2.2) ?_
  exact r.lift π 0 k (fun _ _ => rfl)

end PolylogExtractors.Density

end
