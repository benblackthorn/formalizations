module

public import PEDirectionIteration

public section
noncomputable section

/-! # Paying for the initial rate by repeated doublings -/

section

namespace PolylogExtractors.Directions

/-- Bernoulli's inequality with the denominator cleared. -/
private theorem doubling (R : ℕ) (hR : 0 < R) : 2 * R^R ≤ (R+1)^R := by
  have e (j : ℕ) : (R+j) * R^j ≤ R * (R+1)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        _ = ((R+j+1) * R) * R^j := by rw [pow_succ']; ring
        _ ≤ ((R+j) * (R+1)) * R^j := Nat.mul_le_mul_right _ (by
          rw [Nat.add_mul (R+j) 1, Nat.mul_add (R+j) R]
          omega)
        _ = ((R+j) * R^j) * (R+1) := by ring
        _ ≤ (R * (R+1)^j) * (R+1) := Nat.mul_le_mul_right _ ih
        _ = _ := by rw [pow_succ (R+1), Nat.mul_assoc]
  apply Nat.le_of_mul_le_mul_left _ hR
  rw [← Nat.mul_assoc, Nat.mul_two]
  exact e R

theorem enough_gain {d n k r m q : ℕ}
    (hk : 0 < k) (hr : k ≤ 2 * r) (pad : m * 2^depth d n k ≤ 3*n)
    (h : (batch d + 1)^depth d n k * r ≤ (2 * batch d)^depth d n k * q) :
    m ≤ q := by
  let R := batch d
  let b := rounds n k
  let s := depth d n k
  have p : 2^b * R^s ≤ (R+1)^s := by
    have e := Nat.pow_le_pow_left (doubling R (batch_pos d)) b
    rw [mul_pow, ← pow_mul R, ← pow_mul (R+1)] at e
    exact e
  have a : m * 2^s ≤ 2^b * r := by
    have e : 6*n ≤ 2^b * (2*r) :=
      (enough_rounds n hk).trans (Nat.mul_le_mul_left _ hr)
    rw [Nat.mul_left_comm] at e
    exact pad.trans (by omega)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (Nat.mul_pos (by decide : 0 < 2) (batch_pos d))
    (n := s))
  calc
    (2*R)^s * m = (m * 2^s) * R^s := by rw [mul_pow]; ring
    _ ≤ (2^b * r) * R^s := Nat.mul_le_mul_right _ a
    _ = (2^b * R^s) * r := Nat.mul_right_comm _ _ _
    _ ≤ (R+1)^s * r := Nat.mul_le_mul_right r p
    _ ≤ _ := h

end PolylogExtractors.Directions

end

/-! ## A path reaching rate nine tenths -/

section

open Module

namespace PolylogExtractors.Directions

variable {d : ℕ} [NeZero d]

/-- The entire list, indexed by the integer encoding of the path. -/
@[expose] def paths (P : Family d) (n m s : ℕ) (b : Fin ((d+2)^s)) :
    Lin n (width m s s) := path P n m s b.val s

theorem paths_reach {n k m s : ℕ} (P : Family d) (h : Expanding P)
    (hm : 0 < m) (pad : n ≤ width m s 0)
    (stop : ∀ r q : ℕ, k ≤ 2*r → (batch d + 1)^s * r ≤ (2 * batch d)^s * q → m ≤ q) :
    DirectionList k (paths P n m s) := by
  intro U hU
  obtain ⟨z, hz, good⟩ := good_path P h hm pad U s le_rfl
  refine ⟨⟨z, hz⟩, ?_⟩
  change 9 * width m s s ≤ 10 * finrank (ZMod 2) (U.map (path P n m s z s))
  rcases good with high | improved
  · exact high
  have a := (width_end m s).le.trans (stop _ _ hU improved)
  exact Nat.mul_le_mul (by decide : 9 ≤ 10) a

end PolylogExtractors.Directions

end

/-! ## The list of projections on the promised inputs -/

section

namespace PolylogExtractors.Directions

variable {d : ℕ} [NeZero d]

/-- Linear maps obtained from every path at the prescribed depth for n and k. -/
@[expose] def maps (P : Family d) (i : Case d) : Fin (count i) → Lin i.n (len i) :=
  paths P i.n (target i.n (depth d i.n i.k)) (depth d i.n i.k)

theorem reaches (P : Family d) (h : Expanding P) (i : Case d) :
    DirectionList i.k (maps P i) := by
  let s := depth d i.n i.k
  let m := target i.n s
  have room : i.n ≤ width m s 0 ∧ width m s 0 ≤ 3*i.n := padding (dyadic_fits i)
  have upper : m * 2^s ≤ 3*i.n := room.2
  have stop (r q : ℕ) (hr : i.k ≤ 2*r)
      (hg : (batch d + 1)^s * r ≤ (2 * batch d)^s * q) : m ≤ q :=
    enough_gain (d := d) (n := i.n) (m := m) (r := r) (q := q) i.hk hr upper hg
  exact paths_reach (n := i.n) (k := i.k) (m := m) (s := s) P h
    (target_pos i.n s) room.1 stop

end PolylogExtractors.Directions

end

/-! ## Running the path evaluator on a bounded code -/

section

namespace PolylogExtractors.Directions

theorem Entries.run {X : Type} {N m n s : X → ℕ} {v : X → ℕ → ℕ}
    {d : ℕ} [NeZero d] {P : Family d} (hp : Entries P)
    (hm : Small N v m) (hs : Small N v s) (h2 : Bounded N (fun x => 2^s x))
    (z : (x : X) → Fin ((d+2)^s x)) (u : (x : X) → Word (n x))
    (pz : Program N v fun x => (z x).val) (pu : Program N v (fun x => number (u x))) :
    Program N v (fun x => number (paths P (n x) (m x) (s x) (z x) (u x))) :=
  hp.loop (n := n) (z := fun x => (z x).val) (u := u) hm hs h2 pz pu

end PolylogExtractors.Directions

end

/-! ## Selecting a projection using n, k, a path code and an input word -/

section

namespace PolylogExtractors.Directions

theorem Entries.onInput {X : Type} {d : ℕ} [NeZero d] {P : Family d} (hp : Entries P)
    (n k s : X → ℕ) (z : (x : X) → Fin ((d+2)^s x))
    (u : (x : X) → Word (n x)) (hk : ∀ x, k x ≤ n x)
    (compute : ∀ v : X → ℕ → ℕ, Small n v n → Small n v k → Small n v s)
    (h2 : Bounded n (fun x => 2^s x))
    (bz : Bounded n (fun x => (z x).val)) :
    Program n (fun x => registers [n x, k x, (z x).val, number (u x)])
      (fun x => number (paths P (n x) (target (n x) (s x))
        (s x) (z x) (u x))) := by
  let v := fun x => registers [n x, k x, (z x).val, number (u x)]
  have sn : Small n v n := ⟨.load (.const 0) (Bounded.self n).fits, .self n⟩
  have bk : Bounded n k := sn.b.of_le hk
  have sk : Small n v k := ⟨.load (.const 1) bk.fits, bk⟩
  have pz : Program n v (fun x => (z x).val) := .load (.const 2) bz.fits
  have pu : Program n v (fun x => number (u x)) := .load (.const 3) (sn.b.word u)
  have ss := compute v sn sk
  have sm := small_target sn ss h2
  exact hp.run (n := n) (s := s) (m := fun x => target (n x) (s x)) sm ss h2 z u pz pu

end PolylogExtractors.Directions

end

/-! ## Assembling the list and its programs at a symbolic depth -/

section

namespace PolylogExtractors.Directions

variable {A d : ℕ}

/-- Output dimension after the scheduled sequence of width halvings. -/
abbrev EndWidth (s : ℕ → ℕ → ℕ) (i : DirectionCase A) :=
  width (target i.n (s i.n i.k)) (s i.n i.k) (s i.n i.k)

/-- Number of paths with d+2 choices at each scheduled step. -/
abbrev Codes (d : ℕ) (s : ℕ → ℕ → ℕ) (i : DirectionCase A) :=
  (d+2)^s i.n i.k

/-- Admissible dimensions, a path index and the binary input to project. -/
abbrev Request (A d : ℕ) (s : ℕ → ℕ → ℕ) :=
  (i : DirectionCase A) × Fin (Codes d s i) × Word i.n

/-- Interpret each path index as a linear projection at the scheduled depth. -/
abbrev Decode [NeZero d] (P : Family d) (s : ℕ → ℕ → ℕ) (i : DirectionCase A) :=
  paths P i.n (target i.n (s i.n i.k)) (s i.n i.k)

/-- A computable schedule can be used both on the original parameters
    and on the file extended by a code and an input word. -/
@[expose] def Schedule (s : ℕ → ℕ → ℕ) : Prop :=
  ∀ {X : Type} {n k : X → ℕ} {v : X → ℕ → ℕ},
    Small n v n → Small n v k → Small n v (fun x => s (n x) (k x))

theorem assemble {C : ℕ} [NeZero d] (P : Family d) (hp : Entries P)
    (s : ℕ → ℕ → ℕ) (ps : Schedule s) (ha : 1 ≤ A) (hc : 1 ≤ C)
    (sizes : ∀ i : DirectionCase A, (∃ j : ℕ, EndWidth s i = 4 * 3^j) ∧
      i.n * i.k^C ≤ EndWidth s i * (2*i.n)^C ∧
      1 ≤ Codes d s i ∧ Codes d s i * i.k^C ≤ (2*i.n)^C)
    (pm : Program (fun i : DirectionCase A => i.n)
      (fun i => registers [i.n, i.k]) (EndWidth s))
    (pc : Program (fun i : DirectionCase A => i.n)
      (fun i => registers [i.n, i.k]) (Codes d s))
    (hgood : ∀ i : DirectionCase A, DirectionList i.k (Decode P s i))
    (h2 : Bounded (fun z : Request A d s => z.1.n)
      (fun z => 2^s z.1.n z.1.k))
    (bz : Bounded (fun z : Request A d s => z.1.n) (fun z => z.2.1.val)) :
    LinearDirections := by
  refine ⟨A, C, ha, hc, EndWidth s, Codes d s, sizes, pm, pc, Decode P s, hgood, ?_⟩
  exact hp.onInput (X := Request A d s) (fun z => z.1.n) (fun z => z.1.k)
    (fun z => s z.1.n z.1.k) (fun z => z.2.1) (fun z => z.2.2)
    (fun z => z.1.hkn) (fun _ hn hk => ps hn hk) h2 bz

end PolylogExtractors.Directions

end

/-! ## Linear directions from dimension expansion -/

section

namespace PolylogExtractors

open Directions

/-- The list and all three of its programs use the same family of grid maps. -/
theorem linearDirections_of_dimensionExpansion (h : Grid.DimensionExpansion) :
    LinearDirections := by
  obtain ⟨d, hd, P, hp, hg⟩ := h
  let _ : NeZero d := ⟨Nat.ne_of_gt hd⟩
  have expand : Expanding (d := d) P := fun w hw => (hg w hw).2.2 (ZMod 2)
  obtain ⟨pm, pr⟩ := sizes_program d
  have comp : Schedule (depth d) := by
    intro X n k v hn hk
    exact small_depth d hn hk
  have factor := bounded_width_factor (d := d) (fun z : Query d => z.1)
    (Bounded.self (fun z : Query d => z.1.n))
  exact assemble (A := Directions.cost d) (C := Directions.cost d) P hp (depth d) comp
    (cost_pos d) (cost_pos d)
    (direction_sizes (d := d)) pm pr (reaches P expand) factor (query_code_bound d)

end PolylogExtractors

end

/-! ## The joint seed and the two cell laws at the improved threshold -/

section

open Classical Finset

namespace PolylogExtractors.Headline

theorem seed : ∃ A, 1 ≤ A ∧ JointSeed A :=
  Vary.jointSeed_of Comparison.advice jointProjectionSelector
    (Directions.extend_pairs (linearDirections_of_dimensionExpansion Grid.expansion))

theorem cells : ∃ A, 1 ≤ A ∧ JointSeed A ∧ JointCells.Construction A := by
  obtain ⟨A,h,s⟩ := seed
  exact ⟨A,h,s,JointCells.construction h s⟩

end PolylogExtractors.Headline

end

/-! ## The target error for a list of changes -/

namespace PolylogExtractors.ListCase

theorem eps_pos (v : ListCase) : 0 < v.eps := by unfold eps; positivity

theorem eps_le_one (v : ListCase) : v.eps ≤ 1 :=
  div_le_self zero_le_one (one_le_pow₀ (by norm_num))

end PolylogExtractors.ListCase

/-! ## The two naming rules for the hash seed -/

section

open Classical Finset
namespace PolylogExtractors.JointChanges.Plan

/-- Target error 2^−b for the list of changed evaluations. -/
abbrev eps (p : Plan) := p.v.eps
/-- Increment `(1−ε)/t` in the target share, with zero for `t = 0`. -/
abbrev increment (p : Plan) := p.v.increment
/-- Excess bit count at the first length above the base length. -/
abbrev slack (p : Plan) := p.v.slack
/-- Target share `1−ε+(1−ε)/t` before rounding or capping at one. -/
abbrev preferred (p : Plan) := p.v.preferred

/-- Seed reset probability 2^(−10B) at exact base length, zero otherwise. -/
@[expose] def τ (p : Plan) (a : Bool) : ℝ :=
  if a = false ∧ p.exactLength then 1/2^(10*p.B) else 0

/-- Fraction of seed values retained, equal to one at the base length. -/
@[expose] def share (p : Plan) (a : Bool) : ℝ :=
  if a then p.keep / (2:ℝ)^p.d else 1

/-- Assign +1 to even seed integers and −1 to odd ones. -/
@[expose] def mark {d : ℕ} (s : Word d) : ℝ :=
  if number s % 2 = 0 then 1 else -1

theorem basic (p : Plan) : 20+p.b+p.obs ≤ p.B := by unfold B scale; omega

theorem Setup.ordered {p : Plan} (h : p.Setup) :
    10*p.B+2 ≤ p.d ∧ p.b+2 ≤ p.d ∧ p.d ≤ p.e ∧ 1000*p.e ≤ p.m := by
  have a := p.basic
  have w := h.width
  unfold u at w
  have e : p.e ≤ p.a₀ :=
    Nat.le_mul_of_pos_left p.e (by omega : 0 < 16*(p.t+1))
  have r := h.room
  unfold Plan.e at *
  omega

end PolylogExtractors.JointChanges.Plan

end

/-! ## Remainder and entropy bounds -/

section

open Classical Finset
namespace PolylogExtractors.JointChanges.Plan

variable {v : Plan}

theorem precision (p : Plan) : 0 < p.δ := by unfold δ; positivity

theorem tiny (p : Plan) : p.δ ≤ 1 :=
  div_le_self zero_le_one (one_le_pow₀ (by norm_num))

theorem eps_pos (p : Plan) : 0 < p.eps := p.v.eps_pos

theorem eps_le_one (p : Plan) : p.eps ≤ 1 := p.v.eps_le_one

namespace Setup

theorem sizes (h : v.Setup) : v.u+1 ≤ v.d ∧ v.d ≤ v.e ∧ v.e ≤ v.m ∧ 1000 ≤ v.m := by
  have a := v.basic
  have u := h.width
  have r := h.ordered
  unfold Plan.u at *
  omega

theorem ent (h : v.Setup) :
    (v.t+1)*v.m + 2*v.b ≤ v.effective+2 ∧
    v.effective+2 < (v.t+1)*(v.m+1) + 2*v.b := by
  have l := h.sizes.2.2.2
  have g : 2*v.b ≤ v.effective+2 := by
    by_contra! d
    simp [m,ListCase.m,Nat.sub_eq_zero_of_le d.le] at l
  have a := Nat.mul_div_le (v.effective+2-2*v.b) (v.t+1)
  have b := Nat.lt_mul_div_succ (v.effective+2-2*v.b) (show 0 < v.t+1 by omega)
  unfold m ListCase.m effective t Plan.b at *
  omega

theorem valid_m_effective (h : v.Setup) : 2*v.m ≤ v.effective := by
  have z := h.ent.1
  have t := Nat.mul_le_mul_right v.m (show 2 ≤ v.t+1 from Nat.succ_le_succ h.changes)
  have b := h.accuracy
  omega

theorem valid_m (h : v.Setup) : 2*v.m ≤ v.k :=
  h.valid_m_effective.trans (Nat.sub_le _ _)

theorem obs_le (h : v.Setup) : v.obs ≤ v.k := by
  have := v.basic
  have := h.sizes
  unfold Plan.u at *
  have := h.valid_m
  omega

theorem effective_add_obs (h : v.Setup) : v.effective + v.obs = v.k :=
  Nat.sub_add_cancel h.obs_le

theorem obs_bound (h : v.Setup) : v.obs + 2*v.b ≤ v.k + 2 := by
  have := h.ent.1
  have := h.effective_add_obs
  omega
end Setup

theorem Setup.eps_bound (h : v.Setup) : v.eps ≤ 1/2 :=
  one_div_le_one_div_of_le (by norm_num)
    (le_self_pow₀ (by norm_num) (Nat.ne_of_gt h.accuracy))

theorem Setup.ranges (h : v.Setup) : v.obs + 2*v.b ≤ v.k+2 ∧ v.slack ≤ v.t ∧
    v.effective+3-2*v.b ≤ (v.t+1)*(v.m+1) ∧
    (v.t+1)*(v.m+1) + 2*v.b = v.effective+3+v.slack := by
  refine ⟨h.obs_bound,?_⟩
  have p := h.ent
  unfold slack ListCase.slack m t effective b at *
  rw [Nat.mul_add, Nat.mul_one] at p ⊢
  omega

end PolylogExtractors.JointChanges.Plan

end
