module

public import PEHonestMean
public import PEInstReport
import PEProofs

public section
noncomputable section

/-! # A nonconstant partition and two different kinds of changed report -/

section

namespace PolylogExtractors.Inst.Lists
open Classical Finset PolylogExtractors.Dense Dense.Binary

variable {n t l : ℕ}

/-- The first bit of y decides between the identity and a constant map. -/
abbrev color (y : Word n) : Word (Dense.width gap n) := fun _ => bits y 0

/-- Preserve the right word on the zero color class and erase it elsewhere. -/
abbrev alter (y : Word n) : Word n := if color y = 0 then y else 0

theorem rational (v : View) (i : Word (Dense.width gap n)) :
    Dense.Seed.RationalOn v 2 {y : Word n | color y = i} alter := by
  let S := {y : Word n | color y = i}
  let g : Word n → Word n := if i = 0 then id else (fun _ => 0)
  have h : Dense.Seed.RationalOn v 2 S g := by
    unfold g
    split
    · exact Expanded.identity _ _ (by decide)
    exact Expanded.constant _ _ _
  obtain ⟨f,d,u⟩ := h
  refine ⟨f,d,?_⟩
  intro y hy
  have e : color y = i := hy
  have w : alter y = g y := by unfold alter g;rw [e];split <;> rfl
  rw [w]
  exact u y hy

/-- Coordinate vector at position `j`, zero if `j` is out of range. -/
abbrev unit (n j : ℕ) : Word n := fun i => if i.val = j then 1 else 0

/-- Flip coordinate `j` in substitution `j` when it lies within the input. -/
abbrev shifts (n t : ℕ) : Changes n t := fun j x => x + unit n j.val

/-- Report changed sum outputs under coordinate shifts and the color-dependent right
substitution. -/
abbrev message (t : ℕ) (F : Word n × Word n → Word l) :=
  reports .sum (shifts n t) (fun _ => alter) F

theorem different (hn : 0 < n) : color (unit n 0) ≠ color (0 : Word n) := by
  have pos : 0 < Dense.width gap n := Nat.ceil_pos.mpr (by unfold gap; positivity)
  intro h
  have e := congrFun h ⟨0,pos⟩
  simp [color,bits,window,digit,unit,hn] at e

end PolylogExtractors.Inst.Lists

end

/-! ## Three rounding cases at a common input length -/

section

namespace PolylogExtractors.Inst.Lists
open Classical Finset PolylogExtractors.Dense Dense.Binary

/-- Half-rate sample with four substitutions, one observed bit and error one half. -/
abbrev extra (j : ℕ) := Coordinates.sample j 1 1
/-- Vary the error exponent and substitution count at the sample’s fixed dimensions. -/
abbrev test (j b t : ℕ) : ListCase := ⟨(extra j).n,(extra j).k,b,t,1,1⟩
/-- The single-substitution case at error one half. -/
abbrev single (j : ℕ) := test j 1 1
/-- Four substitutions at error one quarter, with base output length `j`. -/
abbrev four (j : ℕ) := test j 2 4

theorem single_case (j : ℕ) : j ≤ (single j).m ∧ (single j).first := by
  constructor
  · simp only [ListCase.m,ListCase.effective,extra,Coordinates.sample]
    omega
  simp [ListCase.first,ListCase.cutoff,single,test]

theorem four_case (j : ℕ) : (four j).m = j ∧ (four j).first ∧ (four j).blocked := by
  have m : (four j).m = j := by
    simp only [ListCase.m,ListCase.effective,extra,Coordinates.sample]
    omega
  have u : (four j).slack = 2 := by
    rw [ListCase.slack,m]
    simp only [ListCase.effective,extra,Coordinates.sample]
    omega
  refine ⟨m,?_,?_⟩
  · norm_num [ListCase.first,ListCase.cutoff,four,test]
  rw [ListCase.blocked,ListCase.ratio,u]
  norm_num [ListCase.increment,ListCase.eps,ListCase.preferred,four,test]

theorem cost {j b t : ℕ} (h : b ≤ 2) (a : t ≤ 4) :
    Expanded.charge (test j b t) ≤ 2*Expanded.charge (extra j) := by
  have f := Nat.pow_le_pow_left (Nat.add_le_add_right a 1) 2
  have g := Nat.clog_mono_right 2 (Nat.mul_le_mul_left 2 (Nat.add_le_add_right a 1))
  have s : scale (extra j).n+b+1 ≤ 2*(scale (extra j).n+1+1) := by omega
  refine le_trans (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul f g) s)
    (Nat.mul_le_mul_right 1 (Nat.add_le_add_right a 1))) ?_
  change (4+1)^2*Nat.clog 2 (2*(4+1))*(2*(scale (extra j).n+1+1))+(4+1)*1 ≤
    2*((4+1)^2*Nat.clog 2 (2*(4+1))*(scale (extra j).n+1+1)+(4+1)*1)
  rw [mul_left_comm _ 2]
  omega

theorem eligible {A B j b t : ℕ} (e : Expanded.valid B (extra j)) (q : 2*A ≤ B)
    (hb : 1 ≤ b) (b₂ : b ≤ 2) (ht : 1 ≤ t) (t₄ : t ≤ 4) :
    Expanded.valid A (test j b t) := by
  refine ⟨e.1,e.2.1,hb,ht,(Nat.mul_le_mul_left A (cost b₂ t₄)).trans ?_⟩
  rw [← mul_assoc,mul_comm A 2]
  exact (Nat.mul_le_mul_right _ q).trans e.2.2.2.2

end PolylogExtractors.Inst.Lists

end

/-! ## Actually exercising a missing report and an ordinary answer -/

section

namespace PolylogExtractors.Inst.Lists
open Classical Finset PolylogExtractors.Dense Dense.Binary

variable {V : ℕ → View} {n t l b k : ℕ} {F : Word n × Word n → Word l}

theorem markers (hn : 0 < n) (ht : 0 < t) :
    ∃ j : Fin t, ∀ x,
      message t F x (unit n 0) j = none ∧
      message t F x 0 j = some (F (x+unit n 0,0)) := by
  have z : color (0 : Word n) = 0 := by
    funext i
    simp [color,bits,window,digit,hn]
  have e : color (unit n 0) ≠ 0 := z ▸ different hn
  have a : unit n 0 ≠ 0 := fun h => different hn (congrArg color h)
  refine ⟨⟨0,ht⟩,?_⟩
  intro x
  simp [message,reports,read,shifts,alter,e,z,a]

/-- Both marker outcomes occur and sum extraction holds given the right input, initial-bit parity
and change reports. -/
@[expose] def Measured (v : ListCase) {d : ℕ} (G : Word v.n × Word v.n → Word d) :=
  Source (law v.n v.k) v.k ∧ Source (fair v.n) v.n ∧
  color (unit v.n 0) ≠ color (0 : Word v.n) ∧
  (∃ j : Fin v.t, ∀ x,
    message v.t G x (unit v.n 0) j = none ∧
    message v.t G x 0 j = some (G (x+unit v.n 0,0))) ∧
  distance (law v.n v.k) (fair v.n) (fun _ _ => 1)
    (fun x y => (y,report x y,message v.t G x y))
    (fun x y => G (read .sum x y)) ≤ v.eps

theorem measured (hn : 0 < n) (hk : k ≤ n) (ht : 0 < t)
    (h : Coordinates.robust gap V 2 ⟨n,k,b,t,1,1⟩ F) :
    Measured ⟨n,k,b,t,1,1⟩ F := by
  have a := (flat_law hk).1
  have d := Examples.uniform (le_refl n)
  have r : (1/2+gap)*n ≤ (n:ℝ) :=
    mul_le_of_le_one_left (by positivity) (by norm_num [gap])
  exact ⟨a,d,different hn,markers hn ht,h n r _ _ a d color report (on_parts _)
    (shifts n t) (fun _ => alter) (fun i _ => rational _ i)⟩

end PolylogExtractors.Inst.Lists

end

/-! ## The two uniform evaluators on a common rounding family -/

section

namespace PolylogExtractors.Inst.Lists
open Classical Finset PolylogExtractors.Dense Dense.Binary

open JointChanges (Plan)

/-- A single input condition for all the report counts. -/
abbrev Index (B : ℕ) := {j : ℕ // 1 ≤ j ∧ Expanded.valid B (extra j)}

/-- Setting a to true requests the extra output bit and the clipped alphabet. -/
@[expose] def Evaluator (V : ℕ → View) (C B b t : ℕ) (a : Bool) :=
  let p (i : Index B) := test i.val b t
  Construct (fun i => (p i).n) (fun i => (p i).m + a.toNat) (fun i => (p i).args)
    fun i G =>
      Coordinates.robust gap V 2 (p i) G ∧ Measured (p i) G ∧
      (Plan.mk (p i) .sum C).alphabet a G ∧ ((p i).onto .sum G ↔ a = false)

variable {A C B b t : ℕ} {V : ℕ → View}

theorem base_program (d : 2*A ≤ B)
    (g : Construct (fun i : {v : ListCase // Expanded.valid A v} => i.val.n)
      (fun i => i.val.m) (fun i => i.val.args)
      (fun i F => Coordinates.robust gap V 2 i.val F ∧ i.val.onto .sum F ∧
        (Plan.mk i.val .sum C).alphabet false F))
    (hb : 1 ≤ b) (b₂ : b ≤ 2) (ht : 1 ≤ t) (t₄ : t ≤ 4) :
    Evaluator V C B b t false := by
  obtain ⟨F,f,r⟩ := g
  let z (i : Index B) : {v : ListCase // Expanded.valid A v} :=
    ⟨test i.val b t,eligible i.property.2 d hb b₂ ht t₄⟩
  refine ⟨fun i => F (z i),?_,?_⟩
  · intro i
    have h := f (z i)
    have w := (z i).property
    have e : (z i).val.k ≤ (z i).val.n := by have := w.2.1;omega
    exact ⟨h.1,measured w.1 e ht h.1,h.2.2,iff_of_true h.2.1 rfl⟩
  exact r.lift (fun y : Calls (fun i : Index B => (test i.val b t).n) => ⟨z y.1,y.2⟩)
    0 (.self _) (fun _ _ => rfl)

end PolylogExtractors.Inst.Lists

end

/-! ## Testing the extra bit and the loss of surjectivity -/

section

namespace PolylogExtractors.Inst.Lists
open Classical Finset PolylogExtractors.Dense Dense.Binary

open JointChanges (Plan)

/-- Robustness to rational right substitutions of degree at most two forces length ≤ `m`. -/
@[expose] def Ceiling (v : ListCase) :=
  ∀ U l, ∀ G : Word v.n × Word v.n → Word l,
    Coordinates.robust gap U 2 v G → l ≤ v.m

/-- Robust outputs gain at most one bit, with no gain for surjective sum maps. -/
@[expose] def OneMore (v : ListCase) :=
  ∀ U l, ∀ G : Word v.n × Word v.n → Word l,
    Coordinates.robust gap U 2 v G → l ≤ v.m+1 ∧ (v.onto .sum G → l ≤ v.m)

variable {A C B : ℕ} {V : ℕ → View}

theorem extra_program (d : 2*A ≤ B)
    (g : Construct (fun i : {v : ListCase // Expanded.valid A v ∧ v.second} => i.val.n)
      (fun i => i.val.m+1) (fun i => i.val.args)
      (fun i F => Coordinates.robust gap V 2 i.val F ∧
        (Plan.mk i.val .sum C).alphabet true F))
    (upper : ∀ i : Index B, OneMore (extra i.val)) : Evaluator V C B 1 4 true := by
  obtain ⟨F,f,r⟩ := g
  let z (i : Index B) : {v : ListCase // Expanded.valid A v ∧ v.second} :=
    ⟨extra i.val,eligible i.property.2 d (b:=1) (t:=4) le_rfl (by decide)
      (by decide) le_rfl,Coordinates.sample_second _ _ _⟩
  refine ⟨fun i => F (z i),?_,?_⟩
  · intro i
    have h := f (z i)
    have w := (z i).property.1
    have e : (z i).val.k ≤ (z i).val.n := by have := w.2.1;omega
    refine ⟨h.1,measured w.1 e (show 0 < 4 by decide) h.1,h.2,iff_of_false ?_ (by decide)⟩
    intro full
    exact Nat.not_succ_le_self _ ((upper i V _ _ h.1).2 full)
  exact r.lift (fun y : Calls (fun i : Index B => (extra i.val).n) => ⟨z y.1,y.2⟩)
    0 (.self _) (fun _ _ => rfl)

end PolylogExtractors.Inst.Lists

end

/-! ## Shared rounding witnesses with the programs, changes and converse lengths -/

section

namespace PolylogExtractors.Inst.Lists
open Classical Finset PolylogExtractors.Dense Dense.Binary

/-- All the competing maps use the same dimension and min-entropy,
including those subject to either short-list boundary. -/
@[expose] def Outcomes (V : ℕ → View) (j : ℕ) :=
  (V (extra j).n).len ≤ 2*(extra j).n ∧
  (j ≤ (single j).m ∧ (single j).first ∧ Ceiling (single j)) ∧
  ((four j).m = j ∧ (four j).first ∧ (four j).blocked ∧ Ceiling (four j)) ∧
  ((extra j).m = j ∧ (extra j).second ∧ OneMore (extra j))

/-- At gap one eighth, the same coordinate system and input pair support
the one-change test and both rounded lengths with four changes. -/
theorem lists_applied :
    ∃ B C : ℕ, ∃ (V : ℕ → View), 1 ≤ B ∧ 1 ≤ C ∧
      (∀ n, n ≤ (V n).len) ∧
      (∀ N : ℕ, ∃ i : Index B, N ≤ i.val) ∧
      (∀ i : Index B, Outcomes V i.val) ∧
      Evaluator V C B 1 1 false ∧ Evaluator V C B 2 4 false ∧
      Evaluator V C B 1 4 false ∧ Evaluator V C B 1 4 true := by
  obtain ⟨⟨A,C,V,ha,hc,⟨lo,_⟩,hi,f,g⟩,⟨R,_,c⟩⟩ :=
    Coordinates.dense_lists (by norm_num [gap] : 0 < gap) (by norm_num [gap])
      (show 1 ≤ 2 by decide)
  let B := 2*(A+R)
  have d : 2*A ≤ B := by unfold B;omega
  have e : 2*R ≤ B := by unfold B;omega
  have u (i : Index B) : OneMore (extra i.val) := by
    have h : Expanded.valid R (extra i.val) :=
      eligible i.property.2 e (b:=1) (t:=4) le_rfl (by decide) (by decide) le_rfl
    intro U l F H
    have z := c _ h U l F H
    exact ⟨z.1,fun o => z.2.1 (.inr (.inr o))⟩
  refine ⟨B,C,V,by omega,hc,lo,?_,?_,
    base_program d f le_rfl (by decide) le_rfl (by decide),
    base_program d f (by decide) le_rfl (by decide) le_rfl,
    base_program d f le_rfl (by decide) (by decide) le_rfl,extra_program d g u⟩
  · intro N
    obtain ⟨_,_,s⟩ := Coordinates.examples (by norm_num [gap] : 0 < gap)
      (by norm_num [gap]) (show 1 ≤ 2 by decide)
    obtain ⟨j,w,_,h,_⟩ := s B (N+1) 1 1
    exact ⟨⟨j,by omega,h⟩,by change N ≤ j;omega⟩
  intro i
  have a := single_case i.val
  have b := four_case i.val
  refine ⟨hi _ (eligible i.property.2 d (b:=1) (t:=4) le_rfl (by decide) (by decide) le_rfl),
    ⟨a.1,a.2,?_⟩,⟨b.1,b.2.1,b.2.2,?_⟩,Coordinates.sample_m _ _ _,
    Coordinates.sample_second _ _ _,u i⟩
  · intro U l F H
    have h : Expanded.valid R (single i.val) :=
      eligible i.property.2 e le_rfl (by decide) le_rfl (by decide)
    exact (c _ h U l F H).2.2 (.inl rfl)
  intro U l F H
  have h : Expanded.valid R (four i.val) :=
    eligible i.property.2 e (by decide) le_rfl (by decide) le_rfl
  exact (c _ h U l F H).2.1 (.inr (.inl b.2.2))

/-- At error one quarter with a single change, the surjective program
reaches the converse even for competitors using different coordinates. -/
theorem rational_verified :
    ∃ (V : ℕ → View), (∀ n, n ≤ (V n).len) ∧
    (∀ B N : ℕ, ∃ j : ℕ, N ≤ j ∧
      let v := test j 2 1
      j ≤ v.m ∧ Expanded.valid B v ∧ (V v.n).len ≤ 2*v.n ∧
      (∃ F : Word v.n × Word v.n → Word v.m,
        Coordinates.robust gap V 2 v F ∧ Measured v F ∧ v.onto .sum F) ∧ Ceiling v) := by
  obtain ⟨⟨A,_,V,_,_,⟨lo,_⟩,hi,⟨F,f,_⟩,_⟩,⟨R,_,c⟩⟩ :=
    Verified.rational (by norm_num [gap] : 0 < gap) (by norm_num [gap])
      (show 1 ≤ 2 by decide)
  refine ⟨V,lo,?_⟩
  intro B N
  let s := 100*(2*(A+B+R))+34+N
  let j := 2^s
  let v := test j 2 1
  have d : Expanded.valid (2*(A+B+R)) (extra j) :=
    Coordinates.sample_valid (by unfold s;omega)
  have a : Expanded.valid A v := eligible d (by omega) (by decide) le_rfl le_rfl (by decide)
  have b : Expanded.valid B v := eligible d (by omega) (by decide) le_rfl le_rfl (by decide)
  have r : Expanded.valid R v := eligible d (by omega) (by decide) le_rfl le_rfl (by decide)
  have l := f ⟨v,a⟩
  have k : v.k ≤ v.n := by have := a.2.1; omega
  refine ⟨j,(show N ≤ s by unfold s;omega).trans Nat.lt_two_pow_self.le,
    ?_,b,hi v a,⟨F ⟨v,a⟩,l.1,?_,l.2.1⟩,?_⟩
  · change j ≤ v.m
    simp only [v,ListCase.m,ListCase.effective,extra,Coordinates.sample]
    omega
  · exact measured (n:=v.n) (k:=v.k) (b:=2) (t:=1) a.1 k (by decide) l.1
  intro U L G h
  exact (c v r U L G h).2.2 (.inl rfl)

end PolylogExtractors.Inst.Lists

end

/-! ## Concrete comparisons on the shared family, including the next bit -/

section

namespace PolylogExtractors.Inst
open Classical Finset PolylogExtractors.Dense JointCells Maximum Density

variable {M : ℕ}

/-- Register order is input width, short and dense entropies, observation width, log rank and
additional loss. -/
abbrev arguments (i : Inst.Cases M) := [size i,short i,other i,1,1,2]

/-- Sum extraction error on the padded laws with the initial-bit parity disclosed. -/
abbrev experiment (i : Inst.Cases M) (F : Word (size i) × Word (size i) → Word (output i)) :=
  Shortfall.adv .sum (left i) (right i) report (fun x y => F (read .sum x y))

/-- Error one quarter at k−3, with a defeating pair for every competing
map on separate inputs at k−2. -/
@[expose] def Brief (M : ℕ) :=
  Construct (size (M:=M)) output arguments fun i F =>
    experiment i F ≤ 1/4 ∧
    ∀ G : Word (size i) → Word (size i) → Word (output i+1),
    ∃ μ ν, ∃ f : Word (size i) → Word 1,
      Source μ (short i) ∧ Source ν (other i) ∧
      1/4 < Shortfall.adv .sum μ ν (fun x _ => f x) G

/-- Both profile errors apply to the same program at H = 512. -/
@[expose] def Profile (M : ℕ) :=
  Construct (size (M:=M)) output (fun i => arguments i ++ [512]) fun i F =>
    let p := cell (short i) i.2
    (∀ b, experiment i F ≤ Density.profile p + Density.slack p b) ∧
    ProfileBound p

/-- Output length after swapping the entropy thresholds, with two bits of loss beyond the
observed bit. -/
abbrev longer (i : Inst.Cases M) (m : Mode) :=
  (job (short i) i.2).rev.length m 2

/-- One algorithm per mode. The next-bit failure retains the small triple sumset. -/
@[expose] def Mixed (M : ℕ) (m : Mode) :=
  Construct (size (M:=M)) (fun i => longer i m) arguments fun i F =>
    Density.excess m (left i) (right i) report (fun x y => F (read m x y)) ≤ 1/4 ∧
    ∀ G : Word (size i) → Word (size i) → Word (longer i m+1),
    ∃ μ ν, ∃ f : Word (size i) → Word 1,
      Source μ (short i) ∧ Source ν (other i) ∧ Density.Triple ν (other i) 4 ∧
      Large gap (job (short i) i.2) ν ∧
      1/4 < Density.excess m μ ν (fun x y => if m = .pair then f x else f y) G

end PolylogExtractors.Inst

end

/-! ## Instantiating ordinary dense disclosure and the profile on one family -/

section

namespace PolylogExtractors.Inst
open Classical Finset PolylogExtractors.Dense JointCells Maximum Density

theorem quarter : (2:ℝ)^(2+2)*(1/4)^2 = 1 := by norm_num

theorem from_length (h : Density.Length gap) :
    ∃ C, 1 ≤ C ∧ ∀ M, C ≤ M → Brief M := by
  obtain ⟨C,hc,F,b,r⟩ := h
  refine ⟨C,hc,?_⟩
  intro M c
  refine ⟨fun i => F (brief c i),?_,?_⟩
  · intro i
    obtain ⟨_,g,k⟩ := b (brief c i)
    have v := Inst.valid i
    refine ⟨g (1/4) (by norm_num) quarter (left i) (right i) v.1 v.2.1
      (fun _ => 0) report (on_parts _),?_⟩
    exact k (output i+1) (1/4) (by norm_num) quarter (Nat.lt_succ_self _)
  exact r.lift (fun z : Calls (size (M:=M)) => ⟨brief c z.1,z.2⟩) 0 (.self _) (fun _ _ => rfl)

theorem from_profile (h : Curve gap) :
    ∃ C, 1 ≤ C ∧ ∀ M, C ≤ M → Profile M := by
  obtain ⟨C,hc,F,b,r⟩ := h
  refine ⟨C,hc,?_⟩
  intro M c
  refine ⟨fun i => F (precise c i),?_,?_⟩
  · intro i
    obtain ⟨_,g,k⟩ := b (precise c i)
    refine ⟨?_,k⟩
    intro t
    have v := Inst.valid i
    exact g t (fun _ => min_le_right _ _) (left i) (right i) v.1 v.2.1
      (fun _ => 0) report (on_parts _)
  exact r.lift (fun z : Calls (size (M:=M)) => ⟨precise c z.1,z.2⟩) 0 (.self _) (fun _ _ => rfl)

end PolylogExtractors.Inst

end

/-! ## Instantiating both dense hash modes and their longer-output obstructions -/

section

namespace PolylogExtractors.Inst
open Classical Finset PolylogExtractors.Dense JointCells Maximum Density

theorem from_hash (h : Density.Hash gap) :
    ∃ C, 1 ≤ C ∧ ∀ M, C ≤ M → ∀ m, Mixed M m := by
  obtain ⟨C,hc,u⟩ := h
  refine ⟨C,hc,?_⟩
  intro M c m
  obtain ⟨F,b,r⟩ := u m
  refine ⟨fun i => F (mixed c i),?_,?_⟩
  · intro i
    obtain ⟨_,g,k⟩ := b (mixed c i)
    have v := Inst.valid i
    refine ⟨g (left i) (right i) v.1 v.2.1 v.2.2.2.1
      (fun _ => 0) report (on_parts _) (1/4) (by norm_num) quarter,?_⟩
    exact k (fun _ => Inst.slack i.1.property i.2) (longer i m+1)
      (1/4) (by norm_num) quarter (Nat.lt_succ_self _)
  exact r.lift (fun z : Calls (size (M:=M)) => ⟨mixed c z.1,z.2⟩) 0 (.self _) (fun _ _ => rfl)

end PolylogExtractors.Inst

end
