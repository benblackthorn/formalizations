module

public import PECodecSaltPair

public section
noncomputable section

/-! # Uniformity of the key at an independent field draw -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Salt
open Tower
variable {j n : ℕ}

theorem uniform (L R : Piece n j) (T : K j → ℝ) :
    (avg fun w => T (read L R w)) = avg T := by
  rw [Avg.product]
  exact (Avg.cong fun c => affine_uniform (eval L R (nz c)) T).trans (Avg.const _)

theorem rare {L R U V : Piece n j} (h : ¬(L = U ∧ R = V)) :
    (avg fun c => if eval L R (nz c) = eval U V (nz c) then (1:ℝ) else 0) ≤
      (2*(n:ℝ)+2)/2^deg j := by
  let e (c : K j) := eval L R (nz c) = eval U V (nz c)
  let d (c : K j) := eval L R c = eval U V c
  have sub : univ.filter e ⊆ insert 0 (univ.filter d) := by
    intro c hc
    by_cases g : c = 0
    · exact mem_insert.mpr (.inl g)
    have t := (mem_filter.mp hc).2
    simp only [e,nz,ite_eq_right g] at t
    exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _,t⟩))
  have b : (univ.filter e).card ≤ 2*n+2 :=
    (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ (hits h)))
  change (avg fun c => if e c then (1:ℝ) else 0) ≤ _
  rw [avg,← sum_filter,sum_const,Tower.card,nsmul_eq_mul,mul_one,Nat.cast_pow,
    Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (by exact_mod_cast b) (by positivity)

theorem relative {L R U V : Piece n j} (h : ¬(U = L ∧ V = R))
    (T : K j → K j → ℝ) (ht : ∀ y z, 0 ≤ T y z ∧ T y z ≤ 1) :
    (avg fun w => T (read U V w) (read L R w)) ≤
        (avg fun w => avg (T (read U V w))) + (2*(n:ℝ)+3)/2^deg j := by
  let t := avg fun y => avg (T y)
  let E := 1 / (2:ℝ)^deg j
  let e c := if eval U V (nz c) = eval L R (nz c) then (1:ℝ) else 0
  have r (c : K j) :
      (avg fun w : K j × K j => T (read U V (c,w)) (read L R (c,w))) ≤ t+E+e c := by
    by_cases g : eval U V (nz c) = eval L R (nz c)
    · have hn : 0 ≤ t := Avg.nonneg fun _ => Avg.nonneg fun _ => (ht _ _).1
      rw [show e c = 1 from ite_eq_left g]
      exact (Avg.le fun _ => (ht _ _).2).trans (le_add_of_nonneg_left (by unfold E; positivity))
    rw [show e c = 0 from ite_eq_right g,add_zero]
    exact pair_close g T ht
  rw [uniform U V (fun y => avg (T y)), Avg.product]
  refine (Avg.mono r).trans ?_
  rw [Avg.add,Avg.const]
  refine (add_le_add le_rfl (rare h)).trans ?_
  dsimp [t,E]
  rw [add_assoc,← add_div]
  exact le_of_eq (by ring)

end Salt

end PolylogExtractors.SplitState

end

/-! ## Evaluating the guess corresponding to the actual draw -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Forecast
open Tower Salt Exposed
variable {X Y : Type} {j d q h a : ℕ}
  {F : Word q → Word q → Word d} {U : X → Word q} {V : Y → Word q}

variable {n : ℕ}

/-- Salted field value for the two pieces using the draw encoded by z. -/
@[expose] def result (e : Word d ≃ Draw j) (L R : X → Y → Piece n j)
    (x : X) (y : Y) (z : Word d) := Salt.read (L x y) (R x y) (e z)

/-- Test the value given `y` and the report, reusing `z` for a missing draw. -/
@[expose] def check (e : Word d ≃ Draw j) (L R : X → Y → Piece n j)
    (f : X → X) (g : Y → Y) (T : Y → Option (K j) → K j → ℝ)
    (x : X) (y : Y) (m : Option (Word d)) (z : Word d) :=
  let M := if f x = x ∧ g y = y then none else some (result e L R (f x) (g y) (m.getD z))
  T y M (result e L R x y z)

theorem hit (e : Word d ≃ Draw j) (L R : X → Y → Piece n j)
    (f : X → X) (g : Y → Y) (A : X → K j → K j) (B : Y → K j → K j)
    (t : ∀ x y c, A x c+B y c = eval (L x y) (R x y) c)
    (T : Y → Option (K j) → K j → ℝ) (x : X) (y : Y) (m : Option (Word d)) (z : Word d) :
    observed e T (board f g A B (project e m z) x y) y m z = check e L R f g T x y m z := by
  simp only [observed,board,project,sent,value,Bool.and_eq_true,decide_eq_true_eq,t,check,
    result,Salt.read]

/-- Field value at the changed inputs using their own draw, or the unchanged marker. -/
@[expose] def changed (e : Word d ≃ Draw j) (L R : X → Y → Piece n j)
    (W : X → Y → Word d) (f : X → X) (g : Y → Y) (x : X) (y : Y) :=
  if f x = x ∧ g y = y then none else some (result e L R (f x) (g y) (W (f x) (g y)))

theorem actual (e : Word d ≃ Draw j) (L R : X → Y → Piece n j)
    (f : X → X) (g : Y → Y) (T : Y → Option (K j) → K j → ℝ) (x : X) (y : Y) :
    let W := fun x y => F (U x) (V y)
    check e L R f g T x y (tag F (U x) (V y) (U (f x)) (V (g y))) (W x y) =
      T y (changed e L R W f g x y) (result e L R x y (W x y)) := by
  dsimp only [tag,check,changed]
  split
  · rfl
  split
  next eq => rw [eq.1,eq.2]; rfl
  rfl

end Forecast

end PolylogExtractors.SplitState

end

/-! ## Conditional uniformity with a fixed marker -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Forecast
open Tower Salt Exposed
variable {X Y : Type} {j d q h a : ℕ}
  {F : Word q → Word q → Word d} {U : X → Word q} {V : Y → Word q}

variable {n : ℕ}

theorem fresh (e : Word d ≃ Draw j) (L R : X → Y → Piece n j)
    (f : X → X) (g : Y → Y)
    (T : Y → Option (K j) → K j → ℝ) (ht : ∀ y m z, 0 ≤ T y m z ∧ T y m z ≤ 1)
    (eq : ∀ y m, avg (T y m) = 1/2)
    (x : X) (y : Y) (m : Option (Word d))
    (u : m = none → L (f x) (g y) = L x y → R (f x) (g y) = R x y → f x = x ∧ g y = y) :
    avg (check e L R f g T x y m) ≤ 1/2 + (2*(n:ℝ)+3)/2^deg j := by
  have simple (M : Option (K j)) :
      (avg fun z => T y M (result e L R x y z)) = 1/2 :=
    (Avg.reindex e (fun w => T y M (Salt.read (L x y) (R x y) w))).trans
      ((Salt.uniform _ _ _).trans (eq y M))
  unfold check
  by_cases w : f x = x ∧ g y = y
  · simp only [ite_eq_left w]
    exact (simple _).le.trans (le_add_of_nonneg_right (by positivity))
  simp only [ite_eq_right w]
  cases m with
  | some z =>
    exact (simple (some (result e L R (f x) (g y) z))).le.trans
      (le_add_of_nonneg_right (by positivity))
  | none =>
    have t := Salt.relative (L := L x y) (R := R x y) (U := L (f x) (g y)) (V := R (f x) (g y))
      (fun h => w (u rfl h.1 h.2)) (fun a => T y (some a)) (fun _ _ => ht _ _ _)
    simp only [eq,Avg.const] at t
    exact (Avg.reindex e (fun w => T y (some (Salt.read (L (f x) (g y)) (R (f x) (g y)) w))
      (Salt.read (L x y) (R x y) w))).le.trans t

/-- Center and rescale the test to mean one half for each right input and report. -/
@[expose] def centre (T : Y → Option (K j) → K j → ℝ) (y : Y) (m : Option (K j)) (z : K j) :=
  (T y m z - avg (T y m) + 1) / 2

theorem centred (T : Y → Option (K j) → K j → ℝ) (y : Y) (m : Option (K j)) :
    avg (centre T y m) = 1/2 := by
  unfold centre
  simp only [Avg.div,Avg.add,Avg.sub,Avg.const,sub_self,zero_add]

theorem unit (T : Y → Option (K j) → K j → ℝ) (ht : ∀ y m z, 0 ≤ T y m z ∧ T y m z ≤ 1)
    (y : Y) (m : Option (K j)) (z : K j) :
    0 ≤ centre T y m z ∧ centre T y m z ≤ 1 := by
  have a : 0 ≤ avg (T y m) := Avg.nonneg fun _ => (ht _ _ _).1
  have b : avg (T y m) ≤ 1 := Avg.le fun _ => (ht _ _ _).2
  unfold centre
  constructor <;> linarith [ht y m z]

end Forecast

end PolylogExtractors.SplitState

end

/-! ## Uniformity of the prescribed seed with the changed seed retained -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Forecast
open Tower Salt Exposed
variable {X Y : Type} {j d q h a : ℕ}
  {F : Word q → Word q → Word d} {U : X → Word q} {V : Y → Word q}

variable {n : ℕ} [Fintype X] [Fintype Y] {μ : X → ℝ} {ν : Y → ℝ}

private theorem finish {x y ε : ℝ} (h : 2⁻¹*(x+1)-y ≤ ε) (q : y ≤ 1/2+ε) : x ≤ 4*ε := by
  linarith

theorem bound (ok : Holds F h (16*a)) (p : Source μ 0) (s : Source ν 0)
    (hu : Function.Surjective U) (hv : Function.Surjective V)
    (u : Source (marginalLaw μ U) (3*h)) (v : Source (marginalLaw ν V) (3*h))
    (w : 2*deg j + 2 ≤ 15*a) (l : 2*deg j + 1 + 16*a ≤ 2*h)
    (cost : (2*(n:ℝ)+3)/2^deg j ≤ 1/(2:ℝ)^a)
    (f : X → X) (g : Y → Y) (A : X → K j → K j) (B : Y → K j → K j)
    (L R : X → Y → Piece n j)
    (parts : ∀ x y c, A x c+B y c = eval (L x y) (R x y) c)
    (ident : ∀ x y, U (f x) = U x → V (g y) = V y →
      L (f x) (g y) = L x y → R (f x) (g y) = R x y → f x = x ∧ g y = y)
    (e : Word d ≃ Draw j) (T : Y → Option (K j) → K j → ℝ)
    (ht : ∀ y m z, 0 ≤ T y m z ∧ T y m z ≤ 1) :
    let W := fun x y => F (U x) (V y)
    let M := changed e L R W f g
    mean μ ν (fun x y => T y (M x y) (result e L R x y (W x y)) - avg (T y (M x y))) ≤
      4 * (1 / (2:ℝ)^a) := by
  let W := fun x y => F (U x) (V y)
  let m x y := tag F (U x) (V y) (U (f x)) (V (g y))
  let S x y := check e L R f g (centre T) x y (m x y)
  have err : mean μ ν (fun x y => S x y (W x y) - avg (S x y)) ≤ 1 / (2:ℝ)^a := by
    have c := cut ok p s hu hv u v w l f g A B e (centre T) (unit T ht)
    simp only [hit e L R f g A B parts] at c
    exact c
  have sm : mean μ ν (fun x y => avg (S x y)) ≤ 1/2 + 1 / (2:ℝ)^a := by
    refine (Mean.le p s (fun x y => fresh e L R f g (centre T) (unit T ht)
      (centred T) x y (m x y) ?_)).trans (add_le_add le_rfl cost)
    intro b
    have h₁ : U (f x) = U x ∧ V (g y) = V y := by
      by_contra n
      simp [m,tag,n] at b
    exact ident x y h₁.1 h₁.2
  rw [Mean.sub] at err
  have eq (x y) : S x y (W x y) =
      centre T y (changed e L R W f g x y) (result e L R x y (W x y)) :=
    actual (F := F) (U := U) (V := V) e L R f g (centre T) x y
  simp only [eq,centre,div_eq_inv_mul,Mean.smul,Mean.add,Mean.const p s] at err
  exact finish (ε := 1 / (2:ℝ)^a) (by rw [div_eq_inv_mul 1]; exact err) sm

end Forecast

end PolylogExtractors.SplitState

end

/-! ## What is retained when a prescribed key is replaced -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

variable {p : Format}

/-- The q-bit component of a local state used to derive indices. -/
@[expose] def block (x : p.State) := x.1.2

theorem block_onto (p : Format) : Function.Surjective (block (p := p)) :=
  fun u => ⟨((0,u),0),rfl⟩

/-- A joint map from two local states to a d-bit key. -/
abbrev SeedMap (p : Format) := p.State → p.State → Word p.d
/-- An arbitrary transformation of one local state. -/
abbrev Change (p : Format) := p.State → p.State

/-- Report the recomputed key unless both local states are unchanged. -/
@[expose] def keyReport (K : SeedMap p) (f g : Change p) (X Y : p.State) :=
  if f X = X ∧ g Y = Y then none else some (K (f X) (g Y))

/-- The q-bit block marginal is a source of min-entropy at least h. -/
@[expose] def entropy (μ : p.State → ℝ) (h : ℕ) :=
  Source (marginalLaw μ (block (p := p))) h

/-- Block min-entropy ≥ 3h ensures key error ≤ 4·2^−a given right state and report. -/
@[expose] def KeyRight (K : SeedMap p) (h : ℕ) :=
  ∀ μ ν : p.State → ℝ, Source μ 0 → Source ν 0 → entropy (p := p) μ (3*h) →
    entropy (p := p) ν (3*h) →
  ∀ (f g : Change p) (T : p.State → Option (Word p.d) → Word p.d → ℝ),
    (∀ y m z, 0 ≤ T y m z ∧ T y m z ≤ 1) →
    mean μ ν (fun x y => T y (keyReport (p := p) K f g x y) (K x y) -
      avg (T y (keyReport (p := p) K f g x y))) ≤ 4 * (1/(2:ℝ)^p.a)

/-- Key error bounds with the changed key report and either local state disclosed. -/
structure KeyLaw (K : SeedMap p) (h : ℕ) : Prop where
  right : KeyRight (p := p) K h
  left : KeyRight (p := p) (fun y x => K x y) h

namespace Salt
open Tower
variable {j : ℕ} (c : p.e = deg j)

/-- Extract the first d binary coordinates of a field element. -/
@[expose] def cut (c : p.e = deg j) (x : K j) := window p.d 0 ((word c).symm x)

theorem projection (T : Word p.d → ℝ) :
    (avg fun z => T (cut (p := p) c z)) = avg T := by
  refine (Avg.reindex (word c).symm (fun x => T (window p.d 0 x))).trans ?_
  have take {m n : ℕ} (t : Word m → ℝ) (h : m ≤ n) :
      (avg fun x : Word n => t (window m 0 x)) = avg t := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [← Grid.append_avg]
    simp only [Lengths.appended,Avg.const]
  exact take T p.seed

theorem identified {x y : p.State} (u : block (p := p) x = block (p := p) y)
    (h : line (p := p) c x = line (p := p) c y) : x = y :=
  Prod.ext (Prod.ext (Prod.mk.inj h).1 u) ((word c).injective (Prod.mk.inj h).2)

end Salt

end PolylogExtractors.SplitState

end

/-! ## Uniformity after truncating the field and the changed comparison -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Salt
open Tower Forecast
variable {p : Format} {j h : ℕ} {G : Kit p}

/-- Field size and entropy bounds controlling disclosure cost and evaluation collisions. -/
structure Room (p : Format) (j h : ℕ) : Prop where
  short : 2*deg j + 2 ≤ 15*p.a
  fits : 2*deg j + 1 + 16*p.a ≤ 2*h
  cheap : (2*(p.x:ℝ)+3)/2^deg j ≤ 1/(2:ℝ)^p.a

theorem project_key (c : p.e = deg j) (r : Room p j h) (u : Exposed.Holds G h (16*p.a))
    (L R : p.State → p.State → Piece p.x j) (A B : p.State → K j → K j)
    (parts : ∀ x y z, A x z+B y z = eval (L x y) (R x y) z)
    (ident : ∀ x y x' y' : p.State, x'.1.2 = x.1.2 → y'.1.2 = y.1.2 →
      L x' y' = L x y → R x' y' = R x y → x' = x ∧ y' = y) :
    KeyRight (p := p) (fun x y =>
      cut (p := p) c (result (triple c) L R x y (G x.1.2 y.1.2))) h := by
  intro μ ν a b hx hy f g T ht
  let test (y : p.State) (m : Option (K j)) (z : K j) :=
    T y (m.map (cut (p := p) c)) (cut (p := p) c z)
  have t := Forecast.bound u a b (block_onto p) (block_onto p) hx hy r.short r.fits r.cheap
    f g A B L R parts (fun x y => ident x y (f x) (g y)) (triple c) test (fun _ _ _ => ht _ _ _)
  refine (Mean.congr _ _ ?_).le.trans t
  intro x y
  have e (m : Option (K j)) : avg (test y m) = avg (T y (m.map (cut (p := p) c))) :=
    projection c _
  rw [e]
  simp only [test,keyReport,Forecast.changed,block]
  split <;> rfl

end Salt

end PolylogExtractors.SplitState

end

/-! ## Both directions of disclosure for the actual crossed-read machine -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Salt
open Tower Forecast
variable {p : Format} {j h : ℕ} {G : Kit p}

/-- First d bits of the full key computed from both padded states. -/
@[expose] def shortKey (c : p.e = deg j) (G : Kit p) (x y : p.State) :=
  window p.d 0 (whole (p := p) c G x y)

theorem security (c : p.e = deg j) (r : Room p j h) (u : Exposed.Pair G h (16*p.a)) :
    KeyLaw (p := p) (shortKey (p := p) c G) h := by
  let P := line (p := p) c
  constructor
  · exact project_key (G := G) c r u.right (fun x _ => P x) (fun _ y => P y)
      (fun x => lhs (P x)) (fun y => rhs (P y))
      (fun _ _ _ => (parts _ _ _).symm)
      (fun _ _ _ _ e f a b => ⟨identified c e a,identified c f b⟩)
  exact project_key (G := fun y x => G x y) c r u.left (fun _ x => P x) (fun y _ => P y)
    (fun y => rhs (P y)) (fun x => lhs (P x))
    (fun _ _ _ => (add_comm _ _).trans (parts _ _ _).symm)
    (fun _ _ _ _ e f a b => ⟨identified c e b,identified c f a⟩)

theorem machine_security {A v : ℕ} {a : JointCells.Kit A} (b : Index.Valid a p h v)
    (c : p.e = deg j) (r : Room p j h) (u : Exposed.Pair G h (16*p.a)) (Φ : Check p) :
    KeyLaw (p := p) (build c G b Φ).key h := security (G := G) c r u

end Salt

end PolylogExtractors.SplitState

end

/-! # Testing a numerical key and one prescribed report of the changed key -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

/-- Weighted key-match indicator centered at 2^−d and restricted to a fixed report. -/
@[expose] def strike {d : ℕ} (s : Word d) (z : Option (Word d)) (k : Word d)
    (m : Option (Word d)) (t : ℝ) :=
  if m = z then (if k = s then t else 0) - (1/(2:ℝ)^d)*t else 0

theorem strike_le {d : ℕ} (s : Word d) (z : Option (Word d)) (k : Word d) (m : Option (Word d))
    {t : ℝ} (a : 0 ≤ t) (b : t ≤ 1) : strike s z k m t ≤ 1 := by
  have e : 0 ≤ (1/(2:ℝ)^d)*t := by positivity
  unfold strike
  split
  · exact (sub_le_self _ e).trans (by split <;> first | exact b | norm_num)
  norm_num

theorem strike_move {d : ℕ} (s : Word d) (z : Option (Word d)) (k : Word d) (m : Option (Word d))
    {t u : ℝ} (a : 0 ≤ t ∧ t ≤ 1) (b : 0 ≤ u ∧ u ≤ 1) :
    strike s z k m t ≤ strike s z k m u + 1 := by
  have h : 1 / (2:ℝ)^d ≤ 1 := div_le_self (by norm_num)
    (one_le_pow₀ (by norm_num))
  have e : 0 ≤ (1/(2:ℝ)^d) := by positivity
  unfold strike
  split
  · split <;> nlinarith only [a,b,e,h]
  norm_num

namespace KeyLaw
variable {p : Format} {K : SeedMap p} {h : ℕ} {μ ν : p.State → ℝ}

theorem retain (law : KeyRight (p := p) K h) (a : Source μ 0) (b : Source ν 0)
    (u : entropy (p := p) μ (3*h)) (v : entropy (p := p) ν (3*h))
    (f g : Change p) (s : Word p.d) (z : Option (Word p.d)) (F : p.State → ℝ)
    (hf : ∀ y, 0 ≤ F y ∧ F y ≤ 1) :
    mean μ ν (fun x y => strike s z (K x y) (keyReport (p := p) K f g x y) (F y)) ≤
      4*(1/(2:ℝ)^p.a) := by
  let T (_y : p.State) (m : Option (Word p.d)) (k : Word p.d) :=
    if m = z then (if k = s then F _y else 0) else 0
  have ht : ∀ y m k, 0 ≤ T y m k ∧ T y m k ≤ 1 := by
    intro y m k
    unfold T
    split_ifs <;> first | exact hf y | norm_num
  refine (Mean.congr _ _ ?_).le.trans (law μ ν a b u v f g T ht)
  intro x y
  by_cases d : keyReport (p := p) K f g x y = z
  · simp only [strike,T,ite_eq_left d]
    congr 1
    simp only [avg,TV.card_real,sum_ite_eq',mem_univ,↓reduceIte]
    ring
  simp [strike,T,d,Avg.czero]

end KeyLaw

end PolylogExtractors.SplitState

end

/-! ## Either retained state may be chosen on a transcript leaf -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

/-- Every value of the test lies in the unit interval. -/
@[expose] def unitTest {X : Type} (F : X → ℝ) := ∀ x, 0 ≤ F x ∧ F x ≤ 1

/-- On each transcript fiber one input determines the test value in [0,1]. -/
@[expose] def LeafTest {X Y T : Type} (H : X → Y → T) (F : X → Y → ℝ) :=
  ∀ t, (∃ u : X → ℝ, unitTest u ∧ ∀ x y, H x y = t → F x y = u x) ∨
        ∃ v : Y → ℝ, unitTest v ∧ ∀ x y, H x y = t → F x y = v y

namespace KeyLaw
variable {p : Format} {K : SeedMap p} {h : ℕ} {μ ν : p.State → ℝ}

theorem retain_left (law : KeyLaw (p := p) K h) (a : Source μ 0) (b : Source ν 0)
    (u : entropy (p := p) μ (3*h)) (v : entropy (p := p) ν (3*h))
    (f g : Change p) (s : Word p.d) (z : Option (Word p.d)) (F : p.State → ℝ)
    (hf : unitTest F) :
    mean μ ν (fun x y => strike s z (K x y) (keyReport (p := p) K f g x y) (F x)) ≤
      4*(1/(2:ℝ)^p.a) := by
  rw [Mean.swap]
  refine (Mean.congr _ _ ?_).le.trans (retain law.left b a v u g f s z F hf)
  intro y x
  simp only [keyReport,and_comm]

theorem leaf {T : Type} [Fintype T] {c k : ℕ} {H : p.State → p.State → T}
    (law : KeyLaw (p := p) K h) (a : Source μ 0) (b : Source ν 0)
    (u : entropy (p := p) μ k) (v : entropy (p := p) ν k)
    (f g : Change p) (s : Word p.d) (z : Option (Word p.d)) (F : p.State → p.State → ℝ)
    (hf : ∀ x y, 0 ≤ F x y ∧ F x y ≤ 1)
    (cst : Budget H c c) (w : 3*h+(c+p.a) ≤ k) (localTest : LeafTest H F) :
    mean μ ν (fun x y => strike s z (K x y) (keyReport (p := p) K f g x y) (F x y)) ≤
      6*(1/(2:ℝ)^p.a) := by
  rw [show (6:ℝ) = 4+2 by norm_num,add_mul]
  apply cst.bound a b p.a (by positivity) (fun x y => strike_le _ _ _ _ (hf _ _).1 (hf _ _).2)
  intro t e₁ e₂
  have r₁ := Boxes.is_source a.1 (Budget.positive e₁)
  have r₂ := Boxes.is_source b.1 (Budget.positive e₂)
  have u' := Budget.loss a u e₁ w
  have v' := Budget.loss b v e₂ w
  rcases localTest t with ⟨W,tW,ok⟩|⟨W,tW,ok⟩
  · refine (cst.on_leaf _ _ t ?_).le.trans (law.retain_left r₁ r₂ u' v' f g s z W tW)
    intro x y e
    rw [ok x y e]
  refine (cst.on_leaf _ _ t ?_).le.trans (retain law.right r₁ r₂ u' v' f g s z W tW)
  intro x y e
  rw [ok x y e]

end KeyLaw

end PolylogExtractors.SplitState

end

/-! ## An exact target for a prefix of the short seed -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Exposed
variable {q a d h : ℕ} {F : Word q → Word q → Word d}
  {μ ν : Word q → ℝ}

theorem prefix_mass (ha : a ≤ d) (w : Word a) :
    (avg fun z : Word d => if window a 0 z = w then (1:ℝ) else 0) = 1 / (2:ℝ)^a := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [← Grid.append_avg]
  simp only [Lengths.appended,Avg.const]
  simp [avg]

theorem Holds.point (ok : Holds F h (16*a)) (p : Source μ h) (s : Source ν h)
    (ha : 1 ≤ a) (l : a ≤ d) (w : Word a) :
    mean μ ν (fun x y => if window a 0 (F x y) = w then (1:ℝ) else 0) ≤
      2*(1/(2:ℝ)^a) := by
  let test := fun (_ : Word q) (_ : Option (Word d)) (z : Word d) =>
    if window a 0 z = w then (1:ℝ) else 0
  have ht : ∀ y m z, 0 ≤ test y m z ∧ test y m z ≤ 1 := by
    intro y m z
    unfold test
    split <;> norm_num
  have d₁ := ok μ ν p s id id test ht
  unfold test at d₁
  rw [Mean.sub] at d₁
  have g : 2*(1/(2:ℝ)^(16*a)) ≤ 1/(2:ℝ)^a := by
    rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  simp only [prefix_mass l,Mean.const p s] at d₁
  rw [two_mul]
  exact sub_le_iff_le_add.mp (d₁.trans g)

end Exposed

end PolylogExtractors.SplitState

end

/-! ## A product of two restricted subprobabilities -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

open Boxes

namespace Mean
variable {X Y : Type} [Fintype X] [Fintype Y] {μ : X → ℝ} {ν : Y → ℝ}
  {a b r : ℕ} {f : X → Y → ℝ} {δ : ℝ}

theorem box_le (p : Source μ a) (q : Source ν b) (s : Finset X) (t : Finset Y)
    (hf : ∀ x y, f x y ≤ 1) : onBox μ ν (s,t) f ≤ wt μ s * wt ν t := by
  rw [← side_product,boxMass]
  exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (hf x y) (mul_nonneg (p.1 x) (q.1 y))

theorem restricted (p : Source μ a) (q : Source ν b) (s : Finset X) (t : Finset Y)
    (hf : ∀ x y, f x y ≤ 1) (hd : 1/(2:ℝ)^r ≤ δ)
    (h : 1/(2:ℝ)^r ≤ wt μ s → 1/(2:ℝ)^r ≤ wt ν t →
      mean (Boxes.cond μ s) (Boxes.cond ν t) f ≤ δ) :
    onBox μ ν (s,t) f ≤ δ := by
  rcases le_total (wt μ s) (1/(2:ℝ)^r) with x|x
  · exact (box_le p q s t hf).trans
      ((mul_le_of_le_one_right (nn p.1 _) (Replace.at_most q t)).trans (x.trans hd))
  rcases le_total (wt ν t) (1/(2:ℝ)^r) with y|y
  · exact (box_le p q s t hf).trans
      ((mul_le_of_le_one_left (nn q.1 _) (Replace.at_most p s)).trans (y.trans hd))
  rw [Budget.paid p q]
  exact (mul_le_mul_of_nonneg_left (h x y) (mul_nonneg (nn p.1 _) (nn q.1 _))).trans
    (mul_le_of_le_one_left (le_trans (by positivity) hd)
      ((mul_le_of_le_one_left (nn q.1 _) (Replace.at_most p s)).trans (Replace.at_most q t)))

theorem on_set (μ : X → ℝ) (ν : Y → ℝ) (s : Finset X) (t : Finset Y) (f : X → Y → ℝ) :
    mean μ ν (fun x y => if x ∈ s ∧ y ∈ t then f x y else 0) = onBox μ ν (s,t) f := by
  rw [Replace.integral,mean,← sum_product']
  have e : s ×ˢ t = (univ ×ˢ univ).filter fun z => z.1 ∈ s ∧ z.2 ∈ t := by
    ext
    simp
  rw [e,sum_filter]
  simp only [mul_ite,mul_zero]

end Mean

end PolylogExtractors.SplitState

end

/-! ## How splitting off the check bits affects entropy -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Machine
open Boxes
variable {p : Format} {h : ℕ} {B : Machine p}

/-- Indicator that the response tags pass the decoder check. -/
@[expose] def pass (B : Machine p) (P Q : p.Response) : ℝ :=
  if B.test P Q = none then 0 else 1

theorem pass_le (B : Machine p) (P Q : p.Response) : B.pass P Q ≤ 1 := by
  rw [pass]
  split <;> norm_num

theorem pass_nonneg (B : Machine p) (P Q : p.Response) : 0 ≤ B.pass P Q := by
  rw [pass]
  split <;> norm_num

theorem accepts (B : Machine p) (P Q : p.Response) :
    B.pass P Q = if B.check (body P) (body Q) = tag P + tag Q then 1 else 0 := by
  rw [pass,test]
  by_cases e : tag P+tag Q = B.check (body P) (body Q)
  · simp [e]
  simp [e,Ne.symm e]

/-- Independent responses of min-entropy at least h+2a pass with probability at most 4·2^−a. -/
@[expose] def CheckLaw (B : Machine p) (h : ℕ) :=
  ∀ μ ν : p.Response → ℝ, Source μ (h+2*p.a) → Source ν (h+2*p.a) →
    mean μ ν B.pass ≤ 4 * (1/(2:ℝ)^p.a)

theorem body_light {μ : p.Response → ℝ} (s : Source μ (h+2*p.a))
    {t : Word p.a} {S : Finset p.Response} (u : ∀ x ∈ S, tag x = t)
    (w : 1/(2:ℝ)^(p.a+p.a) ≤ wt μ S) :
    Source (marginalLaw (Boxes.cond μ S) (body (p := p))) h := by
  have d := Folded.input_source (a := h) s w (by omega)
  refine ⟨Net.marg_pos d.1 _,(Net.marg_sum _ _).trans d.2.1,fun z => ?_⟩
  let r : p.Response := Fin.append z t
  rw [marginalLaw,sum_eq_single r]
  · split
    · exact d.2.2 _
    positivity
  · intro x _ ne
    split
    next e =>
      have g : x ∉ S := fun m => ne ((put x).symm.trans (congrArg₂ Fin.append e (u x m)))
      exact ite_eq_right g
    rfl
  simp

end Machine

end PolylogExtractors.SplitState

end

/-! ## Witnesses on each side of a transcript -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Budget
variable {X Y T : Type} [Fintype X] [Fintype Y] {H : X → Y → T} {t : T}

theorem seenLeft {x : X} (h : x ∈ (row H t).1) : ∃ y, H x y = t :=
  (mem_filter.mp h).2

theorem seenRight {y : Y} (h : y ∈ (row H t).2) : ∃ x, H x y = t :=
  (mem_filter.mp h).2

end Budget

end PolylogExtractors.SplitState

end

/-! ## The check rejects two independent diffuse answers -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

theorem Mean.move₂ {X Y T S : Type} [Fintype X] [Fintype Y] [Fintype T] [Fintype S]
    (μ : X → ℝ) (ν : Y → ℝ) (P : X → T) (Q : Y → S) (f : T → S → ℝ) :
    mean μ ν (fun x y => f (P x) (Q y)) = mean (marginalLaw μ P) (marginalLaw ν Q) f := by
  rw [Mean.move μ ν P (fun u y => f u (Q y)),Mean.swap,Mean.move ν _ Q (fun v u => f u v),
    Mean.swap]

namespace Machine
open Boxes
variable {p : Format} {h : ℕ} {B : Machine p}

theorem check_ok {d : ℕ} {F : Word p.m → Word p.m → Word d}
    (ok : Exposed.Holds F h (16*p.a)) (a : 1 ≤ p.a) (l : p.a ≤ d)
    (c : ∀ x y, B.check x y = window p.a 0 (F x y)) : B.CheckLaw h := by
  intro μ ν u v
  have L := Budget.local_words (tag (p := p)) (tag (p := p))
  rw [show (4:ℝ) = 2+2 by norm_num, add_mul]
  apply L.bound u v p.a (by positivity) B.pass_le
  intro t e₁ e₂
  have x := body_light (t := t.1) u (fun z hz => by
    obtain ⟨_,eq⟩ := Budget.seenLeft hz
    exact (Prod.mk.inj eq).1) e₁
  have y := body_light (t := t.2) v (fun z hz => by
    obtain ⟨_,eq⟩ := Budget.seenRight hz
    exact (Prod.mk.inj eq).2) e₂
  let H (x y : Word p.m) := if window p.a 0 (F x y) = t.1+t.2 then (1:ℝ) else 0
  have b := (Mean.move₂ (Boxes.cond μ (Budget.row _ t).1) (Boxes.cond ν (Budget.row _ t).2)
    (body (p := p)) (body (p := p)) H).le.trans (ok.point x y a l (t.1+t.2))
  refine (L.on_leaf _ _ t ?_).le.trans b
  intro P Q e
  rw [B.accepts,c]
  unfold H
  rw [← e]

end Machine

end PolylogExtractors.SplitState

end

/-! ## Restriction to two subprobabilities of light answers -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Machine
open Boxes
variable {p : Format} {h : ℕ} {B : Machine p}

theorem CheckLaw.rare {X Y : Type} [Fintype X] [Fintype Y]
    {μ : X → ℝ} {ν : Y → ℝ} {s : Finset X} {t : Finset Y}
    {P : X → p.Response} {Q : Y → p.Response} {r : ℕ}
    (ok : B.CheckLaw h) (u : Source μ 0) (v : Source ν 0)
    (x : Replace.Light μ s P r) (y : Replace.Light ν t Q r)
    (e : h+3*p.a ≤ r) :
    mean μ ν (fun i j => if i ∈ s ∧ j ∈ t then B.pass (P i) (Q j) else 0) ≤
      4*(1/(2:ℝ)^p.a) := by
  rw [Mean.on_set μ ν s t (fun i j => B.pass (P i) (Q j))]
  refine Mean.restricted u v s t (fun _ _ => B.pass_le _ _)
    (r := p.a) (le_mul_of_one_le_left (by positivity) (by norm_num)) ?_
  intro w z
  rw [Mean.move₂ _ _ P Q B.pass]
  exact ok _ _ (Folded.label_source u w x (by omega)) (Folded.label_source v z y (by omega))

end Machine

end PolylogExtractors.SplitState

end
