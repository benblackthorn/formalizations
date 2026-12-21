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

@[expose] def result (e : Word d ≃ Draw j) (L R : X → Y → Piece n j)
    (x : X) (y : Y) (z : Word d) := Salt.read (L x y) (R x y) (e z)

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

@[expose] def block (x : p.State) := x.1.2

theorem block_onto (p : Format) : Function.Surjective (block (p := p)) :=
  fun u => ⟨((0,u),0),rfl⟩

abbrev SeedMap (p : Format) := p.State → p.State → Word p.d
abbrev Change (p : Format) := p.State → p.State

@[expose] def keyReport (K : SeedMap p) (f g : Change p) (X Y : p.State) :=
  if f X = X ∧ g Y = Y then none else some (K (f X) (g Y))

@[expose] def entropy (μ : p.State → ℝ) (h : ℕ) :=
  Source (marginalLaw μ (block (p := p))) h

@[expose] def KeyRight (K : SeedMap p) (h : ℕ) :=
  ∀ μ ν : p.State → ℝ, Source μ 0 → Source ν 0 → entropy (p := p) μ (3*h) →
    entropy (p := p) ν (3*h) →
  ∀ (f g : Change p) (T : p.State → Option (Word p.d) → Word p.d → ℝ),
    (∀ y m z, 0 ≤ T y m z ∧ T y m z ≤ 1) →
    mean μ ν (fun x y => T y (keyReport (p := p) K f g x y) (K x y) -
      avg (T y (keyReport (p := p) K f g x y))) ≤ 4 * (1/(2:ℝ)^p.a)

structure KeyLaw (K : SeedMap p) (h : ℕ) : Prop where
  right : KeyRight (p := p) K h
  left : KeyRight (p := p) (fun y x => K x y) h

namespace Salt
open Tower
variable {j : ℕ} (c : p.e = deg j)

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
