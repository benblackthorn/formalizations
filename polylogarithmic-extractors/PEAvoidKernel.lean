module

public import PEStoryCarrier

public section
noncomputable section

open PolylogExtractors.Replace renaming batch → listWord

/-! # The two projections on an adjacent pair -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick
local notation "𝔽" => ZMod 2
variable {n m d h r l w v p J q H : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

theorem trim_trim (hp : p ≤ v) (z : Word n) :
    window p 0 (window v 0 z) = window p 0 z := by
  funext i
  have e := Window.get (window v 0 z) (Fin.castLE hp i)
  simpa only [window,Nat.zero_add,Fin.val_castLE] using e

theorem first_join (P : Word n →ₗ[𝔽] Word v) (Q : Word n →ₗ[𝔽] Word m) :
    (Six.cut (v+m) v 0).comp (join P Q) = P := by
  exact LinearMap.ext fun z => Lengths.appended (P z) (Q z)

theorem second_join (P : Word n →ₗ[𝔽] Word v) (Q : Word n →ₗ[𝔽] Word m) :
    (Six.cut (v+m) m v).comp (join P Q) = Q := by
  exact LinearMap.ext fun z => Readout.window_append_right (P z) (Q z)

end PolylogExtractors.Comparison

end

/-! ## Injectivity of the transpose of the initial segment map -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick
local notation "𝔽" => ZMod 2
variable {n m d h r l w v p J q H : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

/-- First coordinates preserve nonzero output characters. -/
theorem cut_onto (h : m ≤ n) : Function.Injective (Flat.transpose (Six.cut n m 0)) := by
  have hs : Function.Surjective (Six.cut n m 0) := Window.onto h
  intro a b he
  have ht : Flat.linear a = Flat.linear b := by
    refine LinearMap.ext fun z => ?_
    obtain ⟨u,rfl⟩ := hs z
    have h₁ := Flat.linear_coords ((Flat.linear a).comp (Six.cut n m 0))
    have h₂ := Flat.linear_coords ((Flat.linear b).comp (Six.cut n m 0))
    change Flat.coords ((Flat.linear a).comp (Six.cut n m 0)) =
      Flat.coords ((Flat.linear b).comp (Six.cut n m 0)) at he
    rw [he] at h₁
    exact congrArg (fun L => L u) (h₁.symm.trans h₂)
  simpa using congrArg Flat.coords ht

end PolylogExtractors.Comparison

end

/-! ## Histories of local messages and linear answers -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick
local notation "𝔽" => ZMod 2
variable {n m d h : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

/-- For a fixed transcript, the local messages select a rectangle. The
other constraints are one linear system on the input word. -/
structure Log (U : X → Y → Word n) (ι : Type) (m : ℕ) where
  /-- Transcript index realized by the given input pair. -/
  atPair : X → Y → ι
  /-- Row condition defining the transcript's rectangle. -/
  left : ι → X → Prop
  /-- Column condition defining the transcript's rectangle. -/
  right : ι → Y → Prop
  /-- Linear queries on the joint word prescribed by this transcript. -/
  map : ι → Word n →ₗ[𝔽] Word m
  /-- Required answers to the transcript's linear queries. -/
  value : ι → Word m
  fiber : ∀ x y i, atPair x y = i ↔
    left i x ∧ right i y ∧ map i (U x y) = value i

variable {ι α β : Type}

namespace Log

/-- Empty transcript imposing no restrictions on either input. -/
@[expose] def start (U : X → Y → Word n) : Log U Unit 0 where
  atPair _ _ := ()
  left _ _ := True
  right _ _ := True
  map _ := 0
  value _ := 0
  fiber _ _ _ := by simp

/-- Append one local message per side while keeping the linear constraints. -/
@[expose] def messages (L : Log U ι m) (A : ι → X → α) (B : ι → Y → β) :
    Log U (ι × α × β) m where
  atPair x y := let i := L.atPair x y; (i, A i x, B i y)
  left i x := L.left i.1 x ∧ A i.1 x = i.2.1
  right i y := L.right i.1 y ∧ B i.1 y = i.2.2
  map i := L.map i.1
  value i := L.value i.1
  fiber := by
    rintro x y ⟨i,a,b⟩
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨rfl,rfl,rfl⟩
      obtain ⟨h,k,e⟩ := (L.fiber x y _).mp rfl
      exact ⟨⟨h,rfl⟩,⟨k,rfl⟩,e⟩
    · rintro ⟨⟨h,rfl⟩,⟨k,rfl⟩,e⟩
      have eq := (L.fiber x y i).mpr ⟨h,k,e⟩
      rw [eq]
      exact ⟨rfl,rfl,rfl⟩

end Log

end PolylogExtractors.Comparison

end

/-! ## One query per member of a finite family -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick
local notation "𝔽" => ZMod 2
variable {n m d h : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}
variable {ι : Type} [Fintype ι]
theorem list_injective : Function.Injective (listWord (I := ι) (l := d)) := by
  intro f g e
  have h := congrArg Strip.unpack e
  rw [listWord, listWord, Strip.read, Strip.read] at h
  exact funext fun i => by simpa using congrFun h (Fintype.equivFin ι i)

/-- Stack a finite family of linear reads into one output word. -/
@[expose] def collect (R : ι → Word n →ₗ[𝔽] Word d) :
    Word n →ₗ[𝔽] Word (Fintype.card ι*d) where
  toFun z := listWord fun i => R i z
  map_add' x y := by simp only [map_add]; rfl
  map_smul' c x := by simp only [map_smul]; rfl

theorem collect_eq (R : ι → Word n →ₗ[𝔽] Word d)
    (x : Word n) (t : ι → Word d) :
    collect R x = listWord t ↔ ∀ i, R i x = t i :=
  by
    change listWord (fun i => R i x) = listWord t ↔ _
    rw [list_injective.eq_iff]
    exact funext_iff

theorem rows_collect (R : ι → Word n →ₗ[𝔽] Word d) {B : Submodule 𝔽 (Word n)}
    (h : ∀ i, rows (R i) ≤ B) : rows (collect R) ≤ B := by
  rintro _ ⟨a,rfl⟩
  let Z := fun i => Flat.transpose (R ((Fintype.equivFin ι).symm i)) (Strip.unpack a i)
  have he : Flat.transpose (collect R) a = ∑ i, Z i := by
    funext k
    refine Eq.trans ?_ (Finset.sum_apply k univ Z).symm
    change (∑ j, (collect R (Pi.single k 1)) j * a j) = _
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    change (∑ j, listWord (fun i => R i (Pi.single k 1)) (finProdFinEquiv (i,j)) *
        a (finProdFinEquiv (i,j))) =
      Flat.linear (Strip.unpack a i) (R ((Fintype.equivFin ι).symm i) (Pi.single k 1))
    simp [Flat.eval_linear,listWord,Strip.pack,Strip.unpack]
  rw [he]
  exact B.sum_mem (fun i _ => h _ ⟨_,rfl⟩)

end PolylogExtractors.Comparison

end

/-! ## Recording simultaneous answers -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick
local notation "𝔽" => ZMod 2
variable {n m d h : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}
variable {ι κ : Type} [Fintype κ]
namespace Log

/-- Record a family of linear answers chosen by the current transcript. -/
@[expose] def listen (L : Log U ι m) (R : ι → κ → Word n →ₗ[𝔽] Word d) :
    Log U (ι × (κ → Word d)) (m+Fintype.card κ*d) where
  atPair x y := let i := L.atPair x y; (i, fun j => R i j (U x y))
  left i x := L.left i.1 x
  right i y := L.right i.1 y
  map i := join (L.map i.1) (collect (R i.1))
  value i := Fin.append (L.value i.1) (listWord i.2)
  fiber := by
    rintro x y ⟨i,t⟩
    simp only [Prod.mk.injEq, join_eq, collect_eq]
    constructor
    · rintro ⟨rfl,rfl⟩
      obtain ⟨h,k,e⟩ := (L.fiber x y _).mp rfl
      exact ⟨h,k,e,fun _ => rfl⟩
    · rintro ⟨h,k,e,z⟩
      have eq := (L.fiber x y i).mpr ⟨h,k,e⟩
      rw [eq]
      exact ⟨rfl,funext z⟩

theorem contained (L : Log U ι m) (R : ι → κ → Word n →ₗ[𝔽] Word d)
    (i : ι × (κ → Word d)) {B : Submodule 𝔽 (Word n)}
    (h : rows (L.map i.1) ≤ B) (r : ∀ j, rows (R i.1 j) ≤ B) :
    rows ((L.listen R).map i) ≤ B :=
  (rows_join _ _).trans (sup_le h (rows_collect _ r))

end Log

end PolylogExtractors.Comparison

end

/-! ## Histories at the start of a round -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick Compression
local notation "𝔽" => ZMod 2
variable {n m d h r l w J q H : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

/-- The head map is fixed. It reads the first key from a long answer.
Both read families are linear for every fixed key. -/
structure Reads (l w d : ℕ) where
  /-- Linear read producing a long answer for each key. -/
  draw : Word d → Word l →ₗ[𝔽] Word w
  /-- Fixed surjective projection supplying the key for the short read. -/
  head : Word w →ₗ[𝔽] Word d
  /-- Linear read of the long answer selected by a short key. -/
  short : Word d → Word w →ₗ[𝔽] Word d
  onto : Function.Injective (Flat.transpose head)

/-- A history knows the keys for generating each current long answer.
It does not include those answers. -/
structure Stage (U : X → Y → Word n) (r d : ℕ) where
  /-- Type indexing possible histories before the next long read. -/
  Index : Type
  /-- Finite enumeration used to count the stage's histories. -/
  inst : Fintype Index
  /-- Number of linear answer bits recorded so far. -/
  len : ℕ
  /-- Transcript describing which input pairs realize each history. -/
  log : Log U Index len
  /-- Keys for the distinguished read and all rivals at each history. -/
  keys : Index → Bundle r d

namespace Stage

instance finite (A : Stage U r d) : Fintype A.Index := A.inst

variable (A : Stage U r d) (R : Reads l w d) (O : Marks r → Word n →ₗ[𝔽] Word l)

/-- Long read of the marked projection using its current key. -/
@[expose] def words (i : A.Index) (j : Marks r) : Word n →ₗ[𝔽] Word w :=
  (R.draw (A.keys i j)).comp (O j)

/-- Project each marked long answer to its intermediate key. -/
@[expose] def heads (i : A.Index) (j : Marks r) : Word n →ₗ[𝔽] Word d :=
  R.head.comp (A.words R O i j)

/-- Short read of each long answer using the proposed key at that mark. -/
@[expose] def answers (i : A.Index) (b : Bundle r d) (j : Marks r) :
    Word n →ₗ[𝔽] Word d :=
  (R.short (b j)).comp (A.words R O i j)

/-- Record heads and short answers, then adopt the answers as new keys. -/
@[expose] def advance : Stage U r d where
  Index := (A.Index × Bundle r d) × Bundle r d
  inst := inferInstance
  len := A.len + Fintype.card (Marks r)*d + Fintype.card (Marks r)*d
  log := (A.log.listen (A.heads R O)).listen fun i => A.answers R O i.1 i.2
  keys i := i.2

/-- Current keys at the transcript realized by the input pair. -/
@[expose] def actual (x : X) (y : Y) := A.keys (A.log.atPair x y)

/-- The stored keys evolve by the same coordinatewise iteration as the algorithm. -/
theorem evolve (x : X) (y : Y) (j : Marks r) :
    (A.advance R O).actual x y j =
      let W := R.draw (A.actual x y j) (O j (U x y))
      R.short (R.head W) W := rfl

end Stage

end PolylogExtractors.Comparison

end

/-! ## The rank cost of disclosing rival answers -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick Compression
local notation "𝔽" => ZMod 2
variable {n m d h r l w J q H : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

/-- Row spaces of any selected subfamily. -/
@[expose] def hull (W : Marks r → Word n →ₗ[𝔽] Word m) (I : Finset (Fin r)) :=
  I.sup fun i => rows (W (some i))

theorem hull_le {W : Marks r → Word n →ₗ[𝔽] Word m} {I : Finset (Fin r)}
    {B : Submodule 𝔽 (Word n)} : hull W I ≤ B ↔ ∀ i ∈ I, rows (W (some i)) ≤ B :=
  Finset.sup_le_iff

theorem under_hull (W : Marks r → Word n →ₗ[𝔽] Word m) {I : Finset (Fin r)}
    {i : Fin r} (hi : i ∈ I) : rows (W (some i)) ≤ hull W I :=
  hull_le.mp le_rfl i hi

theorem hull_mono (W : Marks r → Word n →ₗ[𝔽] Word m) {I K : Finset (Fin r)}
    (h : I ⊆ K) : hull W I ≤ hull W K :=
  hull_le.mpr fun _ hi => under_hull W (h hi)

theorem dim_add (A B : Submodule 𝔽 (Word n)) :
    Module.finrank 𝔽 (A ⊔ B : Submodule 𝔽 (Word n)) ≤
      Module.finrank 𝔽 A + Module.finrank 𝔽 B :=
  (Nat.le_add_right _ _).trans_eq (A.finrank_sup_add_finrank_inf_eq B)

theorem dim_hull (W : Marks r → Word n →ₗ[𝔽] Word m) (I : Finset (Fin r)) :
    Module.finrank 𝔽 (hull W I) ≤ I.card*m := by
  induction I using Finset.induction_on with
  | empty => rw [hull, Finset.sup_empty]; simp
  | @insert a I ha ih =>
    rw [card_insert_of_notMem ha,Nat.succ_mul,Nat.add_comm]
    unfold hull at *
    rw [sup_insert]
    exact (dim_add _ _).trans (Nat.add_le_add (rows_size _) ih)

/-- Span of the distinguished query rows and all rival rows. -/
@[expose] def allRows (W : Marks r → Word n →ₗ[𝔽] Word m) :=
  rows (W none) ⊔ hull W univ

theorem member_all (W : Marks r → Word n →ₗ[𝔽] Word m) (j : Marks r) :
    rows (W j) ≤ allRows W := by
  cases j with
  | none => exact le_sup_left
  | some i => exact (under_hull W (mem_univ i)).trans le_sup_right

theorem dim_all (W : Marks r → Word n →ₗ[𝔽] Word m) :
    Module.finrank 𝔽 (allRows W) ≤ (r+1)*m := by
  refine (dim_add _ _).trans ((Nat.add_le_add (rows_size _) (dim_hull W univ)).trans ?_)
  rw [card_univ,Fintype.card_fin,Nat.succ_mul,Nat.add_comm]

end PolylogExtractors.Comparison

end

/-! ## Annihilator of an affine set of row frequencies -/

section

open Classical Finset
namespace PolylogExtractors.Avoid
local notation "𝔽" => ZMod 2
variable {N s w k b H : ℕ}

theorem swap (x y : Word N) :
    Flat.linear x y = Flat.linear y x := by
  simp [Flat.eval_linear, mul_comm]

theorem add (x y z : Word N) :
    Flat.linear (x+y) z = Flat.linear x z + Flat.linear y z := by
  rw [swap, map_add, swap z x, swap z y]

theorem dual (L : Word N →ₗ[𝔽] Word w) (x : Word w) (y : Word N) :
    Flat.linear (Flat.transpose L x) y = Flat.linear x (L y) := by
  change Flat.linear (Flat.coords ((Flat.linear x).comp L)) y = _
  rw [Flat.linear_coords]
  rfl

theorem space (E : Word b →ₗ[𝔽] Word N) (z : Word N) :
    ∃ l : ℕ, N ≤ b+1+l ∧ ∃ L : Word l →ₗ[𝔽] Word N, Function.Injective L ∧
      ∀ u x, Flat.linear (z + E u) (L x) = 0 := by
  let G := (Flat.transpose E).prod (Flat.linear z)
  let K := LinearMap.ker G
  let l := Module.finrank 𝔽 K
  let e : K ≃ₗ[𝔽] Word l := (Module.finBasis 𝔽 K).equivFun
  let L := K.subtype.comp e.symm.toLinearMap
  refine ⟨l, ?_, L, K.subtype_injective.comp e.symm.injective, ?_⟩
  · have hi := G.finrank_range_add_finrank_ker
    have hu := (LinearMap.range G).finrank_le
    rw [Module.finrank_prod, Module.finrank_self] at hu
    have hn : Module.finrank 𝔽 (Word N) = N := by simp [Word]
    have hb : Module.finrank 𝔽 (Word b) = b := by simp [Word]
    exact hn.ge.trans (hi.ge.trans (Nat.add_le_add_right (by rw [hb] at hu; exact hu) _))
  · intro u x
    have h : G (L x) = 0 := (e.symm x).property
    have ha : Flat.transpose E (L x) = 0 := congrArg Prod.fst h
    have hz : Flat.linear z (L x) = 0 := congrArg Prod.snd h
    rw [add, hz, zero_add, swap, ← dual, ha, swap, map_zero]

theorem deficient {l : ℕ} (E : Word N →ₗ[𝔽] Word w) (L : Word l →ₗ[𝔽] Word N)
    {a : Word w} (ha : a ≠ 0) (h : ∀ x, Flat.linear (Flat.transpose E a) (L x) = 0) :
    ¬ Function.Surjective (E ∘ L) := by
  intro onto
  have he : Flat.linear a = 0 := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := onto y
    exact (dual E a (L x)).symm.trans (h _)
  apply ha
  rw [← Flat.coords_linear a, he]
  rfl

end PolylogExtractors.Avoid

end
