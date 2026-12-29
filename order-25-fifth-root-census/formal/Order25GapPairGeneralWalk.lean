module

public import Order25GapPairGeneralRank

public section

/- A return fixes a labelled state, not merely a first coordinate. The key numbered i is i*h. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.General

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open LegendrePairs.Order25.Lines (tone tone_zero)
/-- A state at fixed fibre and nonzero step records a row and a nonzero row difference. -/
abbrev State := F × NZ

/-- Recover the next row by adding the state difference in the current permutation. -/
def arrive (P : Rays) (k : F) (u : State) : F :=
  (P k).symm (P k u.1+u.2.val)

theorem arrive_read (P : Rays) (k : F) (u : State) :
    P k (arrive P k u) - P k u.1 = u.2.val := by
  rw [arrive,Equiv.apply_symm_apply]
  ring

theorem arrive_ne (P : Rays) (k : F) (u : State) : arrive P k u ≠ u.1 := by
  intro e
  have h := arrive_read P k u
  rw [e,sub_self] at h
  exact u.2.property h.symm

/-- Move to the next row and measure its difference from the old row in the next fibre. -/
def drive (P : Rays) (h : NZ) (k : F) (u : State) : State :=
  (arrive P k u,⟨P (k+h.val) (arrive P k u) - P (k+h.val) u.1,
    sub_ne_zero.mpr (fun e => arrive_ne P k u ((P _).injective e))⟩)

/-- Evaluate a mode at the state in fibre k with fixed first frequency h. -/
@[expose]
def siteValue (x : Modes) (h : NZ) (k : F) (u : State) : ℂ :=
  x (u.1,k) (h.val,u.2.val)

theorem forward {P : Rays} {T : PhaseTable} {x : Modes} (e : Paths P T x)
    (h : NZ) (k : F) (u : State) :
    siteValue x h k u =
      tone (-(toll T (u.1,k) (arrive P k u,k+h.val))) *
      siteValue x h (k+h.val) (drive P h k u) := by
  have pair := e (u.1,k) (arrive P k u,k+h.val)
  simp only [startRay,endRay,arrive_read,show k+h.val-k=h.val by ring] at pair
  exact pair

theorem next_key_packet (P : Rays) (h : NZ) (k : F) (u : State) :
    (advance P (u.1,k) (h.val,u.2.val),
      endRay P (u.1,k) (advance P (u.1,k) (h.val,u.2.val))) =
    (((drive P h k u).1,k+h.val),(h.val,(drive P h k u).2.val)) := by
  have edge : startRay P (u.1,k) (arrive P k u,k+h.val) = (h.val,u.2.val) := by
    apply Prod.ext
    · change k+h.val-k=h.val
      ring
    · exact arrive_read P k u
  have pick := next_start P (u.1,k) (arrive P k u,k+h.val)
  rw [edge] at pick
  rw [pick]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · change k+h.val-k=h.val
      ring
    · rfl

/-- The sequence of states follows the prescribed moves around the fibres ih. -/
def Route (P : Rays) (h : NZ) (f : F → State) : Prop :=
  ∀ i, f (i+1) = drive P h (i*h.val) (f i)

/-- In each visited fibre the permuted row lies halfway between its two neighbors. -/
@[expose]
def Midpoints (P : Rays) (h : NZ) (s : F → F) : Prop :=
  ∀ i, P (i*h.val) (s (i+1)) + P (i*h.val) (s (i-1)) =
    2 * P (i*h.val) (s i)

/-- A permutation of the five rows satisfies the midpoint equations with the given initial state. -/
@[expose]
def Closed (P : Rays) (h : NZ) (u : State) : Prop :=
  ∃ s : Equiv.Perm F, Midpoints P h s ∧ s 0 = u.1 ∧ P 0 (s 1)-P 0 (s 0) = u.2.val

variable {P : Rays} {h : NZ} {f : F → State}

theorem step_read (e : Route P h f) (i : F) :
    (f (i+1)).1 = arrive P (i*h.val) (f i) ∧
    (f (i+1)).2.val = P ((i+1)*h.val) (f (i+1)).1 - P ((i+1)*h.val) (f i).1 := by
  rw [e i,add_mul,one_mul]
  exact ⟨rfl,rfl⟩

theorem incoming (e : Route P h f) (i : F) :
    (f i).2.val = P (i*h.val) (f i).1 - P (i*h.val) (f (i-1)).1 := by
  simpa only [sub_add_cancel] using (step_read e (i-1)).2

theorem outgoing (e : Route P h f) (i : F) :
    P (i*h.val) (f (i+1)).1 - P (i*h.val) (f i).1 = (f i).2.val := by
  rw [(step_read e i).1,arrive_read]

theorem route_midpoints (e : Route P h f) :
    Midpoints P h (fun i => (f i).1) := by
  intro i
  have d := (outgoing e i).trans (incoming e i)
  exact (show ∀ a b c : F, a-b=b-c → a+c=2*b by decide) _ _ _ d

theorem separate (e : Route P h f) :
    Function.Injective (fun i => (f i).1) := by
  have adjacent (i : F) : (f (i+1)).1 ≠ (f i).1 := by
    rw [(step_read e i).1]
    exact arrive_ne _ _ _
  have skip (i : F) : (f (i+2)).1 ≠ (f i).1 := by
    intro c
    have m := route_midpoints e (i+1)
    rw [show i+1+1=i+2 by ring,show i+1-1=i by ring] at m
    dsimp only at m
    rw [c] at m
    apply adjacent i
    apply (P ((i+1)*h.val)).injective
    exact (show ∀ x y : F, x+x=2*y → y=x by decide) _ _ m
  intro i j eq
  rcases (show ∀ a b : F, a=b ∨ a=b+1 ∨ b=a+1 ∨ a=b+2 ∨ b=a+2 by decide) i j with
    same|step₁|step₂|skip₁|skip₂
  · exact same
  · subst i; exact (adjacent j eq).elim
  · subst j; exact (adjacent i eq.symm).elim
  · subst i; exact (skip j eq).elim
  · subst j; exact (skip i eq.symm).elim

theorem closed_of_route (e : Route P h f) : Closed P h (f 0) := by
  let s := fun i => (f i).1
  have inj : Function.Injective s := separate e
  let r : Equiv.Perm F := Equiv.ofBijective s
    ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  refine ⟨r,route_midpoints e,rfl,?_⟩
  change P 0 (f 1).1 - P 0 (f 0).1 = (f 0).2.val
  simpa only [zero_add,zero_mul] using outgoing e 0

/-- Read one of five states by the residue of its position in the cycle. -/
def cycleAt (u₀ u₁ u₂ u₃ u₄ : State) (i : F) : State :=
  if i=0 then u₀ else if i=1 then u₁ else if i=2 then u₂ else if i=3 then u₃ else u₄

theorem close_five (u₀ u₁ u₂ u₃ u₄ : State)
    (e₁ : u₁=drive P h (0*h.val) u₀) (e₂ : u₂=drive P h (1*h.val) u₁)
    (e₃ : u₃=drive P h (2*h.val) u₂) (e₄ : u₄=drive P h (3*h.val) u₃)
    (e₀ : u₀=drive P h (4*h.val) u₄) : Closed P h u₀ := by
  have route : Route P h (cycleAt u₀ u₁ u₂ u₃ u₄) := by
    intro i
    rcases (show ∀ i : F, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by decide) i with
      rfl|rfl|rfl|rfl|rfl
    · exact e₁
    · exact e₂
    · exact e₃
    · exact e₄
    · exact e₀
  exact closed_of_route route

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.General
end
