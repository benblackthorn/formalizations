module

public import ConductorDescent.Further.AtFortyFour.Fibres.TwoPlaces
import Mathlib.Algebra.GroupWithZero.Units.Equiv

/-!
# Normalizing the two translates

Every nonzero difference is a square or the negative of a square.
An affine change with square slope places the two origins at zero
and one, without changing the common six-set.
-/

public section

namespace ConductorDescent.FortyFour

/-- The two normalized origins on the eleven-cycle, zero for false and one for true. -/
@[expose]
def offset (b : Bool) : J := if b then 1 else 0

/-- Put the fibre tag on the translate of the six-set selected by its origin bit and zero
elsewhere. -/
@[expose]
def digits (u : Tags) (z : Route) (c : I) (j : J) : ZMod 3 :=
  if j - offset (z c) ∈ six then u c else 0

/-- The necessary balance conditions with zero origin on each empty fibre and on some occupied
fibre. -/
abbrev Reduced (u : Tags) (z : Route) :=
  Needed u z ∧ (∀ c, u c = 0 → z c = false) ∧ ∃ c, u c ≠ 0 ∧ z c = false

private theorem slope (a b : J) (ne : a ≠ b) :
    ∃ t m : J, m ∈ residues ∧ ((a = t ∧ b = t+m) ∨ (b = t ∧ a = t+m)) := by
  revert a b
  decide +kernel

private theorem affine {u : Tags} {v : I → J} (h : Needed u v) :
    ∃ (t m : J) (z : Route), m ∈ residues ∧ Reduced u z ∧
      ∀ c, u c ≠ 0 → v c = t + m * offset (z c) := by
  obtain ⟨a,b,cover⟩ := two_places h
  by_cases same : ∃ t, ∀ c, u c ≠ 0 → v c = t
  · obtain ⟨t, ht⟩ := same
    obtain ⟨c, hc⟩ := h.1 true
    refine ⟨t,1,fun _ => false,by decide,⟨?_, fun _ _ => rfl,
      ⟨c,hc ▸ colour_ne true,rfl⟩⟩,?_⟩
    · apply recode_needed h
      exact fun c d ec ed => by simp [ht c ec, ht d ed]
    intro d hd
    simp [ht _ hd, offset]
  have ne : a ≠ b := fun e => same ⟨b, fun c hc => (cover c hc).elim
    (fun ha => ha.trans e) id⟩
  obtain ⟨t,m,hm,order⟩ := slope a b ne
  have choose (c) (hc : u c ≠ 0) : v c = t ∨ v c = t+m := by
    rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact cover c hc
    exact (cover c hc).symm
  let z (c : I) := decide (u c ≠ 0 ∧ v c ≠ t)
  have desc (c : I) (hc : u c ≠ 0) : v c = t + m * offset (z c) := by
    by_cases e : v c = t
    · simp [z, e, offset]
    simpa [z, hc, e, offset] using (choose c hc).resolve_left e
  refine ⟨t,m,z,hm,⟨?_,fun c hc => by simp [z, hc],?_⟩,desc⟩
  · apply recode_needed h
    intro c d hc hd
    constructor
    · intro e
      exact (desc _ hd).trans (by rw [e, ← desc _ hc])
    intro e
    simp [z,hc,hd,e]
  by_contra! all
  apply same
  refine ⟨t+m, fun c hc => ?_⟩
  apply (choose c hc).resolve_left
  intro e
  exact all c hc (by simp [z, e])

variable {G : Type*} [CommGroup G] {k : Bool}

theorem slope_ne (m : J) (hm : m ∈ residues) : m ≠ 0 := by
  revert m
  decide

private theorem stable (m : J) (hm : m ∈ residues) (j : J) :
    m*j ∈ six ↔ j ∈ six := by
  revert m j
  decide +kernel

/-- Reindex positions by `j ↦ t + m * j` with square slope, scaling lags by `m`. -/
noncomputable def Chart.affine (f : Chart k G) (t m : J) (hm : m ∈ residues) :
    Chart k G := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  let d := Equiv.mulLeft₀ m (slope_ne m hm)
  refine ⟨((Equiv.refl I).prodCongr (d.trans (Equiv.addLeft t))).trans f.point,
    ((Equiv.refl I).prodCongr d).trans f.lag, ?_⟩
  intro c e i j
  change f.point (c,t+m*i) * f.lag (e,m*j) = f.point (plus k c e,t+m*(i+j))
  rw [f.move, mul_add, add_assoc]

theorem small_layout [Fintype G] {n : ℕ} (H : Higher 3 n G) :
    ∃ (k : Bool) (f : Chart k G) (u : Tags) (z : Route),
      Reduced u z ∧ ∀ c j, (code H f c j : ZMod 3) = digits u z c j := by
  obtain ⟨k, f, cl⟩ := higher_masks H
  obtain ⟨u,v,e⟩ := label_fibres cl
  obtain ⟨t,m,z,hm,r,desc⟩ := affine (e.necessary cl)
  refine ⟨k, f.affine t m hm, u, z, r, fun c j => ?_⟩
  change (code H f c (t+m*j) : ZMod 3) = _
  rw [e.word, digits]
  by_cases h : u c = 0
  · simp [h]
  rw [desc c h, add_sub_add_left_eq_sub, ← mul_sub]
  simp only [stable m hm]

end ConductorDescent.FortyFour
