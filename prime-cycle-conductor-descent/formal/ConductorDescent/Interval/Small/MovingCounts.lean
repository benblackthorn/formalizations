module

public import ConductorDescent.Basic.ListIdentities
public import ConductorDescent.Interval.Small.Cancellation
import ConductorDescent.SmallNorm.PowerMultiplicity

/-!
# Counting the labels and the pairs with equal labels
-/

public section

namespace ConductorDescent.Interval.Small

open Boundary SmallNorm Finset Strict Time
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ}

namespace SingleShift

/-- Projecting a full cycle either leaves a common label or gives one
of each label. -/
@[expose]
def mass (p m d c : ℕ) : Prop :=
  if d = p ∧ ¬p ∣ m then c = 1 else c = 0 ∨ c = d

/-- Equal-label ordered pairs within a projected cycle of length d, including the diagonal. -/
@[expose]
def self (p m d : ℕ) : ℕ := if d = p ∧ ¬p ∣ m then d else d * d

/-- Possible equal-label pair counts from a projected d-cycle to a projected e-cycle. -/
@[expose]
def joint (p m d e c : ℕ) : Prop :=
  if d = p ∧ ¬p ∣ m then c = e else
  if e = p ∧ ¬p ∣ m then c = d else c = 0 ∨ c = d * e

/-- On projecting the row of three cycles, count the sites labelled one
and the ordered pairs with equal labels. -/
@[expose]
def counts (p m x y z c h : ℕ) : Prop :=
  ∃ b₁ b₂ b₃ b₁₂ b₁₃ b₂₃ : ℕ,
    mass p m x b₁ ∧ mass p m y b₂ ∧ mass p m z b₃ ∧
    joint p m x y b₁₂ ∧ joint p m x z b₁₃ ∧ joint p m y z b₂₃ ∧
    c = b₁ + b₂ + b₃ ∧
    h = self p m x + self p m y + self p m z + 2 * (b₁₂ + b₁₃ + b₂₃)

variable {d e : ℕ} {a b : ℂ}

private theorem full (pp : p.Prime) (dp : d.Prime) (dv : d ∣ m * p) (no : ¬(d = p ∧ ¬p ∣ m)) :
    d ∣ m := by
  by_cases h : d ∣ m
  · exact h
  have eq : d = p := by
    exact (Nat.prime_dvd_prime_iff_eq dp pp).mp ((dp.dvd_mul.mp dv).resolve_left h)
  exact (no ⟨eq, eq ▸ h⟩).elim

private theorem block (hk : 0 < k) (pp : p.Prime) (dp : d.Prime) (ha : a ∈ roots k)
    (dv : d ∣ m * p) (atp : (a ^ m) ^ p = 1) :
    mass p m d (powerCount m 1 (cycleBag d a)) ∧
    links m 1 (cycleBag d a) (cycleBag d a) = self p m d := by
  unfold mass self
  split
  · rename_i u
    obtain ⟨rfl, no⟩ := u
    have cop := dp.coprime_iff_not_dvd.mpr no
    rw [count_coprime hk ha dp cop, one_pow, atp, ite_eq_left rfl]
    exact ⟨rfl, links_full hk dp cop ha (by show (1 : ℂ) ^ d = 1; simp)⟩
  rename_i no
  have dx := full pp dp dv no
  rw [links_block (full_block dp (letter_ne_zero hk.ne' ha)) dx, div_one,
    card_cycleBag, count_full dp dx, count_full dp dx, ite_eq_left rfl]
  split <;> simp

private theorem cross_uniform (hk : 0 < k) (pp : p.Prime) (ha : a ∈ roots k)
    (cop : p.Coprime m) (atp : (a ^ m) ^ p = 1)
    (h : ∀ x ∈ X, (x ^ m) ^ p = 1) :
    links m 1 X (cycleBag p a) = X.card := by
  induction X using Multiset.induction_on with
  | empty => simp [links]
  | cons x X ih =>
    have h' := h x (Multiset.mem_cons_self _ _)
    rw [← Multiset.singleton_add, links_left, ih (fun y hy => h y (Multiset.mem_cons_of_mem hy))]
    simp [links, count_coprime hk ha pp cop, h', atp, add_comm]

private theorem cross (hk : 0 < k) (pp : p.Prime) (dp : d.Prime) (ep : e.Prime)
    (ha : a ∈ roots k) (hb : b ∈ roots k) (dv : d ∣ m * p) (ev : e ∣ m * p)
    (l : ∀ x ∈ cycleBag d a, (x ^ m) ^ p = 1) (r : ∀ x ∈ cycleBag e b, (x ^ m) ^ p = 1) :
    joint p m d e (links m 1 (cycleBag d a) (cycleBag e b)) := by
  unfold joint
  split
  · rename_i u
    obtain ⟨rfl, no⟩ := u
    have rev : links m 1 (cycleBag d a) (cycleBag e b) =
        links m 1 (cycleBag e b) (cycleBag d a) := by
      simpa using links_reverse (one_ne_zero : (1 : ℂ) ≠ 0) m (cycleBag d a) (cycleBag e b)
    rw [rev, cross_uniform hk dp ha (dp.coprime_iff_not_dvd.mpr no) (l a (cycle_origin dp a)) r,
      card_cycleBag]
  rename_i ld
  split
  · rename_i u
    obtain ⟨rfl, no⟩ := u
    rw [cross_uniform hk ep hb (ep.coprime_iff_not_dvd.mpr no) (r b (cycle_origin ep b)) l,
      card_cycleBag]
  rename_i rd
  rw [links_block (full_block dp (letter_ne_zero hk.ne' ha)) (full pp dp dv ld),
    card_cycleBag, div_one, count_full ep (full pp ep ev rd)]
  split <;> simp


theorem tally {x y z : ℕ} (hk : 0 < k) (pp : p.Prime)
    (xp : x.Prime) (yp : y.Prime) (zp : z.Prime)
    (xd : x ∣ m * p) (yd : y ∣ m * p) (zd : z ∣ m * p)
    (h : Three k x y z X) (pow : ∀ w ∈ X, (w ^ m) ^ p = 1) :
    counts p m x y z (powerCount m 1 X) (links m 1 X X) := by
  obtain ⟨_, a, ha, _, ⟨_, _, b, hb, c, hc, rfl⟩, rfl⟩ := h
  let U := cycleBag x a
  let V := cycleBag y b
  let W := cycleBag z c
  have l (v) (hv : v ∈ U) := pow v (Multiset.mem_add.mpr (.inl hv))
  have o (v) (hv : v ∈ V) := pow v (Multiset.mem_add.mpr
    (.inr (Multiset.mem_add.mpr (.inl hv))))
  have r (v) (hv : v ∈ W) := pow v (Multiset.mem_add.mpr
    (.inr (Multiset.mem_add.mpr (.inr hv))))
  obtain ⟨ua, uu⟩ := block hk pp xp ha xd (l _ (cycle_origin xp a))
  obtain ⟨vb, vv⟩ := block hk pp yp hb yd (o _ (cycle_origin yp b))
  obtain ⟨wc, ww⟩ := block hk pp zp hc zd (r _ (cycle_origin zp c))
  have rev (Y Z : Multiset ℂ) : links m 1 Y Z = links m 1 Z Y := by
    simpa using links_reverse (one_ne_zero : (1 : ℂ) ≠ 0) m Y Z
  refine ⟨_, _, _, _, _, _, ua, vb, wc, cross hk pp xp yp ha hb xd yd l o,
    cross hk pp xp zp ha hc xd zd l r, cross hk pp yp zp hb hc yd zd o r, ?_, ?_⟩
  · simp only [powerCount_add, add_assoc]
  simp only [links_left, links_right, uu, vv, ww]
  rw [rev V U, rev W U, rev W V]
  dsimp only [U, V, W]
  omega

end SingleShift

end ConductorDescent.Interval.Small
