module

public import ConductorDescent.Census24.OddSlots
import ConductorDescent.Census24.OddEdge

/-!
# Necessary conditions on an inventory pair

The two exclusions use only the labels of the slots. A sign
that respects observed differences must vanish on all occupied
labels. A difference already represented by one directed edge
must occur at least once more.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

variable {q : ℕ}

/-- A difference has just one directed occurrence across both rows. -/
structure Single (xs ys : Slots q) (x y : ZMod q) : Prop where
  ne : x ≠ y
  first : (0::xs).count x = 1
  second : (0::xs).count y = 1
  unique : ∀ a ∈ 0::xs, ∀ b ∈ 0::xs, a-b = x-y → a = x ∧ b = y
  absent : ∀ a ∈ 0::ys, ∀ b ∈ 0::ys, a-b ≠ x-y

/-- Agreement on all label differences within a completed row. -/
@[expose]
def Compatible (xs : Slots q) (f : ZMod q → ZMod 2) : Prop :=
  ∀ a ∈ 0::xs, ∀ b ∈ 0::xs, f (a-b) = f a - f b

/-- No sign assignment transports the pair to a nontrivial signed pair. -/
@[expose]
def Rigid (xs ys : Slots q) : Prop :=
  ∀ f : ZMod q → ZMod 2, f 0 = 0 → Compatible xs f → Compatible ys f →
    ∀ a ∈ xs ++ ys, f a = 0

variable [NeZero q] {u v : Word q} {xs ys : Slots q}

theorem repeated (hq : q.Coprime 5) (hu : Complete u) (hv : Complete v)
    (hp : Pooled u v) (ha : Listed u xs) (hb : Listed v ys) (x y : ZMod q) :
    ¬Single xs ys x y := by
  intro h
  have hx := ha.card hq hu x
  have hy := ha.card hq hu y
  rw [h.first] at hx
  rw [h.second] at hy
  have he : Alone u v x y :=
    ⟨fun i j => h.unique _ (ha.contains hq hu i) _ (ha.contains hq hu j),
      fun i j => h.absent _ (hb.contains hq hv i) _ (hb.contains hq hv j)⟩
  exact no_edge hq hp he h.ne (by omega) (by omega)
    ((ha.covers hq hu).mp (List.count_pos_iff.mp (by rw [h.first]; decide)))
    ((ha.covers hq hu).mp (List.count_pos_iff.mp (by rw [h.second]; decide)))

private theorem vanished (hq : q.Coprime 5) (hu : Complete u) (ha : Listed u xs)
    {f : ZMod q → ZMod 2} (ht : Pentagon.Pure (lift (by decide : Nat.Coprime 2 5) f ∘ u))
    (x : ZMod q) (hx : x ∈ xs) : f x = 0 := by
  obtain ⟨i,hi⟩ := (ha.covers hq hu).mp (List.mem_cons_of_mem 0 hx)
  have hv := label_zero.mp (ht i)
  rwa [Function.comp_apply, lift_label, mem_sites.mp hi] at hv

theorem rigid (hq : q.Coprime 5) (hc : Criterion 2) (hu : Complete u) (hv : Complete v)
    (hp : Pooled u v) (ha : Listed u xs) (hb : Listed v ys) : Rigid xs ys := by
  intro f hf h₁ h₂ x hx
  have hm := transfer hq (by decide : Nat.Coprime 2 5) hf
  obtain ⟨hu',hv'⟩ := hc _ _ (hm.complete hu) (hm.complete hv) (hm.pooled hp
    (respects (fun i j => h₁ _ (ha.contains hq hu i) _ (ha.contains hq hu j)))
    (respects (fun i j => h₂ _ (hb.contains hq hv i) _ (hb.contains hq hv j))))
  exact (List.mem_append.mp hx).elim (vanished hq hu ha hu' x) (vanished hq hv hb hv' x)

end ConductorDescent.Census24.OddLabels
