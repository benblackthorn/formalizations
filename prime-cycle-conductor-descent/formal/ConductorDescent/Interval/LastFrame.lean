module

public import ConductorDescent.Interval.LastEmbedding

/-!
# Three blocks of actual sites

The injection into the adjusted row can lose at most one
occurrence. At most one actual site can be left over.
-/

public section

namespace ConductorDescent.Interval.Last

universe u v

open Boundary Finset Time
open scoped Classical

variable {q : ℕ} {G : Type u} {I : Type v} [Fintype G] [Fintype I] {A : G → ℂ}

/-- A prime block losing at most the one marked occurrence. -/
structure Slot (A : G → ℂ) (q : ℕ) where
  /-- The sites contributed by this slot after the sign adjustment. -/
  sites : Finset G
  low : q ≤ sites.card + 1
  high : sites.card ≤ q
  block : Block A q sites
  prime : q.Prime
  divides : q ∣ 1001

/-- The three blocks and the exceptional sites of a signed row. -/
structure Frame (A : G → ℂ) (q : ℕ) where
  /-- The first seven-cycle. -/
  l : Slot A 7
  /-- The second seven-cycle. -/
  r : Slot A 7
  /-- The slot from the q-cycle, possibly missing one occurrence. -/
  s : Slot A q
  ls : Disjoint l.sites s.sites
  rs : Disjoint r.sites s.sites
  miss : ((l.sites ∪ r.sites ∪ s.sites)ᶜ).card ≤ 1

private theorem pull_card {f : G → I} (inj : Function.Injective f) (S : Finset I) :
    let X := univ.filter fun x => f x ∈ S
    X.card ≤ S.card ∧ Fintype.card G + S.card ≤ X.card + Fintype.card I := by
  let X := univ.filter fun x => f x ∈ S
  have upper : X.card ≤ S.card :=
    card_le_card_of_injOn f (fun _ h => (mem_filter.mp h).2) inj.injOn
  have lower : (Xᶜ).card ≤ (Sᶜ).card := card_le_card_of_injOn f
    (fun x h => mem_compl.mpr fun hit => mem_compl.mp h
      (mem_filter.mpr ⟨mem_univ _, hit⟩)) inj.injOn
  rw [card_compl, card_compl] at lower
  have := card_le_univ S
  exact ⟨upper, show Fintype.card G + S.card ≤ X.card + Fintype.card I by omega⟩

private theorem pull {f : G → I} {B : I → ℂ} (inj : Function.Injective f)
    (eq : ∀ x, B (f x) = A x) (cap : Fintype.card I ≤ Fintype.card G + 1)
    {S : Finset I} (qp : q.Prime) (d : q ∣ 1001) (size : S.card = q) (block : Block B q S) :
    ∃ P : Slot A q, P.sites = univ.filter fun x => f x ∈ S := by
  obtain ⟨small, big⟩ := pull_card inj S
  have lower : q ≤ (univ.filter fun x => f x ∈ S).card + 1 := by omega
  refine ⟨⟨_, lower, small.trans_eq size, ?_, qp, d⟩, rfl⟩
  constructor
  · intro x hx y hy same
    exact inj (block.1 (mem_filter.mp hx).2 (mem_filter.mp hy).2
      ((eq x).trans (same.trans (eq y).symm)))
  intro x hx y hy
  rw [← eq, ← eq y]
  exact block.2 _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2

theorem frame_of_injection {f : G → I} {B : I → ℂ} (inj : Function.Injective f)
    (eq : ∀ x, B (f x) = A x) (cap : Fintype.card I ≤ Fintype.card G + 1)
    (short : Fintype.card I ≤ 15 + q) (qp : q.Prime) (d : q ∣ 1001)
    {k : ℕ} (hk : k ≠ 0) {a b c : ℂ} (ha : a ∈ roots k) (hb : b ∈ roots k)
    (hc : c ∈ roots k) (sub : cycleBag 7 a + (cycleBag 7 b + cycleBag q c) ≤ rowBag B) :
    Nonempty (Frame A q) := by
  obtain ⟨S, T, R, st, sr, tr, u, v, w, x, y, z⟩ := embedding hk qp ha hb hc sub
  obtain ⟨l, ll⟩ := pull inj eq cap (by decide) (by decide) u x
  obtain ⟨r, rr⟩ := pull inj eq cap (by decide) (by decide) v y
  obtain ⟨s, ss⟩ := pull inj eq cap qp d w z
  refine ⟨l, r, s, ?_, ?_, ?_⟩
  · rw [ll, ss]
    exact disjoint_left.mpr fun _ i j =>
      disjoint_left.mp sr (mem_filter.mp i).2 (mem_filter.mp j).2
  · rw [rr, ss]
    exact disjoint_left.mpr fun _ i j =>
      disjoint_left.mp tr (mem_filter.mp i).2 (mem_filter.mp j).2
  have set : l.sites ∪ r.sites ∪ s.sites = univ.filter fun x => f x ∈ S ∪ T ∪ R := by
    ext t
    simp only [ll, rr, ss, mem_union, mem_filter, mem_univ, true_and]
  rw [set, card_compl]
  have lower := (pull_card inj (S ∪ T ∪ R)).2
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨sr, tr⟩),
    card_union_of_disjoint st] at lower
  omega

end ConductorDescent.Interval.Last
