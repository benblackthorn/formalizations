module

public import ConductorDescent.SmallNorm.SingleTen
import ConductorDescent.SmallNorm.SingleBase
import ConductorDescent.SmallNorm.SingleLabels
import ConductorDescent.SmallNorm.SinglePentagon
import ConductorDescent.SmallNorm.Rectangles

/-!
# Excluding a negative row paired with an eleven-cycle

The pentagon and two triangles supply at most three fifteenth
powers, one from the puncture. Two labels would force the row
onto the base alphabet. Three distinct labels separate the
pentagon from both triangles.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

open Boundary Finset ConductorDescent.Interval

universe u

variable {G : Type u} [Group G] [Fintype G] {k r : ℕ} {B : G → ℂ}
  {a b c : ℂ} {P X Y : Multiset ℂ}

private theorem punctured (p : r.Prime) : PartialBlock r 1 (puncture r 1) := by
  have h := full_block p (one_ne_zero : (1 : ℂ) ≠ 0)
  rw [← recover_puncture p] at h
  exact ⟨(Multiset.nodup_cons.mp h.1).2, fun x hx => h.2 x (Multiset.mem_cons_of_mem hx)⟩

omit [Group G] in
private theorem punctured_hit (p : r.Prime) (dv : r ∣ 15)
    (sub : puncture r 1 ≤ rowBag B) : ∃ x, B x ^ 15 = 1 := by
  have pos : 0 < (puncture r 1).card := by rw [puncture_card p]; exact Nat.sub_pos_of_lt p.one_lt
  obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.mp pos
  obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le sub hz)
  exact ⟨x, ((punctured p).powered dv hz).trans (one_pow _)⟩

private theorem block_count (part : PartialBlock r a X) (dv : r ∣ 15) (d : ℂ) :
    powerCount 15 d X = if a ^ 15 = d then X.card else 0 := by
  have eq : X.map (· ^ 15) = Multiset.replicate X.card (a ^ 15) := by
    apply Multiset.eq_replicate.mpr
    refine ⟨Multiset.card_map _ _, fun z hz => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz
    exact part.powered dv hx
  rw [powerCount, eq, Multiset.count_replicate]

private theorem LoneRow.no_pair (single : LoneRow k B) (hit : ∃ x, B x ^ 15 = 1)
    (cover : ∀ x, B x ^ 15 = a ∨ B x ^ 15 = b) : False := by
  obtain ⟨x, hx⟩ := hit
  apply single.outside
  rcases cover x with ha | hb
  · exact single.two_labels ⟨x, hx⟩ (a := b) fun y =>
      (cover y).imp_left fun eq => eq.trans (ha.symm.trans hx)
  exact single.two_labels ⟨x, hx⟩ (a := a) fun y =>
    (cover y).symm.imp_left fun eq => eq.trans (hb.symm.trans hx)

private theorem separated_or_two (single : LoneRow k B)
    (first : PartialBlock 5 a P) (left : PartialBlock 3 b X) (right : PartialBlock 3 c Y)
    (len : P.card = 4 ∨ P.card = 5) (eq : rowBag B = P + (X + Y))
    (hit : ∃ x, B x ^ 15 = 1) : False := by
  have f {x : ℂ} (hx : x ∈ P) := first.powered (by decide : 5 ∣ 15) hx
  have l {x : ℂ} (hx : x ∈ X) := left.powered (by decide : 3 ∣ 15) hx
  have r {x : ℂ} (hx : x ∈ Y) := right.powered (by decide : 3 ∣ 15) hx
  have union (x : G) : B x ∈ P ∨ B x ∈ X ∨ B x ∈ Y := by
    rw [← Multiset.mem_add, ← Multiset.mem_add, ← eq]
    exact Multiset.mem_map_of_mem B (mem_univ_val _)
  have cover (x : G) : B x ^ 15 = a ^ 15 ∨ B x ^ 15 = b ^ 15 ∨ B x ^ 15 = c ^ 15 :=
    (union x).imp f (Or.imp l r)
  have ab : a ^ 15 ≠ b ^ 15 := by
    intro e
    apply single.no_pair hit (a := b ^ 15) (b := c ^ 15)
    intro x
    rw [e] at cover
    exact (cover x).elim Or.inl id
  have ac : a ^ 15 ≠ c ^ 15 := by
    intro e
    apply single.no_pair hit (a := c ^ 15) (b := b ^ 15)
    intro x
    rw [e] at cover
    exact (cover x).elim Or.inl Or.symm
  have bc : b ^ 15 ≠ c ^ 15 := by
    intro e
    apply single.no_pair hit (a := a ^ 15) (b := c ^ 15)
    intro x
    rw [e] at cover
    exact (cover x).imp_right (fun h => h.elim id id)
  apply single.no_separate (a := a ^ 15)
  constructor
  · have nd : (rowBag B).Nodup := by
      rw [eq, Multiset.nodup_add, Multiset.nodup_add]
      refine ⟨first.1, ⟨left.1, right.1, Multiset.disjoint_left.mpr ?_⟩,
        Multiset.disjoint_left.mpr ?_⟩
      · exact fun hx hy => bc ((l hx).symm.trans (r hy))
      intro z hz h
      rcases Multiset.mem_add.mp h with hx | hy
      · exact ab ((f hz).symm.trans (l hx))
      exact ac ((f hz).symm.trans (r hy))
    exact fun x y e => (Multiset.nodup_map_iff_inj_on univ.nodup).mp nd x (mem_univ_val _)
      y (mem_univ_val _) e
  · simpa only [eq, powerCount_add, block_count first (by decide), block_count left (by decide),
      block_count right (by decide), ite_true, ite_eq_right ab.symm, ite_eq_right ac.symm,
      add_zero] using len
  intro x y h
  rcases union x with hx | hx | hx <;> rcases union y with hy | hy | hy
  · exact .inl ⟨f hx, (first.2 _ hx).trans (first.2 _ hy).symm⟩
  · exact (ab ((f hx).symm.trans (h.trans (l hy)))).elim
  · exact (ac ((f hx).symm.trans (h.trans (r hy)))).elim
  · exact (ab ((f hy).symm.trans (h.symm.trans (l hx)))).elim
  · exact .inr ⟨fun e => ab (e.symm.trans (l hx)), (left.2 _ hx).trans (left.2 _ hy).symm⟩
  · exact (bc ((l hx).symm.trans (h.trans (r hy)))).elim
  · exact (ac ((f hy).symm.trans (h.symm.trans (r hx)))).elim
  · exact (bc ((l hy).symm.trans (h.symm.trans (r hx)))).elim
  exact .inr ⟨fun e => ac (e.symm.trans (r hx)), (right.2 _ hx).trans (right.2 _ hy).symm⟩

theorem LoneRow.positive (single : LoneRow k B) :
    ∃ X, Three k 3 3 3 X ∧ rowBag B = 1 ::ₘ X := by
  have p : Nat.Prime 3 := by decide
  have q : Nat.Prime 5 := by decide
  cases single.form with
  | positive form eq => exact ⟨_, form, eq⟩
  | third form eq =>
    obtain ⟨_, _, a, ha, b, hb, rfl⟩ := form
    exfalso
    apply separated_or_two single (full_block q (letter_ne_zero single.odd.pos.ne' hb))
      (punctured p) (full_block p (letter_ne_zero single.odd.pos.ne' ha))
      (.inr (card_cycleBag _ _)) (by rw [eq]; ac_rfl)
    exact punctured_hit p (by decide) (by rw [eq]; exact le_self_add)
  | fifth _ form eq =>
    obtain ⟨_, _, a, ha, b, hb, rfl⟩ := form
    exfalso
    apply separated_or_two single (punctured q)
      (full_block p (letter_ne_zero single.odd.pos.ne' ha))
      (full_block p (letter_ne_zero single.odd.pos.ne' hb)) (.inl (puncture_card q _)) eq
    exact punctured_hit q (by decide) (by rw [eq]; exact le_self_add)

end ConductorDescent.SmallNorm.Time.Ten
