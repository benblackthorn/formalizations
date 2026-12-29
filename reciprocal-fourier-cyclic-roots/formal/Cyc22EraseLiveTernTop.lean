module

public import Cyc22EraseLivePivotMeans

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
open scoped BigOperators Classical
open Split (layer)

variable {X : Finset G} {s t : Key → Key}

theorem over_compl (U : Finset Key) (m : ℕ) (sz : U.card = m) :
    (Uᶜ).card + m = 11 := by
  have e : U.card + (Uᶜ).card = (Finset.univ : Finset Key).card := by
    simp
  have c : (Finset.univ : Finset Key).card = 11 := by decide
  rw [Nat.add_comm, ← sz]
  exact e.trans c

/-- Contact conditions on the sum and difference on the complementary row layers. -/
abbrev OnRow (X : Finset G) (s t : Key → Key) :=
  Contact (layer Xᶜ false) (layer Xᶜ true) (fun x => s x+t x) (fun x => s x-t x)

theorem vanish_pair (hit : OnRow X s t) :
    Carried (Split.paired X)ᶜ t := by
  intro x off
  have pair : x ∈ Split.paired X := by erw [Finset.mem_compl] at off; exact not_not.mp off
  erw [Split.paired,Split.vacant,Finset.mem_inter] at pair
  have p : s x+t x = 0 := hit.plus x (by
    erw [bit_compl,Finset.mem_compl]
    exact not_not.mpr pair.1)
  have m : s x-t x = 0 := hit.minus x (by
    erw [bit_compl,Finset.mem_compl]
    exact not_not.mpr pair.2)
  rw [sub_eq_zero.mp m,← two_mul] at p
  exact cancel 2 _ (by decide) p

theorem some_short (cx : X.card = 11) (cap : (Split.paired X).card < 4)
    (hit : OnRow X s t) : ∃ x, t x ≠ 0 := by
  by_contra gone
  have z (x : Key) : t x = 0 := by
    by_contra nz
    exact gone ⟨x,nz⟩
  have sz := (size_eleven cx).2.1
  have dead : ∀ x, s x = 0 := by
    apply zero_moments (Split.paired X).card (Split.paired Xᶜ) s sz
    · intro x off
      erw [Split.paired,Split.vacant,Finset.mem_inter] at off
      by_cases yes : x ∈ layer Xᶜ false
      · have m : s x-t x = 0 := hit.minus x (fun hx => off ⟨yes,hx⟩)
        rwa [z,sub_zero] at m
      · have p : s x+t x = 0 := hit.plus x yes
        rwa [z,add_zero] at p
    · intro j hj
      simpa only [z,add_zero] using hit.base j (hj.trans cap)
  obtain ⟨x,live⟩ := hit.some
  simp [dead,z] at live

theorem seventh (cx : X.card = 11) (triple : (Split.paired X).card = 3)
    (lo : Low 4 t) (hit : OnRow X s t) : mu t 7 ≠ 0 := by
  intro zero
  obtain ⟨x,nz⟩ := some_short cx (by rw [triple]; decide) hit
  apply nz
  have card := over_compl _ 3 triple
  refine zero_moments 8 (Split.paired X)ᶜ t (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj card)))
    (vanish_pair hit) ?_ x
  intro j hj
  by_cases e : j = 7
  · rwa [e]
  exact lo j (Nat.add_lt_add_right (lt_of_le_of_ne (Nat.le_of_lt_succ hj) e) 4)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
end
