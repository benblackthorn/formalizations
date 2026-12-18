module

public import ConductorDescent.Census24.PositiveChosen

/-!
# Representing the prescribed four columns

Order the children of each parity column to put its first slot
in the later child. Both exchanges can be reversed after the
mask comparison.
-/

public section

namespace ConductorDescent.Pentagon.Positive

open Finset

variable {x j : ℕ} {F : Frame 5 4}

/-- The natural representatives available in the parity record. -/
def block (x j : ℕ) (f g : Digit 5 → ℕ) :=
  arrange (order x j) (fun d => f d) (fun d => g d)

theorem letter_small {d : ℕ} (hd : d ∈ letters x j) : d < 25 := by
  obtain ⟨e,he,h⟩ := List.mem_flatMap.mp hd
  rw [(List.mem_replicate.mp h).2]
  exact List.mem_range.mp ((order_perm x j).mem_iff.mp he)

private theorem select (f g : Digit 5 → ℕ) (hj : j < 2)
    (hf : ((order x j).map fun d : ℕ => f d).sum = 6)
    (hg : ((order x j).map fun d : ℕ => g d).sum = 6)
    (hp : ∀ d, f d + g d = Parity.read x j d)
    (hs : ((block x j f g).getD 0 (0,false)).2 = false) :
    ∃ a < 462, Sorted (letters x j) a ∧ f = part x j a true ∧ g = part x j a false := by
  have hn := (order_perm x j).symm.nodup List.nodup_range
  have hl : (block x j f g).length = 12 := arrange_at hf hg
  have hc : (block x j f g).countP Prod.snd = 6 := (arrange_count _ _ _).trans hf
  obtain ⟨a,ha,he⟩ := chosen hl hc hs
  have hh : (block x j f g).map Prod.fst = letters x j := by
    rw [block, arrange_letters, letters]
    apply List.flatMap_congr
    intro d hd
    rw [Nat.add_comm, hp, Parity.field x hj (List.mem_range.mp ((order_perm x j).mem_iff.mp hd))]
  have hm (d : Digit 5) : d.val ∈ order x j :=
    (order_perm x j).mem_iff.mpr (List.mem_range.mpr (ZMod.val_lt d))
  refine ⟨a, ha, chosen_sorted hl hh (arrange_ordered hn _ _) he, ?_, ?_⟩ <;>
    funext d <;> rw [chosen_part hl hh he, block, arrange_load hn (hm d)] <;>
    simp only [ite_true, Bool.false_eq_true, ite_false, ZMod.natCast_zmod_val]

private theorem pair (h : Sized F) (hp : parent (m := 2) F = Parity.read x)
    (hj : j < 2) :
    ∃ a < 462, ∃ u : Bool, Sorted (letters x j) a ∧
      F j = part x j a (!u) ∧ F (j+2) = part x j a u := by
  let f := F j
  let g := F (j+2)
  have hs (d : Digit 5) : f d + g d = Parity.read x j d := by
    have he := congrFun (congrFun hp (j : ZMod 2)) d
    rw [parent, ZMod.val_natCast_of_lt hj] at he
    exact he
  have hf := ordered_sum x j j h
  have hg : ((order x j).map fun d : ℕ => g d).sum = 6 := by
    simpa only [g, Nat.cast_add, Nat.cast_ofNat] using ordered_sum x j (j+2) h
  rcases arrange_start (order x j) (fun d => f d) (fun d => g d) with hh|hh
  · obtain ⟨a,ha,hw,h₁,h₂⟩ := select f g hj hf hg hs hh
    exact ⟨a,ha,false,hw,h₁,h₂⟩
  obtain ⟨a,ha,hw,h₁,h₂⟩ := select g f hj hg hf (fun d => (add_comm _ _).trans (hs d)) hh
  exact ⟨a,ha,true,hw,h₂,h₁⟩

theorem realized (h : Sized F) (hp : parent (m := 2) F = Parity.read x) :
    ∃ a < 462, ∃ b < 462, ∃ u v,
      Sorted (letters x 0) a ∧ Sorted (letters x 1) b ∧ F = change u v (build x a b) := by
  obtain ⟨a,ha,u,he,h₀,h₂⟩ := pair h hp (show 0 < 2 by decide)
  obtain ⟨b,hb,v,ho,h₁,h₃⟩ := pair h hp (show 1 < 2 by decide)
  refine ⟨a,ha,b,hb,u,v,he,ho,?_⟩
  funext t
  rcases four t with rfl | rfl | rfl | rfl
  · cases u <;> exact h₀
  · cases v <;> exact h₁
  · cases u <;> exact h₂
  cases v <;> exact h₃

end ConductorDescent.Pentagon.Positive
