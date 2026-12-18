module

public import ConductorDescent.NineMotion.Capacity.Heads
public import ConductorDescent.NineMotion.Capacity.Bound

/-!
# Relating the column counts to sets of sites

An eligible small mask has at least nine possible opposite
sites, or ten when the small mask itself has four sites.
After translating the support, the chosen lag is zero. Each
actual incidence is counted by at least one available site.
-/

public section

namespace ConductorDescent.NineMotion.Capacity

open Pentagon.Binary Triples

/-- Small mask with translation already removed. -/
@[expose]
def smallMask (u d : ℕ) : Part := OddCatalog.pull d 0 (seed u)

/-- A single oriented product supported in E. -/
structure Side (E B : Part) (u d : ℕ) : Prop where
  small : u < 183
  positive : 0 < d
  unit : d < 29
  upper : (smallMask u d).card ≤ 5
  lower : (if (smallMask u d).card = 4 then 10 else 9) ≤ B.card
  contained : differenceSet B (smallMask u d) ⊆ E

variable {i j t u d : ℕ} {E B : Part}

private theorem tally_range (n : ℕ) (p : ℕ → Bool) (f : ℕ → ℕ) (i : ℕ) :
    tally i (((List.range n).filter p).map f) =
      ∑ j ∈ Finset.range n, if p j ∧ (f j).testBit i then 1 else 0 := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.map_append, tally_append, ih,
      Finset.sum_range_succ]
    cases h : p n <;> simp [h, tally, digit]

theorem small_bit (j : ℕ) :
    (initial ((d*j) % 29)).testBit u = true ↔ (j : ZMod 29) ∈ smallMask u d := by
  rw [smallMask, OddCatalog.pull_mem, add_zero, seed, mem_read,
    ← Nat.cast_mul, ZMod.val_natCast]
  rfl

theorem tally_sites (f : ℕ → ℕ) (i : ℕ) :
    tally i ((sites u d).map f) =
      ((smallMask u d).filter fun a => (f a.val).testBit i).card := by
  rw [sites, tally_range, OddCatalog.sum_sites, ← Finset.card_filter]
  apply congrArg Finset.card
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, small_bit, ZMod.natCast_zmod_val]

theorem sites_length (u d : ℕ) : (sites u d).length = (smallMask u d).card := by
  have h (s : List ℕ) : tally 0 (s.map (fun _ => 1)) = s.length := by
    induction s with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons, tally, ih, List.length_cons, Nat.add_comm]; rfl
  rw [← h, tally_sites, Finset.filter_true_of_mem]
  intros
  rfl

private theorem count_available (s : List ℕ) (i : ℕ) :
    tally i ((List.range 29).map (available s)) = (read (available s) i).card := by
  have he := tally_range 29 (fun _ => true) (available s) i
  rw [OddCatalog.sum_sites] at he
  simpa only [Triples.read, List.filter_true, true_and, ← Finset.card_filter] using he

private theorem common_bit (hi : i < 28981) (ht : Pick i t) (s : List ℕ)
    (h : ∀ a ∈ s, a < 29 ∧ (j : ZMod 29) + t - a ∈ read support i) :
    (common j s).testBit i = true := by
  induction s with
  | nil =>
    rw [common, page, Nat.testBit_two_pow_sub_one, decide_eq_true hi]
  | cons a s ih =>
    obtain ⟨ha, hs⟩ := h a (by simp)
    rw [common, Nat.testBit_and, Bool.and_eq_true]
    refine ⟨centered_bit ht ?_, ih (fun b hb => h b (by simp [hb]))⟩
    have he : (((j+29-a) % 29 : ℕ) : ZMod 29) + t = (j : ZMod 29) + t - a := by
      rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self,
        add_zero, sub_add_eq_add_sub]
    rw [← he, mem_read, ZMod.val_add, ZMod.val_natCast_of_lt (Nat.mod_lt _ (by decide)),
      ZMod.val_natCast_of_lt ht.lt] at hs
    exact hs

private theorem Side.avail (h : Side E B u d) (hi : i < 28981) (ht : Pick i t)
    (hs : E ⊆ read support i) (hb : (j : ZMod 29) + t ∈ B) :
    (available (sites u d) j).testBit i = true := by
  rw [available, OddCatalog.small_eq]
  apply common_bit hi ht
  intro a ha
  rw [sites, List.mem_filter, List.mem_range, small_bit] at ha
  exact ⟨ha.1, hs (h.contained (mem_differenceSet.mpr ⟨_, ha.2, _, hb, rfl⟩))⟩

theorem Side.qualifies (h : Side E B u d) (hi : i < 28981) (ht : Pick i t)
    (hs : E ⊆ read support i) : (eligible (sites u d)).testBit i = true := by
  rw [eligible]
  apply enough_bit
  · simp only [sites_length, beq_iff_eq, count_available]
    refine h.lower.trans (Finset.card_le_card_of_injOn (fun b => b - (t : ZMod 29))
      ?_ (fun _ _ _ _ he => sub_left_inj.mp he))
    intro b hb
    change b - (t : ZMod 29) ∈ read (available (sites u d)) i
    rw [mem_read]
    apply h.avail hi ht hs
    rwa [ZMod.natCast_zmod_val, sub_add_cancel]
  have hb := tally_bound i ((List.range 29).map (available (sites u d)))
  rw [List.length_map, List.length_range] at hb
  omega

theorem Side.charge (h : Side E B u d) (hi : i < 28981) (ht : Pick i t)
    (hs : E ⊆ read support i) :
    differenceCount B (smallMask u d) t ≤ tally i (charges (sites u d)) := by
  rw [charges, tally_sites, differenceCount]
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro p hp
    obtain ⟨⟨hb, ha⟩, he⟩ := mem_differenceFibre.mp hp
    refine Finset.mem_filter.mpr ⟨ha, h.avail hi ht hs ?_⟩
    rwa [ZMod.natCast_zmod_val, ← he, add_sub_cancel]
  intro p hp q hq he
  have hf := (mem_differenceFibre.mp hp).2.trans (mem_differenceFibre.mp hq).2.symm
  change p.2 = q.2 at he
  rw [he] at hf
  exact Prod.ext (sub_left_inj.mp hf) he

end ConductorDescent.NineMotion.Capacity
