module

public import Cyc22PlaneFiveTerms
public import Mathlib.Data.Finset.Powerset

/-! After fixing some tickets, choose an unordered subset of the remaining labels. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

/-- Incidence sets count inserted labels, not point images. -/
@[expose] noncomputable def packet (v : Ticket → Point) (p : List Ticket)
    (s : Finset Ticket) (n : ℕ) : Finset (Finset Ticket) := by
  classical
  exact (s.powersetCard n).filter fun t => InPlane v (p.toFinset ∪ t)

theorem packet_mem {v : Ticket → Point} {p : List Ticket} {s t : Finset Ticket} {n : ℕ} :
    t ∈ packet v p s n ↔ t ∈ s.powersetCard n ∧ InPlane v (p.toFinset ∪ t) := by
  classical
  simp only [packet, Finset.mem_filter]

theorem packet_zero (v : Ticket → Point) (p : List Ticket) (s : Finset Ticket)
    (hp : p.length = 5) :
    (packet v p s 0).card = if fiveTest v p then 1 else 0 := by
  classical
  have h := five_test_iff v p hp
  by_cases e : fiveTest v p = true
  · have eq : packet v p s 0 = {∅} := by
      ext t
      simp only [packet_mem, Finset.powersetCard_zero, Finset.mem_singleton]
      exact ⟨And.left, fun ht => ⟨ht, by rw [ht, Finset.union_empty]; exact h.mp e⟩⟩
    rw [eq, Finset.card_singleton, ite_eq_left e]
  · have eq : packet v p s 0 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨ht, m⟩ := packet_mem.mp ht
      rw [Finset.powersetCard_zero, Finset.mem_singleton] at ht
      rw [ht, Finset.union_empty] at m
      exact e (h.mpr m)
    rw [eq, Finset.card_empty, ite_eq_right e]

theorem packet_empty (v : Ticket → Point) (p : List Ticket) (n : ℕ) :
    packet v p ∅ (n + 1) = ∅ := by
  classical
  have e : (∅ : Finset Ticket).powersetCard (n + 1) = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by simp)
  simp only [packet, e, Finset.filter_empty]

theorem packet_step (v : Ticket → Point) (p : List Ticket) {s : Finset Ticket}
    {x : Ticket} (hx : x ∉ s) (n : ℕ) :
    packet v p (insert x s) (n + 1) =
      packet v p s (n + 1) ∪ (packet v (x :: p) s n).image (insert x) := by
  have join (u : Finset Ticket) : p.toFinset ∪ insert x u = (x :: p).toFinset ∪ u := by
    ext y
    simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons,
      or_assoc, or_left_comm, or_comm]
  ext t
  rw [packet_mem, Finset.powersetCard_succ_insert hx n, Finset.mem_union, Finset.mem_union]
  constructor
  · rintro ⟨h | h, m⟩
    · exact .inl (packet_mem.mpr ⟨h, m⟩)
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
      rw [join] at m
      exact .inr (Finset.mem_image.mpr ⟨u, packet_mem.mpr ⟨hu, m⟩, rfl⟩)
  · rintro (h | h)
    · exact ⟨.inl (packet_mem.mp h).1, (packet_mem.mp h).2⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
      rw [join]
      exact ⟨.inr (Finset.mem_image.mpr ⟨u, (packet_mem.mp hu).1, rfl⟩),
        (packet_mem.mp hu).2⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
