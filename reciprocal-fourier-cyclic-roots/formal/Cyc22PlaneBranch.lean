module

public import Cyc22PlanePacket

/-! Every subset appears once, split by membership of the current ticket. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

theorem packet_missing {v : Ticket → Point} {p : List Ticket} {s t : Finset Ticket}
    {x : Ticket} {n : ℕ} (hx : x ∉ s) (ht : t ∈ packet v p s n) : x ∉ t := by
  have h := (Finset.mem_powersetCard.mp (packet_mem.mp ht).1).1
  exact fun a => hx (h a)

theorem packet_card (v : Ticket → Point) (p : List Ticket) {s : Finset Ticket}
    {x : Ticket} (hx : x ∉ s) (n : ℕ) :
    (packet v p (insert x s) (n + 1)).card =
      (packet v p s (n + 1)).card + (packet v (x :: p) s n).card := by
  have dis : Disjoint (packet v p s (n + 1))
      ((packet v (x :: p) s n).image (insert x)) := by
    apply Finset.disjoint_left.mpr
    intro t ht hi
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hi
    exact packet_missing hx ht (Finset.mem_insert_self _ _)
  have inj : Set.InjOn (insert x) (↑(packet v (x :: p) s n) : Set (Finset Ticket)) := by
    intro t ht u hu h
    change t ∈ packet v (x :: p) s n at ht
    change u ∈ packet v (x :: p) s n at hu
    have nt := packet_missing hx ht
    have nu := packet_missing hx hu
    ext z
    by_cases e : z = x
    · subst z
      simp only [nt, nu]
    · simpa only [Finset.mem_insert, e, false_or] using
        (show z ∈ insert x t ↔ z ∈ insert x u by rw [h])
  rw [packet_step v p hx n, Finset.card_union_of_disjoint dis, Finset.card_image_of_injOn inj]

/-- Abstract counter. The prefix records the selected tickets in reverse encounter order. -/
@[expose] def branches (v : Ticket → Point) : List Ticket → List Ticket → ℕ → ℕ
  | _, p, 0 => if fiveTest v p then 1 else 0
  | [], _, _ + 1 => 0
  | x :: xs, p, n + 1 => branches v xs p (n + 1) + branches v xs (x :: p) n

theorem branches_exact (v : Ticket → Point) (xs p : List Ticket) (n : ℕ)
    : xs.Nodup → p.length + n = 5 →
    branches v xs p n = (packet v p xs.toFinset n).card := by
  induction xs generalizing p n with
  | nil =>
    intro _ h
    cases n with
    | zero =>
      rw [branches]
      exact (packet_zero v p _ (by simpa using h)).symm
    | succ n => rw [branches, List.toFinset_nil, packet_empty, Finset.card_empty]
  | cons x xs ih =>
    intro hxs h
    cases n with
    | zero =>
      rw [branches]
      exact (packet_zero v p _ (by simpa using h)).symm
    | succ n =>
      obtain ⟨hx, ht⟩ := List.nodup_cons.mp hxs
      have miss : x ∉ xs.toFinset := by simpa using hx
      rw [branches, List.toFinset_cons, packet_card v p miss n,
        ih p (n + 1) ht h, ih (x :: p) n ht (by simp only [List.length_cons]; omega)]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
