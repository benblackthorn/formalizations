module

public import ConductorDescent.SmallNorm.TernaryRoles

/-!
# Exclusion of the sparse readings

Choose a forced origin in the first reading. The alignment of
the two clocks fixes an origin in the second. The principal
profiles determine the same first part of the key. The profiles
on the chosen ratio determine the same second part, even after
the two independent choices of scalar.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Boundary Fin.CommRing

universe u

variable {G : Type u} [Group G] [Fintype G] {A B : G → ℂ} {k : ℕ}

private theorem force_bit {x : Item} {s : Fin 10} {l : ℕ}
    (h : x.matches s true = true) (mem : l ∈ routes (classes x.n) true) :
    orbitGate.read 1 (spin x.pulse s * modulus + orbit (spin (x.exterior l) s)) = 1 := by
  simp only [Item.matches, ↓reduceIte, List.all_eq_true,
    beq_iff_eq, Bool.toNat] at h
  exact h l mem

private theorem free_bit {x : Item} {s : Fin 10} {l : ℕ}
    (h : x.matches s false = true) (mem : l ∈ routes (classes x.n) false) :
    orbitGate.read 1 ((ceiling - spin x.pulse s) * modulus +
      orbit (ceiling - spin (x.exterior l) s)) = 0 := by
  simp only [Item.matches, ↓reduceIte, Bool.false_eq_true, List.all_eq_true,
    beq_iff_eq, Bool.toNat] at h
  exact h l mem

theorem Lineup.opposites (c : Candidate A) (d : Candidate B) (a : IsRow k A) (b : IsRow k B)
    (hk : k ≠ 0) {j : Fin 10} (h : Lineup (15 * k) c d j) (s : Fin 10) :
    spin c.item.pulse (s + j) = ceiling - spin d.item.pulse s := by
  rw [c.pulse hk a, d.pulse hk b]
  have e := h.first.keys s
  omega

theorem exclude_sparse (ho : Odd k) (a : IsRow k A) (b : IsRow k B) (u : Uniform A B)
    (c : Candidate A) (d : Candidate B) (f : c.item.anchored) (g : d.item.free) : False := by
  obtain ⟨j, h⟩ := lineup (15 * k) u c d
  obtain ⟨sp, two, r, mark, pass⟩ := f
  let s := r - j
  have e : r = s + j := (sub_add_cancel r j).symm
  have first := Lineup.opposites c d a b ho.pos.ne' h s
  rw [e, first] at mark
  obtain ⟨hq, far⟩ := c.ratio (.inl sp) ho a (classes_pos _) two (by decide : 0 ≠ 1)
  obtain ⟨v, hv, nv, z, hz, align⟩ := h.other _ hq far mask mask_sum
  obtain ⟨l, ml, i, ei⟩ := c.exterior sp ho a hq far c.fifth true (fun _ => ⟨two, rfl⟩)
  obtain ⟨p, mp, t, et⟩ := d.exterior g.1 ho b hv nv hz false (by simp)
  have left := force_bit pass ml
  have right := free_bit (g.2 s mark) mp
  have cmp := align.orbits s i t
  unfold scaled at cmp
  rw [e, first, ei, cmp, ← et] at left
  exact zero_ne_one (right.symm.trans left)

private theorem roles_agree (ho : Odd k) (a : IsRow k A) (b : IsRow k B) (u : Uniform A B)
    (c : Candidate A) (d : Candidate B) (ok : c.item.passes) :
    role d.item.pulse = partner (role c.item.pulse) := by
  obtain ⟨j, h⟩ := lineup (15 * k) u c d
  have eq := h.first.keys 0
  rw [zero_add, spin_eq (pulse B d.e d.z d.w) 0, show
    (fun i => pulse B d.e d.z d.w (i - 0)) = pulse B d.e d.z d.w by simp,
    ← d.pulse ho.pos.ne' b, ← c.pulse ho.pos.ne' a] at eq
  rw [← ok.2 j, show ceiling - spin c.item.pulse j = d.item.pulse by omega]

theorem alternatives (ho : Odd k) (a : IsRow k A) (b : IsRow k B) (u : Uniform A B)
    (c : Candidate A) (d : Candidate B) (ok : c.item.passes) (good : d.item.passes) :
    (c.n = 0 ∧ d.n = 0) ∨ (dense c.n ∧ dense d.n) := by
  have other := good.1
  rw [roles_agree ho a b u c d ok] at other
  rcases ok.1 with ⟨eq, x⟩ | ⟨eq, x⟩ | eq | ⟨eq, x⟩ | ⟨eq, x⟩ | ⟨eq, x, _⟩
  all_goals simp [eq, partner, Item.fits] at other
  · exact .inl ⟨x, other⟩
  · exact .inr ⟨x, other⟩
  · exact (exclude_sparse ho a b u c d x other).elim
  · exact (exclude_sparse ho b a u.swap d c other x).elim
  exact (exclude_sparse ho a b u c d x other.2).elim

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
