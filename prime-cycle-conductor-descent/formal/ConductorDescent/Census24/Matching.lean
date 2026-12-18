module

public import ConductorDescent.Census24.Permutation

/-!
# Coverage of every matching pair

Equal keys give equal colors. Since the unmatched colors are
different, an opposite-side coincidence places both addresses
in the same rectangle.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical
open Packed renaming Group → Rectangle

/-- Every pair with equal comparison keys is included. -/
@[expose]
def Complete (r : ℕ) (m n : Menu) (g : List Rectangle) : Prop :=
  ∀ i < m.size, ∀ j < n.size, m.key i = opposite r (n.key j) →
    ∃ p ∈ g, i ∈ p.1 ∧ j ∈ p.2

/-- A length check and the adjacent comparisons. -/
@[expose]
def audit (r : ℕ) (m n : Menu) (g : List Rectangle) (ps : Packets) : Bool :=
  Nat.beq (volume ps) (Nat.add m.size n.size) && passes (rule r m n g) ps

variable {r : ℕ} {m n : Menu} {g : List Rectangle}

private theorem of_sequence {l : List ℕ} (hl : l.length = m.size+n.size)
    (hg : ∀ x ∈ l, permitted m n g x = true)
    (hp : l.Pairwise (Precedes (joined r m n))) : Complete r m n g := by
  simp only [permitted, Bool.and_eq_true, Nat.blt_eq, Nat.add_eq, Nat.sub_eq] at hg
  have all := covered hp hl (fun x hx => (hg x hx).1)
  intro i hi j hj he
  obtain ⟨x,hx,xi⟩ := all i (by omega)
  obtain ⟨y,hy,yj⟩ := all (m.size+j) (by omega)
  have hx' := (hg x hx).2
  have hy' := (hg y hy).2
  have ng : ¬ m.size+j < m.size := by omega
  have hc : color x = color y := by
    apply same_color hp hx hy
    simp only [xi, yj, joined, Nat.blt_eq, hi, ng, ite_true, ite_false,
      Nat.sub_eq, Nat.add_sub_cancel_left, he]
  rw [xi, ite_eq_left hi, hc] at hx'
  rw [yj, ite_eq_right ng, Nat.add_sub_cancel_left] at hy'
  exact same_rectangle hx' hy'

theorem audit_complete {ps : Packets} (h : audit r m n g ps = true) :
    Complete r m n g := by
  simp only [audit, Bool.and_eq_true, Nat.beq_eq, Nat.add_eq] at h
  obtain ⟨hg,hp⟩ := passes_ok h.2
  change (sequence ps).IsChain (fun x y => rises (joined r m n) x y = true) at hp
  simp only [rises_iff] at hp
  exact of_sequence ((length_sequence ps).trans h.1) hg hp.pairwise

end ConductorDescent.Census24
