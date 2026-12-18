module

public import ConductorDescent.Census24.OddMatches
public import ConductorDescent.Census24.OddExceptions
public import ConductorDescent.Census24.OddRetention

/-!
# Covering a putative lift by two meetings

Use the matching list once for the projected digits one and
four, and again for two and three. The same full words realize
both choices.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset
open Packed renaming Group → Template

namespace Parity

variable {q : ℕ} [Fact q.Prime] {hq : q.Coprime 5} {u v : Word q} {d : ZMod 5}
  {xs ys : Slots q} {z : Template}

/-- An actual lift giving one specified pair of blocks. -/
@[expose]
def Occurs (hq : q.Coprime 5) (u v : Word q) (d : ZMod 5) (m : Meeting) : Prop :=
  Describes hq u d m.1 ∧ Describes hq v d m.2

private theorem row_block (hq : q.Coprime 5) (hu : Complete u) (ha : Listed u xs)
    (ht : Profile (reduce q ∘ u)) (hd : d ≠ 0) :
    ∃ b ∈ blocks (xs.map ZMod.val), Describes hq u d b := by
  obtain ⟨x,hx,h₁⟩ := realize hq hu ha ht hd
  obtain ⟨y,hy,h₂⟩ := realize hq hu ha ht (neg_ne_zero.mpr hd)
  exact ⟨(x,y),List.mem_product.mpr ⟨hx,hy⟩,h₁,h₂⟩

private theorem appear (hq : q.Coprime 5) (hu : Complete u) (hv : Complete v)
    (hp : Pooled u v) (ha : Listed u xs) (hb : Listed v ys)
    (ht : Profile (reduce q ∘ u)) (hs : Profile (reduce q ∘ v)) (hd : d ≠ 0) :
    ∃ m ∈ meetings q (xs.map ZMod.val) (ys.map ZMod.val), Occurs hq u v d m := by
  obtain ⟨b,hb',h₁⟩ := row_block hq hu ha ht hd
  obtain ⟨c,hc',h₂⟩ := row_block hq hv hb hs hd
  have hy : (ys.map ZMod.val).length = 4 := by rw [List.length_map,hb.length]
  exact ⟨_,meet hb' hc' hy (key_match h₁ h₂ hu hv hp ht hs),h₁,h₂⟩

theorem cover (hq : q.Coprime 5) (hd : q ∣ Linear.base) (hc : BaseBound)
    (h : Printed q z) :
    ∃ u v : Word q, Complete u ∧ Complete v ∧ Pooled u v ∧
      ¬(Pentagon.Pure u ∧ Pentagon.Pure v) ∧
      (∃ xs ys, Listed u xs ∧ Listed v ys ∧
        xs.map ZMod.val = z.1 ∧ ys.map ZMod.val = z.2) ∧
      Profile (reduce q ∘ u) ∧ Profile (reduce q ∘ v) ∧
      ∃ m ∈ meetings q z.1 z.2, ∃ n ∈ meetings q z.1 z.2,
        Occurs hq u v 1 m ∧ Occurs hq u v 2 n := by
  obtain ⟨xs,ys,hh,h₁,h₂⟩ := h
  obtain ⟨u,v,hu,hv,hp,ha,hb,ht,hs⟩ := hh.profile hq hd hc
  obtain ⟨m,hm,h₃⟩ := appear hq hu hv hp ha hb ht hs (by decide : (1 : ZMod 5) ≠ 0)
  obtain ⟨n,hn,h₄⟩ := appear hq hu hv hp ha hb ht hs (by decide : (2 : ZMod 5) ≠ 0)
  rw [h₁,h₂] at hm hn
  refine ⟨u,v,hu,hv,hp,?_,⟨xs,ys,ha,hb,h₁,h₂⟩,ht,hs,m,hm,n,hn,h₃,h₄⟩
  rintro ⟨h₅,h₆⟩
  obtain ⟨x,hx,he⟩ := hh.active
  exact he ((List.mem_append.mp hx).elim ((ha.pure hq hu).mp h₅ x) ((hb.pure hq hv).mp h₆ x))

end Parity

end ConductorDescent.Census24.OddLabels
