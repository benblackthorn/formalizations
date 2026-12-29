module

public import RFT21MinorRestoreInterface

public section

/- true cuts X_e (contraction); false cuts D_e (deletion).
   The retained anchor is always on X, including the dual argument. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion.Minor
open scoped BigOperators Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Contraction for true and deletion for false. -/
@[expose] def smaller (e : ι) (V : Submodule ℂ (ι → ℂ)) (b : Bool) :=
  if b then contracted e V else deleted e V

/-- Primal coordinate for contraction and dual coordinate for deletion. -/
@[expose] def selected {R : Type*} (b : Bool) (e : ι) (x d : ι → R) := if b then x e else d e

variable {V : Submodule ℂ (ι → ℂ)} {e o : ι} {w : ι → ℂ}
variable {R : Type*} [CommRing R] [Algebra ℂ R]
variable (b : Bool) (ne : e ≠ o)

theorem project_graph {x d : ι → R} (h : Graph V o w x d) (cut : selected b e x d = 0) :
    Graph (smaller e V b) (anchor ne) (trim e w) (trim e x) (trim e d) := by
  refine ⟨?_,h.anchor,fun i => h.rows i.val⟩
  cases b
  · exact project_deleted h.linear cut
  · exact project_contracted h.linear cut

theorem restore_graph (col : spike e ∉ V) (hit : ∃ v : V, v.val e ≠ 0)
    (we : w e = 0) {u r : Rest e → R}
    (h : Graph (smaller e V b) (anchor ne) (trim e w) u r) :
    ∃ x d : ι → R, Graph V o w x d ∧ selected b e x d = 0 ∧
      trim e x = u ∧ trim e d = r := by
  have choose : ∃ a z : R, LinearRows V (place e a u) (place e z r) ∧
      selected b e (place e a u) (place e z r) = 0 := by
    cases b
    · obtain ⟨c,hc⟩ := dual_normalize col
      exact ⟨_,0,restore_deleted h.linear c hc,placed e 0 r⟩
    · obtain ⟨c,hc⟩ := normalize hit
      exact ⟨0,_,restore_contracted h.linear c hc,placed e 0 u⟩
  obtain ⟨a,z,lin,k⟩ := choose
  refine ⟨place e a u,place e z r,⟨lin,?_,?_⟩,k,
    funext (stayed e a u),funext (stayed e z r)⟩
  · exact (stayed e a u (anchor ne)).trans h.anchor
  · intro i
    by_cases hi : i = e
    · subst i
      rw [we,map_zero]
      cases b
      · change place e z r e = 0 at k
        rw [k,mul_zero]
      · change place e a u e = 0 at k
        rw [k,zero_mul]
    · let j : Rest e := ⟨i,hi⟩
      change place e a u j.val * place e z r j.val = _
      rw [stayed,stayed]
      exact h.rows j

end Deletion.Minor
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
