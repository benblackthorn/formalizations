module

public import RFT21IntervalSingletonInterface
public import RFT21RecurrenceSplitInterface

public section

/- Ordinary induction on an upper bound for the surviving labels.
   Each branch keeps the old rank ρ and the old ambient offset N. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion.Interval
open Minor Cap
open scoped BigOperators Classical

variable {Ω ι : Type} [DecidableEq Ω] [Fintype ι] [DecidableEq ι]
variable {ρ : Finset Ω → ℕ} {A S : Finset Ω}
variable {V : Submodule ℂ (ι → ℂ)} {t : ι → Ω}

variable (N : ℕ)
open Recurrence

theorem compare_size (law : Marginal ρ) (n : ℕ) :
    ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {B T : Finset Ω}
      {a : κ → Ω} {W : Submodule ℂ (κ → ℂ)} {w : κ → ℂ} (o : κ),
      Fintype.card κ ≤ n → Match ρ B T a W → Admissible w →
      (Module.finrank ℂ (Coords W o w) : ℤ) = signed N ρ B T := by
  induction n with
  | zero =>
    intro κ instF instD B T a W w o size _ _
    let : Nonempty κ := ⟨o⟩
    have nz : 0 < Fintype.card κ := Fintype.card_pos
    exact (not_lt_of_ge size nz).elim
  | succ n ih =>
    intro κ instF instD B T a W w o size h ok
    by_cases more : ∃ e, e ≠ o
    · obtain ⟨e,ne⟩ := more
      by_cases bad : spike e ∈ W ∨ ∀ v : W, v.val e = 0
      · rw [dead_dimension ok ne bad,dead_sign N h law ne bad]; rfl
      · have col : spike e ∉ W := fun mem => bad (Or.inl mem)
        have live : ∃ v : W, v.val e ≠ 0 := by
          by_contra no
          exact bad (Or.inr fun v => Classical.byContradiction fun nz => no ⟨v,nz⟩)
        let D : Step κ := ⟨W,o,e,w,ne,col,live,ok⟩
        have short : Fintype.card (Rest e) ≤ n := by
          have sub := rest_card e
          rw [sub] at size
          exact Nat.le_of_succ_le_succ size
        have weights := trim_admissible ne
        have c := ih (Minor.anchor ne) short (contract_match h e) weights
        have d := ih (Minor.anchor ne) short (delete_match h e) weights
        have a0 : Module.finrank ℂ (Coords W o w) =
            Module.finrank ℂ (D.child true) + Module.finrank ℂ (D.child false) :=
          D.recurrence
        rw [a0,Nat.cast_add,live_sign N h law e col live]
        exact congrArg₂ (fun u v : ℤ => u+v) c d
    · have only_o : ∀ i, i = o := fun i => Classical.byContradiction fun ne => more ⟨i,ne⟩
      exact singleton_comparison N law h ok only_o

theorem comparison (law : Marginal ρ) (h : Match ρ A S t V)
    {w : ι → ℂ} (ok : Admissible w) (o : ι) :
    (Module.finrank ℂ (Coords V o w) : ℤ) = signed N ρ A S :=
  compare_size N law (Fintype.card ι) o le_rfl h ok

end Deletion.Interval
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
