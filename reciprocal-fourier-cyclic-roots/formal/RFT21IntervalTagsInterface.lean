module

public import RFT21MinorLettersInterface
public import RFT21IntervalMatchInterface

public section

/- Remember the original address space Ω and the actual rank ρ
   throughout recursion. A is the contracted prefix; S labels the
   surviving marks. On ι only the zero tests need to be transported. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion.Interval
open Minor
open scoped BigOperators Classical

variable {Ω ι : Type} [DecidableEq Ω] [Fintype ι] [DecidableEq ι]
variable {ρ : Finset Ω → ℕ} {A S : Finset Ω}
variable {V : Submodule ℂ (ι → ℂ)} {t : ι → Ω}

omit [Fintype ι] [DecidableEq ι] in
theorem thin (h : Tags t S) (e : ι) :
    Tags (trim e t) (S.erase (t e)) := by
  refine ⟨fun _ _ eq => Subtype.ext (h.inj eq),?_,?_⟩
  · intro k
    exact Finset.mem_erase.mpr ⟨fun eq => k.property (h.inj eq),h.member _⟩
  · intro j hj
    obtain ⟨no,yes⟩ := Finset.mem_erase.mp hj
    obtain ⟨i,hi⟩ := h.onto j yes
    exact ⟨⟨i,fun eq => no (hi.symm.trans (congrArg t eq))⟩,hi⟩

variable {e : ι} {J : Finset Ω}

omit [Fintype ι] [DecidableEq ι] in
theorem old_subset (hJ : J ⊆ S.erase (t e)) : J ⊆ S :=
  fun _ h => (Finset.mem_erase.mp (hJ h)).2

omit [Fintype ι] [DecidableEq ι] in
theorem old_test (hJ : J ⊆ S.erase (t e)) (v : ι → ℂ) :
    holds t J v ↔ holds (trim e t) J (trim e v) := by
  constructor
  · exact fun h k hk => h k.val hk
  · intro h i hi
    have ne : i ≠ e := fun eq => (Finset.mem_erase.mp (hJ hi)).1 (congrArg t eq)
    exact h ⟨i,ne⟩ hi

omit [Fintype ι] [DecidableEq ι] in
theorem add_test (hJ : J ⊆ S.erase (t e)) (v : ι → ℂ) (h : Tags t S) :
    holds t (insert (t e) J) v ↔ v e = 0 ∧ holds (trim e t) J (trim e v) := by
  rw [← old_test hJ]
  constructor
  · intro p
    exact ⟨p e (Finset.mem_insert_self _ _),fun i hi => p i (Finset.mem_insert.mpr (Or.inr hi))⟩
  · rintro ⟨z,p⟩ i hi
    rcases Finset.mem_insert.mp hi with a | b
    · rw [h.inj a,z]
    · exact p i b

omit [Fintype ι] [DecidableEq ι] in
theorem insert_test (e : ι) (h : Tags t S) (J : Finset Ω)
    (hJ : J ⊆ S.erase (t e)) : insert (t e) J ⊆ S := by
  intro i hi
  rcases Finset.mem_insert.mp hi with eq | mem
  · rw [eq]; exact h.member _
  · exact old_subset hJ mem

end Deletion.Interval
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
