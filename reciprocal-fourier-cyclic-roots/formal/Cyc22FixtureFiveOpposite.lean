module

public import Cyc22FixtureMomentOriginal

public section

/- Any four-key survivor has a nonzero opposite pair. This uses
the first transferred coefficient, not a classification by rank. -/
noncomputable section
namespace Cyc22.Eleven.Fixture.Transport.Cover.Moment

/-- Five designated residues zero, three, four, five and nine. -/
def squares : Finset F := {0,3,4,5,9}

private theorem fourth (N : Finset F) (size : N.card=4) (m0 : total 0 N=0) :
    (∑ i ∈ N, i^2) = 4 := by
  unfold total mu at m0
  simp only [pow_zero,mul_one,Finset.sum_sub_distrib,Finset.sum_const,
    size,nsmul_eq_mul] at m0
  simpa using sub_eq_zero.mp m0

theorem opposite_key {N : Finset F} (size : N.card=4) (away : Outside N)
    (m0 : total 0 N=0) : ∃ a : F, a ≠ 0 ∧ a ∈ N ∧ -a ∈ N := by
  by_contra missing
  let Q := N.image (fun i => i^2)
  have inj : ∀ i ∈ N, ∀ j ∈ N, i^2=j^2 → i=j := by
    intro i hi j hj eq
    by_contra ne
    have alt : ∀ u v : F, u^2=v^2 → u≠v → u≠0 ∧ -u=v := by decide
    obtain ⟨nz,other⟩ := alt i j eq ne
    exact missing ⟨i,nz,hi,by rw [other]; exact hj⟩
  have count : Q.card=4 := by
    have sm : (∑ _i ∈ Q, (1:ℕ)) = ∑ _i ∈ N, (1:ℕ) :=
      Finset.sum_image (fun i hi j hj h => inj i hi j hj h)
    simpa [size] using sm
  have mass : (∑ j ∈ Q, j) = 4 := by
    unfold Q
    rw [Finset.sum_image (fun i hi j hj h => inj i hi j hj h)]
    exact fourth N size m0
  have sub : Q ⊆ squares := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
    have all : ∀ u : F, u ≠ 1 → u ≠ -1 → u^2 ∈ squares := by decide
    exact all i (away i hi).1 (away i hi).2
  have one : (squares \ Q).card=1 := by
    rw [Finset.card_sdiff_of_subset sub,count,show squares.card=5 by decide]
  obtain ⟨a,rest⟩ := Finset.card_eq_one.mp one
  have member : a ∈ squares \ Q := by rw [rest]; simp
  obtain ⟨ha,out⟩ := Finset.mem_sdiff.mp member
  have back : insert a Q = squares := by
    ext t
    rw [Finset.mem_insert]
    constructor
    · rintro (rfl|h)
      · exact ha
      · exact sub h
    · intro ht
      by_cases h : t ∈ Q
      · exact Or.inr h
      · have rem : t ∈ squares \ Q := Finset.mem_sdiff.mpr ⟨ht,h⟩
        rw [rest,Finset.mem_singleton] at rem
        exact Or.inl rem
  have all : (∑ j ∈ squares, j) = 10 := by decide
  rw [← back,Finset.sum_insert out,mass] at all
  exact (by decide : ∀ u : F, u ∈ squares → u+4≠10) a ha all

theorem peel_opposite {N : Finset F} {a : F} (size : N.card=4)
    (nz : a≠0) (hi : a∈N) (hj : -a∈N) :
    ∃ b c : F, b≠c ∧ b≠a ∧ b≠ -a ∧ c≠a ∧ c≠ -a ∧ N={a,-a,b,c} := by
  have dist : -a≠a := (by decide : ∀ u : F, u≠0 → -u≠u) a nz
  have j : -a ∈ N.erase a := Finset.mem_erase.mpr ⟨dist,hj⟩
  have count : ((N.erase a).erase (-a)).card=2 := by
    rw [Finset.card_erase_of_mem j,Finset.card_erase_of_mem hi,size]
  obtain ⟨b,c,bc,rest⟩ := Finset.card_eq_two.mp count
  have diff (t : F) (mem : t ∈ ({b,c} : Finset F)) : t≠a ∧ t≠ -a := by
    rw [← rest] at mem
    obtain ⟨m,l⟩ := Finset.mem_erase.mp mem
    exact ⟨(Finset.mem_erase.mp l).1,m⟩
  obtain ⟨ba,bn⟩ := diff b (by simp)
  obtain ⟨ca,cn⟩ := diff c (by simp)
  refine ⟨b,c,bc,ba,bn,ca,cn,?_⟩
  rw [← rest,Finset.insert_erase j,Finset.insert_erase hi]

end Cyc22.Eleven.Fixture.Transport.Cover.Moment
end
