module

public import RFT41C14Capacity

public section

/- No use of an inverse determinant or a chosen dyadic place. Matrix entries in every row sum
use the positive unnormalized Fourier sign W(x*t). -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Five
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Capacity

variable {q ψ : ℂ} {X Y P M T : Finset I} {n : I}

theorem split_sum (ψ : ℂ) (sep : Disjoint X Y) (f : I → ℂ) (t : I) :
    rowSum ψ (X ∪ Y) f t = rowSum ψ X f t + rowSum ψ Y f t :=
  Finset.sum_union sep

/-- Delete exactly one occupied key. After the subtraction the
deleted coefficient is zero, so the same long equations hold on
the smaller support, now of size |M|. -/
theorem one_line (hq : IsPrimitiveRoot q 14) (dim : P.card=M.card+1)
    {f F : I → ℂ} (h : ∀ t ∈ M, rowSum (-q) P f t=0)
    (H : ∀ t ∈ M, rowSum (-q) P F t=0) {x : I} (hx : x ∈ P) :
    ∀ i ∈ P, f i * F x = F i * f x := by
  let d := fun i : I => f i * F x - F i * f x
  have dx : d x=0 := by unfold d; ring
  have room : (P.erase x).card ≤ M.card := by
    rw [Finset.card_erase_of_mem hx,dim]
    omega
  have zero := prime_force hq room d (by
    intro t ht
    have inc : P.erase x ⊆ P := fun _ h => (Finset.mem_erase.mp h).2
    have off (i : I) (hi : i ∈ P) (miss : i ∉ P.erase x) : d i=0 := by
      by_cases eq : i=x
      · rw [eq,dx]
      · exact (miss (Finset.mem_erase.mpr ⟨eq,hi⟩)).elim
    rw [← trim (-q) d inc off]
    calc
      _ = rowSum (-q) P f t * F x - rowSum (-q) P F t * f x := by
        simp only [rowSum,Finset.sum_mul,← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro i _
        unfold d
        ring
      _ = _ := by rw [h t ht,H t ht]; ring)
  intro i hi
  by_cases eq : i=x
  · rw [eq,mul_comm]
  · exact sub_eq_zero.mp (zero i (Finset.mem_erase.mpr ⟨eq,hi⟩))

/-- For disjoint layers, a nonzero generator F of the long kernel
does not have to be live at every key. An arbitrary signed witness
does have to be live at each key where F is live, by one_line.
At the short key the difference equation is Fhat−2·(F|Y)hat=0. -/
theorem signed_line (hq : IsPrimitiveRoot q 14) (sep : Disjoint X Y)
    (dim : (X ∪ Y).card=M.card+1) (F : I → ℂ)
    (nonzero : ∃ x ∈ X ∪ Y, F x≠0)
    (long : ∀ t ∈ M, rowSum (-q) (X ∪ Y) F t=0) (n : I) :
    Signed (-q) X Y M {n} ↔ rowSum (-q) (X ∪ Y) F n=2*rowSum (-q) Y F n := by
  rw [split_sum (-q) sep]
  constructor
  · rintro ⟨a,b,nz,pos,neg⟩
    let f := fun i => if i ∈ X then a i else b i
    have atX (t : I) : rowSum (-q) X f t = rowSum (-q) X a t := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      simp [f,hi]
    have atY (t : I) : rowSum (-q) Y f t = rowSum (-q) Y b t := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      have no : i ∉ X := fun g => Finset.disjoint_left.mp sep g hi
      simp [f,no]
    have van (t : I) (ht : t ∈ M) : rowSum (-q) (X ∪ Y) f t=0 := by
      rw [split_sum (-q) sep,atX,atY,pos t ht]
    obtain ⟨x,hx,nx⟩ := nonzero
    have cross := one_line hq dim van long hx
    have live : f x≠0 := by
      intro z
      have null (i : I) (hi : i ∈ X ∪ Y) : f i=0 := by
        have h := cross i hi
        rw [z,mul_zero] at h
        exact (mul_eq_zero.mp h).resolve_right nx
      rcases nz with ⟨i,hi,ne⟩|⟨i,hi,ne⟩
      · exact ne (by simpa [f,hi] using null i (Finset.mem_union.mpr (.inl hi)))
      · have no : i ∉ X := fun g => Finset.disjoint_left.mp sep g hi
        exact ne (by simpa [f,no] using null i (Finset.mem_union.mpr (.inr hi)))
    have prop (T : Finset I) (inc : T ⊆ X ∪ Y) :
        rowSum (-q) T f n * F x = rowSum (-q) T F n * f x := by
      simp only [rowSum,Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro i hi
      linear_combination wave (-q) (i*n) * (cross i (inc hi))
    have left := prop X (fun _ hi => Finset.mem_union.mpr (.inl hi))
    have right := prop Y (fun _ hi => Finset.mem_union.mpr (.inr hi))
    rw [atX] at left
    rw [atY] at right
    have short := neg n (Finset.mem_singleton_self n)
    apply mul_right_cancel₀ live
    linear_combination F x * short - left + right
  · intro eq
    obtain ⟨x,hx,nx⟩ := nonzero
    refine ⟨F,F,?_,?_,?_⟩
    · rcases Finset.mem_union.mp hx with hx|hx
      · exact Or.inl ⟨x,hx,nx⟩
      · exact Or.inr ⟨x,hx,nx⟩
    · intro t ht
      rw [← split_sum (-q) sep,long t ht]
    · intro t ht
      rw [Finset.mem_singleton.mp ht]
      linear_combination eq

end RF.T41.Fourteen.Rows.Five
