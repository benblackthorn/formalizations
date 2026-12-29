module

public import RFT41C14SixAtom

public section

/- Whole-order arithmetic and the signed short residual; all positive transforms are on the
original seven keys. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Fourteen.Newton
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Capacity

variable {q ψ : ℂ} {X Y M N P : Finset I}

theorem wave_cancel (hp : IsPrimitiveRoot ψ 7) (i : I) :
    wave ψ i * wave ψ (-i) = 1 := by
  rw [← join hp,add_neg_cancel]
  simp [wave]

theorem order_sub (hp : IsPrimitiveRoot ψ 7) {x y : ℂ}
    (a : InOrder ψ x) (b : InOrder ψ y) : InOrder ψ (x-y) := by
  rw [sub_eq_add_neg]
  exact a.add (b.neg hp)

theorem order_transform (hp : IsPrimitiveRoot ψ 7) (P : Finset I)
    {f : I → ℂ} (mem : ∀ x, InOrder ψ (f x)) (t : I) :
    InOrder ψ (rowSum ψ P f t) := by
  unfold rowSum
  induction P using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    simpa using integer_order ψ 0
  | @insert x P hx ih =>
    rw [Finset.sum_insert hx]
    exact ((mem x).mul (power_order ψ _) hp).add ih

theorem order_atom (hp : IsPrimitiveRoot ψ 7) (h i j x : I) :
    InOrder ψ (atom ψ h i j x) :=
  order_sub hp (power_order ψ _) (power_order ψ _)

/-- Partial Fourier sum corrected by twice the sum on the second subset. -/
@[expose] def shot (ψ : ℂ) (P Y : Finset I) (F : I → ℂ) (t : I) : ℂ :=
  rowSum ψ P F t - 2 * rowSum ψ Y F t

/-- Sum of two functions extended by zero from their respective subsets. -/
@[expose] def merge (X Y : Finset I) (f g : I → ℂ) (x : I) : ℂ :=
  pad X f x + pad Y g x

theorem merged_sum (ψ : ℂ) (X Y : Finset I) (f g : I → ℂ) (t : I) :
    rowSum ψ (X ∪ Y) (merge X Y f g) t =
    rowSum ψ X f t + rowSum ψ Y g t := by
  have incX : X ⊆ X ∪ Y := fun _ h => Finset.mem_union.mpr (.inl h)
  have incY : Y ⊆ X ∪ Y := fun _ h => Finset.mem_union.mpr (.inr h)
  rw [← sum_pad ψ f incX,← sum_pad ψ g incY]
  simp only [merge,rowSum,add_mul,Finset.sum_add_distrib]

theorem merge_live {f g : I → ℂ} {x : I}
    (nz : merge X Y f g x ≠ 0) :
    (∃ i ∈ X, f i ≠ 0) ∨ (∃ i ∈ Y, g i ≠ 0) := by
  by_cases h : pad X f x = 0
  · have b : pad Y g x ≠ 0 := by
      intro a
      exact nz (by simp [merge,h,a])
    have y : x ∈ Y := by by_contra n; exact b (by simp [pad,RF.T41.Fourteen.Rows.Four.fill,n])
    exact .inr ⟨x,y,by simpa [pad,RF.T41.Fourteen.Rows.Four.fill,y] using b⟩
  · have a : x ∈ X := by by_contra n; exact h (by simp [pad,RF.T41.Fourteen.Rows.Four.fill,n])
    exact .inl ⟨x,a,by simpa [pad,RF.T41.Fourteen.Rows.Four.fill,a] using h⟩

theorem no_overlap (sep : Disjoint X Y) (sol : Signed ψ X Y M N) :
    ∃ F : I → ℂ, (∃ x ∈ X ∪ Y, F x ≠ 0) ∧
      (∀ t ∈ M, rowSum ψ (X ∪ Y) F t = 0) ∧
      ∀ t ∈ N, shot ψ (X ∪ Y) Y F t = 0 := by
  obtain ⟨f,g,nz,pos,neg⟩ := sol
  let F := merge X Y f g
  have dx := Finset.disjoint_left.mp sep
  have ex (x : I) (hx : x ∈ X) : F x = f x := by
    have o : x ∉ Y := dx hx
    simp [F,merge,pad,RF.T41.Fourteen.Rows.Four.fill,hx,o]
  have ey (x : I) (hy : x ∈ Y) : F x = g x := by
    have o : x ∉ X := fun a => dx a hy
    simp [F,merge,pad,RF.T41.Fourteen.Rows.Four.fill,hy,o]
  refine ⟨F,?_,fun t ht => (merged_sum ψ X Y f g t).trans (pos t ht),?_⟩
  · rcases nz with ⟨x,hx,h⟩|⟨x,hx,h⟩
    · exact ⟨x,Finset.mem_union.mpr (.inl hx),by rw [ex x hx]; exact h⟩
    · exact ⟨x,Finset.mem_union.mpr (.inr hx),by rw [ey x hx]; exact h⟩
  · intro t ht
    have eg : rowSum ψ Y F t = rowSum ψ Y g t := by
      unfold rowSum
      exact Finset.sum_congr rfl (fun x hx => by rw [ey x hx])
    rw [shot,eg]
    unfold F
    rw [merged_sum]
    linear_combination neg t ht

end RF.T41.Fourteen.Rows.Six
