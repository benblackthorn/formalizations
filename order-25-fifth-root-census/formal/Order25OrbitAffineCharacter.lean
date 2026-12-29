module

public import Order25OrbitAffineProject
import Order25OrbitAffineLine
import Order25LabelsGram

public section

/- Only the general character cancellation theorem Gram.covers is used
   from the latter import. No six-tag chart, list or rank input. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
open TransposeJoin

/-- Every difference of distinct rows takes all five exponent values. -/
@[expose]
def Full (A : Table) : Prop :=
  ∀ i j : Site, i ≠ j → Function.Surjective (fun k => A i k - A j k)

/-- Differences of distinct rows and of distinct columns each take all five values. -/
@[expose]
def BothFull (A : Table) : Prop := Full A ∧ Full (T A)

theorem full_read {m : Move} {A B : Table} (e : Reads m A B)
    (h : Full A) : Full B := by
  intro i j ne v
  obtain ⟨k,hk⟩ := h (m.rows i) (m.rows j) (fun eq => ne (m.rows.injective eq))
    (v-m.f i+m.f j)
  change A (m.rows i) k - A (m.rows j) k = v-m.f i+m.f j at hk
  refine ⟨m.cols.symm k,?_⟩
  change B i (m.cols.symm k) - B j (m.cols.symm k) = v
  rw [e i,e j,Equiv.apply_symm_apply]
  calc
    _ = A (m.rows i) k - A (m.rows j) k + m.f i - m.f j := by ring
    _ = _ := by rw [hk]; ring

theorem full_move {A B : Table} (h : Ordinary A B) (p : BothFull A) : BothFull B := by
  obtain ⟨m,e⟩ := h
  exact ⟨full_read e p.1,full_read (flipped e) p.2⟩

theorem full_sep {A : Table} (h : Full A) : Function.Injective (fun i => cls (A i)) := by
  intro i j same
  apply Classical.byContradiction
  intro ne
  obtain ⟨k,hk⟩ := h i j ne (A i origin - A j origin + 1)
  change A i k - A j k = A i origin - A j origin + 1 at hk
  have eq := (class_at (A i) (A j) origin).mp same k
  have bad : (1 : Five) = 0 := by
    calc
      _ = (A i origin-A j origin+1) - (A i origin-A j origin) := by ring
      _ = (A i k-A i origin)-(A j k-A j origin) := by rw [← hk]; ring
      _ = _ := sub_eq_zero.mpr eq
  exact (by decide : (1 : Five) ≠ 0) bad

/-- A nontrivial additive character with a ring map reversing the exponents of its values. -/
structure Fifth (K : Type*) [CommRing K] where
  /-- A nontrivial additive character of the field of five elements with values in K. -/
  χ : Five → K
  /-- A ring endomorphism acting on character values by negating the exponent. -/
  c : K →+* K
  at_zero : χ 0 = 1
  nontrivial : χ 1 ≠ 1
  add : ∀ a b, χ (a+b) = χ a * χ b
  neg : ∀ a, c (χ a) = χ (-a)

variable {K : Type*} [CommRing K] (w : Fifth K)

/-- Character evaluation gives zero inner product for every distinct pair of rows. -/
@[expose]
def Rows (A : Table) : Prop :=
  ∀ i j : Site, i ≠ j → (∑ k : Site, w.χ (A i k) * w.c (w.χ (A j k))) = 0

/-- Both row and column orthogonality hold after evaluation by the character. -/
@[expose]
def BH (A : Table) : Prop := Rows w A ∧ Rows w (T A)

theorem character_sub (x y : Five) :
    w.χ x * w.c (w.χ y) = w.χ (x-y) := by rw [w.neg,← w.add,sub_eq_add_neg]

variable [IsDomain K] [CharZero K]

/-- Stronger for the chart join: use actual 25-slot difference rows
    directly, before any height, reindexing or choice of cycles. -/
theorem full_of_rows {A : Table} (p : Rows w A) : Full A := by
  intro i j h
  apply Gram.covers w.χ w.c w.at_zero w.nontrivial w.add w.neg
  simpa only [character_sub w] using p i j h

theorem full_of_bh {A : Table} (p : BH w A) : BothFull A :=
  ⟨full_of_rows w p.1,full_of_rows w p.2⟩

end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
