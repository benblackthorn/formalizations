module

public import Cyc22EraseTripleCore

public section

/- All omitted factors use the indexed physical sets, not the projected keys. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Triple
open scoped BigOperators Classical
namespace Data

variable {R : Type} [CommRing R] (s : Data R) (i : Index)

theorem xu {k : G} (hk : k ∈ A i) : s.x k * s.u i k = s.D i := by
  unfold u D
  rw [← mul_assoc,Finset.mul_prod_erase _ _ hk]

theorem Xv {j : G} (hj : j ∈ (V i)ᶜ) : s.X j * s.v i j = s.D i := by
  unfold v D
  rw [mul_left_comm,Finset.mul_prod_erase _ _ hj]

theorem yr {j : G} (hj : j ∈ V i) : s.y j * s.r i j = s.P i := by
  unfold r P
  rw [← mul_assoc,Finset.mul_prod_erase _ _ hj]

theorem Yf {k : G} (hk : k ∈ (A i)ᶜ) : s.Y k * s.f i k = s.P i := by
  unfold f P
  rw [mul_left_comm,Finset.mul_prod_erase _ _ hk]

end Data

variable {i : Index} {q : ℂ} {z : G → ℂ}

/-- Reciprocal equations with a vanishing value at the triple pin. -/
@[expose] def Heavy (i : Index) (q : ℂ) (z : G → ℂ) : Prop :=
  z (pin i) = 0 ∧ Dihedral.Heavy q (A i) (V i) (h i q) z

theorem readU (hz : Heavy i q z) {k : G} (hk : k ∈ A i) :
    (complex i q).u i k = (complex i q).D i * wave q z k := by
  rw [← (complex i q).xu i hk]
  have he : (complex i q).x k * wave q z k = 1 := hz.2.1 k hk
  rw [mul_comm ((complex i q).x k),mul_assoc,he,mul_one]

theorem readV (hz : Heavy i q z) {j : G} (hj : j ∈ (V i)ᶜ) :
    (complex i q).v i j = (complex i q).D i * z j := by
  rw [← (complex i q).Xv i hj]
  have he : (complex i q).X j * z j = 1 := hz.2.2 j hj
  rw [mul_comm ((complex i q).X j),mul_assoc,he,mul_one]

theorem readR (line : Lines q (A i) (V i) (h i q) (w i q)) {j : G} (hj : j ∈ V i) :
    (complex i q).r i j = (complex i q).P i / w i q j := by
  apply (eq_div_iff ((line.2.1 j).mpr hj)).mpr
  rw [mul_comm]
  exact (complex i q).yr i hj

theorem readF (line : Lines q (A i) (V i) (h i q) (w i q))
    {k : G} (hk : k ∈ (A i)ᶜ) :
    (complex i q).f i k = (complex i q).P i / wave q (w i q) k := by
  apply (eq_div_iff ((line.2.2.2 k).mpr hk)).mpr
  rw [mul_comm]
  exact (complex i q).Yf i hk

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Triple
end
