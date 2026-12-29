module

public import Cyc22EraseSegreFreePivot

public section

/- Weighted pencil: no normalization by the section until its unit is proved. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread
open scoped BigOperators Classical

variable {R T : Type} [CommRing R] [Algebra ℂ R] [CommRing T] [Algebra ℂ T]
variable {q : ℂ} {m : SegreFamily q R} {z : Index}

theorem carry_letters (hq : IsPrimitiveRoot q 22)
    (one : Level m.s (entries m) 1 m.g)
    {ρ : R →ₐ[ℂ] T} {v : T} (hv : v * ρ (entries m z) = 1)
    {φ : Track (coordinate z) q →ₐ[ℂ] T}
    (read : ∀ l : Letter, φ (takeWord (coordinate z) q (MvPolynomial.X l)) =
      slots (rescale (m.push ρ) v) l)
    (l : Letter) :
    ∃ y : R, Level m.s (entries m) 1 y ∧
      ρ y = ρ (entries m z) * φ (takeWord (coordinate z) q (MvPolynomial.X l)) := by
  have inv : ρ (entries m z) * v = 1 := (mul_comm _ _).trans hv
  rw [read]
  cases l with
  | param =>
    refine ⟨entries m z * m.s,(Level.slot m.s (entries m) z).mul (Level.param _ _),?_⟩
    rw [map_mul]; rfl
  | radial =>
    refine ⟨m.g,one,?_⟩
    change ρ m.g = ρ (entries m z) * (v * ρ m.g)
    rw [← mul_assoc,inv,one_mul]
  | time i j =>
    refine ⟨m.F i j,Level.slot m.s (entries m) (i,j),?_⟩
    change ρ (m.F i j) = ρ (entries m z) * (v * ρ (m.F i j))
    rw [← mul_assoc,inv,one_mul]
  | freq i j =>
    refine ⟨m.H i j,?_,?_⟩
    · rw [← of_annihilator hq (m.F i) (m.H i) (m.annihilate i) j,backward]
      apply Level.times
      exact Level.sum _ _ _ _ (fun l => Level.times _ (Level.slot m.s (entries m) (i,l)))
        Finset.univ
    · change ρ (m.H i j) = ρ (entries m z) * (v * ρ (m.H i j))
      rw [← mul_assoc,inv,one_mul]

theorem free_letters (hq : IsPrimitiveRoot q 22) (g : m.g = 1)
    {ρ : R →ₐ[ℂ] T} {v : T} (hv : v * ρ (entries m z) = 1)
    {φ : Track (coordinate z) q →ₐ[ℂ] T}
    (read : ∀ l : Letter, φ (takeWord (coordinate z) q (MvPolynomial.X l)) =
      slots (rescale (m.push ρ) v) l)
    (l : Letter) :
    ∃ y : R, Level m.s (entries m) 1 y ∧
      ρ y = ρ (entries m z) * φ (takeWord (coordinate z) q (MvPolynomial.X l)) := by
  refine carry_letters (m := m) (ρ := ρ) (z := z) (v := v) (φ := φ) hq ?_ hv read l
  rw [g]
  have h := (Level.coefficient m.s (entries m) 1).weak (Nat.zero_le 1)
  rwa [map_one] at h

theorem free_carry (M : SegreFamily q R) (ρ : R →ₐ[ℂ] T) (φ : Track (coordinate z) q →ₐ[ℂ] T)
    (read : ∀ l : Letter, ∃ y : R, Level M.s (entries M) 1 y ∧
        ρ y = ρ (entries M z) * φ (takeWord (coordinate z) q (MvPolynomial.X l)))
    (x : Track (coordinate z) q) :
    ∃ (n : ℕ) (y : R), Level M.s (entries M) n y ∧
      ρ y = ρ (entries M z) ^ n * φ x := by
  let X := entries M z
  let t := M.s
  let E := takeWord (coordinate z) q
  obtain ⟨P,hP⟩ := word_surjective (coordinate z) q x
  rw [← hP]
  clear hP x
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,algebraMap ℂ _ c,Level.scalar _ _ _,?_⟩
    change ρ (algebraMap ℂ _ c) = ρ X ^ 0 * φ (E (algebraMap ℂ Words c))
    rw [ρ.commutes,E.commutes,φ.commutes,pow_zero,one_mul]
  | add P Q hP hQ =>
    obtain ⟨j,A,ha,ea⟩ := hP
    obtain ⟨n,B,hb,eb⟩ := hQ
    refine ⟨j+n,A*X^n + B*X^j,
      .add (ha.mul (Level.power t (entries M) z n))
        ((hb.mul (Level.power t (entries M) z j)).weak (Nat.add_comm n j).le),?_⟩
    change ρ (A*X^n + B*X^j) = ρ X ^ (j+n) * φ (E (P+Q))
    change ρ A = ρ X ^ j * φ (E P) at ea
    change ρ B = ρ X ^ n * φ (E Q) at eb
    rw [map_add,map_mul,map_mul,map_pow,map_pow,ea,eb,map_add E,map_add φ,pow_add]
    ring
  | mul_X P l hP =>
    obtain ⟨j,A,ha,ea⟩ := hP
    obtain ⟨B,hb,eb⟩ := read l
    refine ⟨j+1,A*B,ha.mul hb,?_⟩
    change ρ (A*B) = ρ X ^ (j+1) * φ (E (P * MvPolynomial.X l))
    change ρ A = ρ X ^ j * φ (E P) at ea
    change ρ B = ρ X * φ (E (MvPolynomial.X l)) at eb
    rw [map_mul,ea,eb,map_mul E,map_mul φ,pow_succ,mul_mul_mul_comm]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread
end
