module

public import Cyc22EraseSegrePrincipal

public section

/- The interior is compared over commutative ℂ-algebras, not only points. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {q : ℂ} {d : Plane}

/-- Plane with only the origin coefficient shifted. -/
@[expose] def shifted (d : Plane) (t : ℂ) : Plane :=
  { d with coeff := bump d.coeff 0 0 t }

theorem unchanged {k : ↥(roster q)} {h w : G → ℂ}
    (line : Lines q k.val.1 k.val.2 h w) (d : Plane) (t : ℂ) :
    reference (sheet q h w) (shifted d t).coeff = reference (sheet q h w) d.coeff := by
  have no : sheet q h w 0 0 = 0 := by
    unfold sheet
    by_cases ha : (0 : G) ∈ k.val.1
    · have hz : wave q w 0 = 0 := by
        by_contra hn
        exact (Finset.mem_compl.mp ((line.2.2.2 0).mp hn)) ha
      rw [hz,zero_mul]
    · have hz : h 0 = 0 := by
        by_contra hn
        exact ha ((line.1 0).mp hn)
      rw [hz,mul_zero]
  change reference (sheet q h w) (bump d.coeff 0 0 t) = _
  rw [bumped,no,mul_zero,add_zero]

theorem keep_marks (lit : d.visible q) (t : ℂ) : (shifted d t).visible q := by
  intro k
  obtain ⟨h,w,line,good⟩ := lit k
  exact ⟨h,w,line,by rw [unchanged (k := k) line]; exact good⟩

theorem weighted_bump (F : G → G → R) (d : Plane) (t : ℂ) :
    reference F (shifted d t).coeff =
    reference F d.coeff + algebraMap ℂ R t * F 0 0 := by
  have term (z : G × G) :
      algebraMap ℂ R (if z = (0,0) then t else 0) =
        if z = (0,0) then algebraMap ℂ R t else 0 := by
    by_cases e : z = (0,0) <;> simp [e]
  change reference F (bump d.coeff 0 0 t) = _
  simp only [reference,bump,map_add,term,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul]; simp

/-- Value of the plane section on the central time and reciprocal coordinates. -/
abbrev value (d : Plane) (q : ℂ) := sectionValue d (timeX q) (timeD q)

theorem shifted_value (d : Plane) (q t : ℂ) :
    value (shifted d t) q = value d q + algebraMap ℂ (Critical q central) t := by
  unfold value sectionValue
  rw [weighted_bump,(central_rows q).time 0,mul_one]

theorem map_value (π : Critical q central →ₐ[ℂ] R) (d : Plane) :
    π (value d q) = sectionValue d (π ∘ timeX q) (π ∘ timeD q) := by
  simp only [value,sectionValue,reference,map_sum,map_mul,π.commutes,Function.comp_apply]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior
end
