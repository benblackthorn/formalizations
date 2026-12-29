module

public import Order25OrbitAffineCycles
public import Order25OrbitAffineSplit

public section

/- Two independently normalized translation directions on the original
   finite table. The common anchor is applied BEFORE both index maps. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
open TransposeJoin

variable {A : Table} (r : Direction A) (c : Direction (T A))

/-- The doubly dephased exponents in the coordinates of the two translation directions. -/
noncomputable def clean (i j : Site) : Five :=
  N A origin origin (r.index i) (c.index j)

theorem clean_read : Ordinary A (clean r c) := by
  refine ⟨⟨r.index,c.index,fun i => -A (r.index i) origin,
    fun j => A origin origin-A origin (c.index j)⟩,?_⟩
  intro i j
  change N A origin origin (r.index i) (c.index j) =
    A (r.index i) (c.index j) + -A (r.index i) origin +
      (A origin origin-A origin (c.index j))
  unfold N
  ring

theorem clean_row (s u : Five) (j : Site) :
    clean r c (s,u) j = clean r c (s,0) j + u*r.P (c.index j) := by
  change based A (r.index (s,u)) (c.index j) - based A origin (c.index j) =
    based A (r.index (s,0)) (c.index j) - based A origin (c.index j) + u*r.P (c.index j)
  rw [r.labelled]
  ring

theorem clean_col (i : Site) (k x : Five) :
    clean r c i (k,x) = clean r c i (k,0) + x*c.P (r.index i) := by
  unfold clean
  rw [← swap_N A origin origin (r.index i) (c.index (k,x)),
      ← swap_N A origin origin (r.index i) (c.index (k,0))]
  change based (T A) (c.index (k,x)) (r.index i) - based (T A) origin (r.index i) =
    based (T A) (c.index (k,0)) (r.index i) - based (T A) origin (r.index i) +
      x*c.P (r.index i)
  rw [c.labelled]
  ring

/-- The change in the column translation word after one step along the first row orbit. -/
noncomputable def coupling : Five :=
  c.P (r.index (0,1)) - c.P (r.index (0,0))

/-- The mixed term is read at one ordered step on the first cycle.
    The rectangle identity propagates the same scalar to every k,x. -/
theorem common_step (k x : Five) :
    r.P (c.index (k,x)) = r.P (c.index (k,0)) + x*coupling r c := by
  have edge (j : Site) :
      r.P (c.index j) = clean r c (0,1) j-clean r c (0,0) j := by
    rw [clean_row r c 0 1]
    ring
  rw [edge (k,x),edge (k,0),clean_col r c (0,1) k x,clean_col r c (0,0) k x]
  unfold coupling
  ring

/-- The offset at the two chosen origins of the row and column orbits. -/
noncomputable def core (s k : Five) := clean r c (s,0) (k,0)
/-- Evaluate the row translation word at the representative of column orbit k. -/
noncomputable def pSlot (k : Five) := r.P (c.index (k,0))
/-- Evaluate the column translation word at the representative of row orbit s. -/
noncomputable def qSlot (s : Five) := c.P (r.index (s,0))

theorem chart_identity :
    clean r c = mould (core r c) (pSlot r c) (qSlot r c) (coupling r c) := by
  funext i j
  rcases i with ⟨s,u⟩
  rcases j with ⟨k,x⟩
  rw [clean_row,clean_col,common_step]
  simp only [mould,core,pSlot,qSlot]
  ring

theorem extract_chart (A : Table) (full : BothFull A)
    (row : HasTranslation A) (col : HasColumn A) :
    ∃ D : Surface, ∃ P Q : Lane, ∃ l : Five, Ordinary A (mould D P Q l) := by
  obtain ⟨a⟩ := direction_of full.1 row
  obtain ⟨b⟩ := direction_of full.2 col
  refine ⟨core a b,pSlot a b,qSlot a b,coupling a b,?_⟩
  rw [← chart_identity]
  exact clean_read a b

theorem both_covered (A : Table) (full : BothFull A)
    (row : HasTranslation A) (col : HasColumn A) : Covered (tag A) := by
  obtain ⟨D,P,Q,l,e⟩ := extract_chart A full row col
  exact (transfer_covered e).mpr (split_covered (full_move e full))

end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
