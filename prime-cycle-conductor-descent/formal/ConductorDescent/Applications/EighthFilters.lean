module

public import ConductorDescent.Applications.EighthSeparation

/-!
# Two residue tests for each comparison

Mark residues of four-column sums modulo 32767 and 32765.
The verification uses only the separation property. In
particular, the moduli need no primality assumption.
-/

public section

namespace ConductorDescent.Pentagon.Eighth

open Quarter

/-- One comparison and two tables of four words, each word of width 8192. -/
abbrev Entry := (List ℕ × List ℕ) × (List ℕ × List ℕ)

/-- Residue membership for a single modulus. -/
def marked (ws : List ℕ) (m x : ℕ) :=
  let r := x % m
  (ws.getD (r/8192) 0).testBit (r%8192)

/-- Both residues have been marked. -/
def present (f : List ℕ × List ℕ) (x : ℕ) := marked f.1 32767 x && marked f.2 32765 x

/-- Proposed indicators of the first sums for all comparisons. -/
noncomputable def comparisons : List Entry := eval% (
  let ps := delta% pools
  (delta% partitions).map fun s =>
    let xs := s.1.foldl (fun (xs : List ℕ) i =>
      xs.flatMap (fun x => (ps.getD i []).map fun y => (x+y)%2^40)) [0]
    let bits := fun m =>
      let u := xs.foldl (fun a x => a ||| (1 <<< (x%m))) 0
      (List.range 4).map fun j => (u >>> (j*8192)) % 2^8192
    (s,bits 32767,bits 32765))

theorem firsts : comparisons.map Prod.fst = partitions := by decide +kernel

theorem checked : (comparisons.all fun e => separates (present e.2) e.1) = true := by
  decide +kernel

theorem impossible {s : List ℕ × List ℕ} (hs : s ∈ partitions) :
    ¬ Attains (s.1 ++ s.2) (target : Value) := by
  rw [← firsts, List.mem_map] at hs
  obtain ⟨e,he,rfl⟩ := hs
  exact exclude (List.all_eq_true.mp checked e he)

end ConductorDescent.Pentagon.Eighth
