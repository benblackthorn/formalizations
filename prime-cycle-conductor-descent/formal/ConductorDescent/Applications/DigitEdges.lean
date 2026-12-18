module

public import ConductorDescent.Applications.DigitJoin
import ConductorDescent.Applications.DigitTimes

/-!
# The directed edge equations

The coefficient of a site in a first moment is the
difference of its outgoing and incoming marks. Only the
first fourteen nonzero lags will be needed for elimination.
-/

public section

namespace ConductorDescent.DigitCheck

open Motion

/-- The signed incidence in a list of displacement-one edges. -/
@[expose]
def incident (B : Batch) (b : Bool) (t j : ℕ) : Lanes :=
  diff (mark (source B b t j)) (mark (source B b t ((29 + j - t) % 29)))

/-- One linear edge equation at the given lag. -/
@[expose]
def edgeRow (B : Batch) (t : ℕ) : Lanes :=
  pair B.width (incident B false t) (incident B true t)

variable {B : Batch} {p t : ℕ} {u v : ResidueWord}

private theorem reindex (f u : ResidueWord) (a : CyclicTime 29) :
    (∑ i, f (a⁻¹ * i) * u i) = ∑ i, f i * u (i * a) := by
  rw [← Equiv.sum_comp (Equiv.mulLeft a) (fun i => f (a⁻¹ * i) * u i)]
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm a i]

private theorem edge_score (hp : p < B.width) (ht : t < 29) (u : ResidueWord) (b : Bool) :
    rowScore p (incident B b t) u =
      directedMoment (height (B.row p) (B.code p) b) u 1 (time t) := by
  let f : ResidueWord :=
    fun i => if difference (height (B.row p) (B.code p) b) (time t) i = 1 then 1 else 0
  calc
    _ = ∑ i, (f i - f ((time t)⁻¹ * i)) * u i := by
      rw [← time_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [incident, at_diff, at_mark, source_bit hp (Finset.mem_range.mp hi),
        source_bit hp (Nat.mod_lt _ (by decide)), time_sub ht, f]
    _ = _ := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [reindex, ← Finset.sum_sub_distrib]
      simp only [← mul_sub]
      simp only [directedMoment, f, ite_mul, one_mul, zero_mul, pow_one]

theorem Solution.edge (h : Solution (B.row p) (B.code p) u v)
    (hp : p < B.width) (ht : 0 < t) (ht' : t < 29) :
    score B.width p 58 (edgeRow B t) (join u v) = 0 := by
  rw [edgeRow, score_pair hp, edge_score hp ht', edge_score hp ht']
  exact h.linear.lags _ (time_nontrivial ht ht')

end ConductorDescent.DigitCheck
