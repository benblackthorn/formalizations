module

public import BHSeedInput

public section
noncomputable section

namespace BHRamification.Eighth

open scoped ComplexConjugate

theorem deltaV : At (fun _ => delta stay)
    (2,0,0,0) (0,0,0,0) := by
  exact At.reduce
    (At.sub (At.mul rV (At.conjugate rV)) (At.mul tV (At.conjugate tV)))
    (by decide +kernel) (by decide +kernel)

theorem a1V : At (fun _ => a1 stay)
    (-4,0,-4,-4) (0,0,0,0) := by
  exact At.reduce
    (At.mul (At.mul two deltaV) sV)
    (by decide +kernel) (by decide +kernel)

theorem a2V : At (fun _ => a2 stay)
    (-12,0,0,0) (0,0,0,0) := by
  exact At.reduce
    (At.mul (At.neg deltaV) (At.add (At.mul sV (At.conjugate sV)) three))
    (by decide +kernel) (by decide +kernel)

theorem a3V : At (fun _ => a3 stay)
    (-4,4,4,0) (0,0,0,0) := by
  exact At.reduce
    (At.mul (At.mul two deltaV) (At.conjugate sV))
    (by decide +kernel) (by decide +kernel)

theorem b0V : At (fun _ => b0 stay)
    (-8,0,0,0) (0,0,0,0) := by
  exact At.reduce
    (At.sub (At.sub (At.add (At.mul (At.neg (At.sq (At.conjugate rV))) tV) (At.mul (At.mul
    (At.mul (At.conjugate rV) sV) tV) (At.conjugate tV))) (At.mul (At.mul three
    (At.conjugate rV)) sV)) (At.mul (At.sq sV) (At.conjugate tV)))
    (by decide +kernel) (by decide +kernel)

theorem b1V : At (fun _ => b1 stay)
    (-8,12,8,0) (0,0,0,0) := by
  exact At.reduce
    (At.add (At.add (At.sub (At.add (At.sub (At.add (At.sub (At.mul rV (At.sq (At.conjugate
    rV))) (At.mul (At.mul (At.mul rV (At.conjugate rV)) sV) (At.conjugate tV))) (At.mul
    (At.mul (At.sq (At.conjugate rV)) (At.conjugate sV)) tV)) (At.mul (At.mul (At.mul
    (At.mul (At.conjugate rV) sV) (At.conjugate sV)) tV) (At.conjugate tV))) (At.mul (At.mul
    (At.mul three (At.conjugate rV)) sV) (At.conjugate sV))) (At.mul (At.mul (At.conjugate
    rV) tV) (At.conjugate tV))) (At.mul (At.mul (At.sq sV) (At.conjugate sV)) (At.conjugate
    tV))) (At.mul (At.mul sV tV) (At.sq (At.conjugate tV))))
    (by decide +kernel) (by decide +kernel)

theorem b2V : At (fun _ => b2 stay)
    (0,8,4,-8) (0,0,0,0) := by
  exact At.reduce
    (At.sub (At.sub (At.add (At.sub (At.sub (At.add (At.add (At.mul (At.mul (At.neg rV)
    (At.sq (At.conjugate rV))) (At.conjugate sV)) (At.mul (At.mul (At.mul (At.mul rV
    (At.conjugate rV)) sV) (At.conjugate sV)) (At.conjugate tV))) (At.mul (At.mul rV
    (At.conjugate rV)) (At.conjugate tV))) (At.mul (At.mul rV sV) (At.sq (At.conjugate
    tV)))) (At.mul (At.mul (At.conjugate rV) sV) (At.sq (At.conjugate sV)))) (At.mul (At.mul
    (At.mul (At.conjugate rV) (At.conjugate sV)) tV) (At.conjugate tV))) (At.mul (At.mul
    (At.mul three sV) (At.conjugate sV)) (At.conjugate tV))) (At.mul tV (At.sq (At.conjugate
    tV))))
    (by decide +kernel) (by decide +kernel)

theorem b3V : At (fun _ => b3 stay)
    (0,0,0,-4) (0,0,0,0) := by
  exact At.reduce
    (At.add (At.add (At.add (At.mul (At.mul (At.mul (At.neg rV) (At.conjugate rV))
    (At.conjugate sV)) (At.conjugate tV)) (At.mul rV (At.sq (At.conjugate tV)))) (At.mul
    (At.conjugate rV) (At.sq (At.conjugate sV)))) (At.mul (At.mul three (At.conjugate sV))
    (At.conjugate tV)))
    (by decide +kernel) (by decide +kernel)

theorem c6V : At (fun _ => c6 stay)
    (0,0,0,-32) (0,0,0,0) := by
  exact At.reduce
    (At.mul (At.neg b3V) (At.conjugate b0V))
    (by decide +kernel) (by decide +kernel)

theorem c3V : At (fun _ => c3 stay)
    (-256,0,0,0) (0,0,0,0) := by
  exact At.reduce
    (At.sub (At.add (At.add (At.mul a1V (At.conjugate a1V)) (At.mul a2V (At.conjugate a2V)))
    (At.mul a3V (At.conjugate a3V))) (At.add (At.add (At.add (At.mul b0V (At.conjugate b0V))
    (At.mul b1V (At.conjugate b1V))) (At.mul b2V (At.conjugate b2V))) (At.mul b3V
    (At.conjugate b3V))))
    (by decide +kernel) (by decide +kernel)

theorem normalV : At (fun _ => 1 + s stay * conj (s stay))
    (4,0,0,0) (0,0,0,0) := by
  exact At.reduce
    (At.add one (At.mul sV (At.conjugate sV)))
    (by decide +kernel) (by decide +kernel)

end BHRamification.Eighth
end
