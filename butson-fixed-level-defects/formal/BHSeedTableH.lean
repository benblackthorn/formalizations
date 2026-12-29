module

public import BHSeedInput

public section
noncomputable section

namespace BHRamification.Eighth

open scoped ComplexConjugate

theorem deltaH : At (fun t => delta (move t))
    (2,2,0,-2) (4,1,0,-1) := by
  exact At.reduce
    (At.sub (At.mul rH (At.conjugate rH)) (At.mul tH (At.conjugate tH)))
    (by decide +kernel) (by decide +kernel)

theorem a1H : At (fun t => a1 (move t))
    (0,0,0,4) (-6,0,6,-4) := by
  exact At.reduce
    (At.mul (At.mul two deltaH) sH)
    (by decide +kernel) (by decide +kernel)

theorem a2H : At (fun t => a2 (move t))
    (-4,-8,0,8) (-20,2,0,-2) := by
  exact At.reduce
    (At.mul (At.neg deltaH) (At.add (At.mul sH (At.conjugate sH)) three))
    (by decide +kernel) (by decide +kernel)

theorem a3H : At (fun t => a3 (move t))
    (0,-4,0,0) (-6,4,-6,0) := by
  exact At.reduce
    (At.mul (At.mul two deltaH) (At.conjugate sH))
    (by decide +kernel) (by decide +kernel)

theorem b0H : At (fun t => b0 (move t))
    (-8,0,0,0) (0,0,4,0) := by
  exact At.reduce
    (At.sub (At.sub (At.add (At.mul (At.neg (At.sq (At.conjugate rH))) tH) (At.mul (At.mul
    (At.mul (At.conjugate rH) sH) tH) (At.conjugate tH))) (At.mul (At.mul three
    (At.conjugate rH)) sH)) (At.mul (At.sq sH) (At.conjugate tH)))
    (by decide +kernel) (by decide +kernel)

theorem b1H : At (fun t => b1 (move t))
    (-12,4,-12,0) (-8,-12,2,-2) := by
  exact At.reduce
    (At.add (At.add (At.sub (At.add (At.sub (At.add (At.sub (At.mul rH (At.sq (At.conjugate
    rH))) (At.mul (At.mul (At.mul rH (At.conjugate rH)) sH) (At.conjugate tH))) (At.mul
    (At.mul (At.sq (At.conjugate rH)) (At.conjugate sH)) tH)) (At.mul (At.mul (At.mul
    (At.mul (At.conjugate rH) sH) (At.conjugate sH)) tH) (At.conjugate tH))) (At.mul (At.mul
    (At.mul three (At.conjugate rH)) sH) (At.conjugate sH))) (At.mul (At.mul (At.conjugate
    rH) tH) (At.conjugate tH))) (At.mul (At.mul (At.sq sH) (At.conjugate sH)) (At.conjugate
    tH))) (At.mul (At.mul sH tH) (At.sq (At.conjugate tH))))
    (by decide +kernel) (by decide +kernel)

theorem b2H : At (fun t => b2 (move t))
    (0,8,-12,8) (-4,-4,4,-8) := by
  exact At.reduce
    (At.sub (At.sub (At.add (At.sub (At.sub (At.add (At.add (At.mul (At.mul (At.neg rH)
    (At.sq (At.conjugate rH))) (At.conjugate sH)) (At.mul (At.mul (At.mul (At.mul rH
    (At.conjugate rH)) sH) (At.conjugate sH)) (At.conjugate tH))) (At.mul (At.mul rH
    (At.conjugate rH)) (At.conjugate tH))) (At.mul (At.mul rH sH) (At.sq (At.conjugate
    tH)))) (At.mul (At.mul (At.conjugate rH) sH) (At.sq (At.conjugate sH)))) (At.mul (At.mul
    (At.mul (At.conjugate rH) (At.conjugate sH)) tH) (At.conjugate tH))) (At.mul (At.mul
    (At.mul three sH) (At.conjugate sH)) (At.conjugate tH))) (At.mul tH (At.sq (At.conjugate
    tH))))
    (by decide +kernel) (by decide +kernel)

theorem b3H : At (fun t => b3 (move t))
    (4,0,-4,4) (-4,2,2,0) := by
  exact At.reduce
    (At.add (At.add (At.add (At.mul (At.mul (At.mul (At.neg rH) (At.conjugate rH))
    (At.conjugate sH)) (At.conjugate tH)) (At.mul rH (At.sq (At.conjugate tH)))) (At.mul
    (At.conjugate rH) (At.sq (At.conjugate sH)))) (At.mul (At.mul three (At.conjugate sH))
    (At.conjugate tH)))
    (by decide +kernel) (by decide +kernel)

theorem c6H : At (fun t => c6 (move t))
    (32,0,-32,32) (-16,0,32,0) := by
  exact At.reduce
    (At.mul (At.neg b3H) (At.conjugate b0H))
    (by decide +kernel) (by decide +kernel)

theorem c3H : At (fun t => c3 (move t))
    (-512,384,0,-384) (320,-96,0,96) := by
  exact At.reduce
    (At.sub (At.add (At.add (At.mul a1H (At.conjugate a1H)) (At.mul a2H (At.conjugate a2H)))
    (At.mul a3H (At.conjugate a3H))) (At.add (At.add (At.add (At.mul b0H (At.conjugate b0H))
    (At.mul b1H (At.conjugate b1H))) (At.mul b2H (At.conjugate b2H))) (At.mul b3H
    (At.conjugate b3H))))
    (by decide +kernel) (by decide +kernel)

theorem normalH : At (fun t => 1 + s (move t) * conj (s (move t)))
    (4,-2,0,2) (0,0,0,0) := by
  exact At.reduce
    (At.add one (At.mul sH (At.conjugate sH)))
    (by decide +kernel) (by decide +kernel)

theorem topH : At (fun t => c3 (move t) ^ 2)
    (557056,-393216,0,393216) (-475136,344064,0,-344064) := by
  exact At.reduce
    (At.sq c3H)
    (by decide +kernel) (by decide +kernel)

theorem bottomH : At (fun t =>
    (1 + s (move t) * conj (s (move t)))^2 * c6 (move t) * conj (c6 (move t)))
    (139264,-98304,0,98304) (-122880,86016,0,-86016) := by
  exact At.reduce
    (At.mul (At.mul (At.sq normalH) c6H) (At.conjugate c6H))
    (by decide +kernel) (by decide +kernel)

end BHRamification.Eighth
end
