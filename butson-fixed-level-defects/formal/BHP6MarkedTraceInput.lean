module

public import BHP6SelectedRawCoefficientBridge

public section

namespace BHP6.MarkedTraceInput

open Matrix
open BHP6.Dita.RawChart

/-- Two physical minors, indexed by the printed order (not by their determinant). -/
inductive Mark where
  | first
  | second

/-- Row indices retained in each of the two order-21 minors. -/
@[expose] def rmap : Mark → Fin 21 → Fin 30
  | .first => ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,20,22]
  | .second => ![0,3,4,6,7,8,10,12,13,14,15,16,17,18,19,20,22,23,24,25,28]

/-- Column indices retained in each of the two order-21 minors. -/
@[expose] def cmap : Mark → Fin 21 → Fin 25
  | .first => ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,19,20,24]
  | .second => ![0,1,2,3,5,6,7,8,9,10,12,13,14,15,16,17,18,20,22,23,24]

end BHP6.MarkedTraceInput
