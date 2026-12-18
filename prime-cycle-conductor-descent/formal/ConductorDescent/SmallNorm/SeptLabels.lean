module

public import ConductorDescent.SmallNorm.SeptCoordinates

/-!
# Relabellings of the eighteen inventories

The fields give the images of the first symbol in each
occupied class. Only free classes may turn, and only
classes with identical inventories may be permuted.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

/-- Number of permitted relabellings of each projected inventory. -/
@[expose]
def fan : Fin 18 → ℕ :=
  ![1, 3, 3, 18, 3, 9, 162, 1, 1, 1, 3, 3, 3, 1, 1, 3, 3, 18]

/-- First index of the relabellings for each projected inventory. -/
@[expose]
def offset : Fin 18 → ℕ :=
  ![0, 1, 4, 7, 25, 28, 37, 199, 200, 201, 202, 205, 208, 211, 212, 213, 216, 219]

/-- Relabellings of occupied classes, slots 0–236 packed in 16-bit fields. -/
@[expose]
def renumberB0 : ℕ :=
    0x075006500840074006400830073006300050004000300050004000300000 +
    0x073006300050004000300580048003800570047003700560046003600850 * 2 ^ 240 +
    0xa8309830b730a7309730b630a63096300850075006500840074006400830 * 2 ^ 480 +
    0xa7509750b650a6509650b840a8409840b740a7409740b640a6409640b830 * 2 ^ 720 +
    0x794069408b307b306b308a307a306a30893079306930b850a8509850b750 * 2 ^ 960 +
    0x7b506b508a507a506a508950795069508b407b406b408a407a406a408940 * 2 ^ 1200 +
    0xa4709470b370a3709370b560a5609560b460a4609460b360a36093608b50 * 2 ^ 1440 +
    0x49603960b580a5809580b480a4809480b380a3809380b570a5709570b470 * 2 ^ 1680 +
    0x4b703b705a704a703a705970497039705b604b603b605a604a603a605960 * 2 ^ 1920 +
    0x749064908390739063905b804b803b805a804a803a805980498039805b70 * 2 ^ 2160 +
    0x73b063b085a075a065a084a074a064a083a073a063a08590759065908490 * 2 ^ 2400 +
    0x4890389057904790379056904690369085b075b065b084b074b064b083b0 * 2 ^ 2640 +
    0x47b037b056b046b036b058a048a038a057a047a037a056a046a036a05890 * 2 ^ 2880 +
    0x0040003000500040003000500040003000000000000058b048b038b057b0 * 2 ^ 3120 +
    0x084007400640083007300630005000400030083007300630003000300050 * 2 ^ 3360 +
    0x000000000000058004800380057004700370056004600360085007500650 * 2 ^ 3600

/-- Images of the initial symbols of up to four classes at indices 0–236. -/
@[expose]
def renumber (i : ℕ) : ℕ :=
  (renumberB0 >>> (16 * i)) % 2 ^ 16

/-- The relabelling with a given index for this inventory. -/
@[expose]
def label (t : Fin 18) (i : ℕ) : ℕ := renumber (offset t + i)

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
