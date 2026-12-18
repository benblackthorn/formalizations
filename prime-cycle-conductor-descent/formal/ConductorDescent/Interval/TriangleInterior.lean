module

public import ConductorDescent.Interval.TriangleCodes

/-!
# Internal products of three triangles

The mask records possible residues of the internal statistic. A
complementary residue is necessary for the other row. Direct checks
over all position choices and all possible coincidences of the three
phase classes prove that the rows are entirely ternary or have three
distinct phase classes, in the latter case with just twelve layouts.
-/

public section

namespace ConductorDescent.Interval.Triangles

/-- Bit j permits residue j for one row. -/
@[expose]
def internalBits : ℕ :=
    0x000004000004000100000000000808000000000082040102000000080221 +
    0x000601000088000400020040500008810114000002000040000010800a10 * 2 ^ 240 +
    0x100401000000000000010000300002000000000000004080000004000280 * 2 ^ 480 +
    0x00016000000000000040080200a000002201000011020200000004000080 * 2 ^ 720 +
    0x000400000008000d08000040000001010030000000080605400009000001 * 2 ^ 960 +
    0x0000000000000020000000500800000002000012000800004001a80000a0 * 2 ^ 1200 +
    0x000100000200000201000800200080000020404081120000001102040400 * 2 ^ 1440 +
    0x000000942040000000000010020000004000008001005000000408520012 * 2 ^ 1680 +
    0x2100000400000810b003008040000000c181221100020008040000000810 * 2 ^ 1920 +
    0x0410000812200100000026806052010810200000000c0430000002000000 * 2 ^ 2160 +
    0x050800000204210000000080000000100403c00008400008012000200000 * 2 ^ 2400 +
    0x2144000040084001800010000200000080020080000000428000c6000800 * 2 ^ 2640 +
    0x200020000000000082040002440000018008152000900000004014010800 * 2 ^ 2880 +
    0x000020000004100402000900508800112002002200200010810000001005 * 2 ^ 3120 +
    0x082001120400000100400800100906154000040080000200010080a00000 * 2 ^ 3360 +
    0x000000002021000008000000000002000062000001000020000004200000 * 2 ^ 3600 +
    0x000000000008100108040000040000000040800008000000001005000000 * 2 ^ 3840 +
    0x008000108008100000000241810000000015000024000284000002001002 * 2 ^ 4080 +
    0x40010a140002082000840200010010000404284220082000000000408060 * 2 ^ 4320 +
    0x100150080144000000010420210400000000080000109103440140000000 * 2 ^ 4560 +
    0x014040100000000000001000005400004081080003000000c40000100002 * 2 ^ 4800 +
    0x0050c0000001021000401084000001020020408020800048010000202002 * 2 ^ 5040 +
    0x0008100000200000004000a0140000000040000450000000000100805004 * 2 ^ 5280 +
    0x000200200400000000001000020400401408000100040104000000011000 * 2 ^ 5520 +
    0x0040040041010c5001000008010000000802310404002200000800000800 * 2 ^ 5760 +
    0x000000000000000000000000000000000100042040800000a00000010200 * 2 ^ 6000

/-- The possible layouts with three distinct phases modulo cube roots. -/
@[expose]
def candidates : List Layout :=
  [(3, 0, 0, 1), (3, 0, 1, 0), (3, 0, 1, 1), (3, 1, 0, 0),
   (3, 1, 3, 0), (3, 1, 3, 1), (3, 2, 1, 0), (3, 2, 1, 1),
   (3, 2, 3, 1), (3, 4, 0, 0), (3, 4, 0, 1), (3, 4, 1, 1)]

/-- The row's own residue is permitted. -/
@[expose]
def admitted (W : Code) : Prop := internalBits.testBit (internal W % 6131) = true

/-- The complement of the row's residue is permitted. -/
@[expose]
def partner (W : Code) : Prop :=
  internalBits.testBit ((6131 - internal W % 6131) % 6131) = true

theorem distinct_test : ∀ i, admitted (distinct i) ∧ (partner (distinct i) → i ∈ candidates) := by
  unfold admitted partner
  decide +kernel

theorem marked_test : ∀ (a : Fin 3) (i : Layout),
    admitted (code i (0, a) (1, 0)) ∧ ¬partner (code i (0, a) (1, 0)) := by
  unfold admitted partner
  intro a
  fin_cases a <;> decide +kernel

theorem other_marked_test : ∀ (b : Fin 3) (i : Layout),
    admitted (code i (1, 0) (0, b)) ∧ ¬partner (code i (1, 0) (0, b)) := by
  unfold admitted partner
  intro b
  fin_cases b <;> decide +kernel

theorem repeated_test : ∀ (b : Fin 3) (i : Layout),
    admitted (code i (1, 0) (1, b)) ∧ ¬partner (code i (1, 0) (1, b)) := by
  unfold admitted partner
  intro b
  fin_cases b <;> decide +kernel

private theorem ternary_0 : ∀ (b : Fin 3) (i : Layout), admitted (code i (0, 0) (0, b)) := by
  unfold admitted
  intro b
  fin_cases b <;> decide +kernel

private theorem ternary_1 : ∀ (b : Fin 3) (i : Layout), admitted (code i (0, 1) (0, b)) := by
  unfold admitted
  intro b
  fin_cases b <;> decide +kernel

private theorem ternary_2 : ∀ (b : Fin 3) (i : Layout), admitted (code i (0, 2) (0, b)) := by
  unfold admitted
  intro b
  fin_cases b <;> decide +kernel

theorem ternary_test (a b : Fin 3) (i : Layout) : admitted (code i (0, a) (0, b)) := by
  fin_cases a
  · exact ternary_0 b i
  · exact ternary_1 b i
  · exact ternary_2 b i

end ConductorDescent.Interval.Triangles
