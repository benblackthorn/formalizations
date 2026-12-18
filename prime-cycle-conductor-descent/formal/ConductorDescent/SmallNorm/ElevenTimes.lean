module

public import ConductorDescent.SmallNorm.CoordinateFrame
public import ConductorDescent.SmallNorm.ElevenReduction

/-!
# Numbers surviving the time equations for heptads at order eleven

Origin and unit can be fixed in advance. A constant can be added
to all coefficients since the product of the positions in a finite
abelian group of odd order is one. The two mixed inventories have just two additional free sites.
For the pure heptad each doubled letter gives a free pair with a
prescribed sum. The permutation check uses the sum of powers of two.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven

universe u

open Seventh

variable {G : Type u} [CommGroup G] {t : Fin 11 ≃ G}

/-- Surviving words, in the order of their cyclic times. -/
@[expose]
def observed : Fin 27 → Fin 11 → ℕ :=
  ![![0, 15, 30, 60, 30, 75, 90, 75, 90, 45, 60],
    ![0, 15, 30, 75, 60, 45, 75, 90, 90, 30, 60],
    ![0, 15, 30, 90, 60, 30, 45, 60, 75, 90, 75],
    ![0, 15, 45, 30, 60, 75, 90, 90, 60, 30, 75],
    ![0, 15, 45, 60, 30, 75, 90, 90, 30, 60, 75],
    ![0, 15, 45, 90, 30, 60, 75, 60, 30, 75, 90],
    ![0, 15, 45, 90, 60, 30, 75, 30, 60, 75, 90],
    ![0, 15, 60, 30, 30, 90, 45, 90, 75, 60, 75],
    ![0, 15, 60, 45, 90, 75, 90, 60, 75, 30, 30],
    ![0, 15, 60, 60, 30, 75, 30, 90, 45, 75, 90],
    ![0, 15, 60, 75, 30, 90, 90, 75, 60, 30, 45],
    ![0, 15, 60, 75, 75, 90, 45, 90, 30, 60, 30],
    ![0, 15, 75, 30, 60, 45, 90, 75, 30, 90, 60],
    ![0, 15, 75, 60, 30, 90, 90, 60, 75, 30, 45],
    ![0, 15, 75, 75, 90, 90, 30, 45, 30, 60, 60],
    ![0, 15, 75, 90, 60, 75, 45, 60, 30, 90, 30],
    ![0, 15, 90, 30, 90, 75, 60, 30, 45, 75, 60],
    ![0, 15, 90, 45, 60, 60, 75, 75, 90, 30, 30],
    ![0, 15, 90, 60, 75, 30, 75, 60, 30, 90, 45],
    ![0, 15, 90, 75, 45, 90, 30, 60, 75, 30, 60],
    ![0, 15, 90, 75, 60, 30, 60, 75, 30, 90, 45],
    ![5, 20, 50, 95, 60, 90, 35, 30, 80, 75, 65],
    ![5, 20, 65, 90, 75, 60, 95, 80, 30, 50, 35],
    ![5, 20, 95, 50, 80, 75, 35, 65, 30, 60, 90],
    ![10, 25, 40, 60, 100, 75, 85, 55, 90, 30, 70],
    ![10, 25, 60, 75, 90, 100, 55, 40, 70, 85, 30],
    ![10, 25, 75, 60, 100, 90, 40, 70, 55, 30, 85]]

private def fullZeroFrame : Frame 11 5 :=
  ⟨4, 5, ![7, 6, 8, 9, 10],
    ![0x9000a7, 0x700a08, 0x80a009, 0x8a0008, 0x0, 0x100000, 0x10, 0x1, 0x100, 0x1000, 0x10000]⟩

private def fullZeroWeights : Fin 11 → ℕ :=
  ![(0x300000000200003900000000000009900008000a00009000002000000000 +
     0x310000200000000100000000080000000000a000200000 * 2 ^ 240),
    (0x300000000100003800000000000008a00008000a0000a000003000000000 +
     0x310000100000000100000000080000000000a000300000 * 2 ^ 240),
    (0x200000000100002800000000000008a0000900090000a000003000000000 +
     0x3200001000000002000000000900000000009000300000 * 2 ^ 240),
    (0x300000000700003800000000000008400008000400004000003000000000 +
     0x3700007000000007000000000800000000004000300000 * 2 ^ 240),
    0,
    0,
    0,
    0,
    0,
    0,
    0]

private theorem fullZero_ready :
    fullZeroFrame.Ready heptad (fourSeven 0) fullZeroWeights := by
  unfold Frame.Ready Line BaseTest CycleTest
  decide +kernel

private theorem tuple_five {P : (Fin 5 → Fin 9) → Prop}
    (h : ∀ a b c d e, P ![a, b, c, d, e]) (f : Fin 5 → Fin 9) : P f := by
  have eq : ![f 0, f 1, f 2, f 3, f 4] = f := by funext i; fin_cases i <;> rfl
  exact eq ▸ h (f 0) (f 1) (f 2) (f 3) (f 4)

private def double (c : ℕ) (i : Fin 9) : ℕ :=
  2 ^ (i.val + 2) + 2 ^ ((c + 10 * (i.val + 2)) % 11)

private def quick (z a b c d : Fin 9) : ℕ :=
  3 + 2 ^ (z.val + 2) + double (9 + 7 * (z.val + 2)) a +
    double (7 + 8 * (z.val + 2)) b + double (8 + 9 * (z.val + 2)) c +
    double (8 + 8 * (z.val + 2)) d

private theorem quick_total (z a b c d : Fin 9) :
    fullZeroFrame.total ![z, a, b, c, d] = quick z a b c d := by
  have e (j : Fin 9) : (j.val + 2) % 11 = j.val + 2 := Nat.mod_eq_of_lt (by omega)
  simp [Frame.total, Frame.times, form, fullZeroFrame, digit, quick, double,
    Fin.sum_univ_succ, e, Nat.add_assoc]
  rw [show (3 : ℕ) = 1 + 2 by rfl]
  ac_rfl

private theorem quick_check : ∀ z a b c d, quick z a b c d = 2047 →
    ∃ j, ∀ i, observed j ⟨fullZeroFrame.times ![z, a, b, c, d] i,
      Nat.mod_lt _ (by decide)⟩ = fourSeven 0 i := by
  intro z
  fin_cases z <;> decide +kernel

private theorem fullZero_times : ∀ y, fullZeroFrame.total y = 2047 →
    ∃ j, ∀ i, observed j ⟨fullZeroFrame.times y i, Nat.mod_lt _ (by decide)⟩ = fourSeven 0 i := by
  apply tuple_five
  intro z a b c d
  rw [quick_total]
  exact quick_check z a b c d

private theorem fullZero_limit (sys : Equations heptad (fourSeven 0) t) :
    ∃ x, Numbered t 4 5 x ∧ ∃ j, ∀ i, observed j (x i) = fourSeven 0 i := by
  obtain ⟨x, num, y, eq, total⟩ := Frame.eleven fullZero_ready sys
  obtain ⟨j, hj⟩ := fullZero_times y total
  refine ⟨x, num, j, fun i => ?_⟩
  exact (congrArg (observed j) (Fin.ext (eq i))).trans (hj i)

private def fullFiveFrame : Frame 11 2 :=
  ⟨4, 5, ![7, 10],
    ![0x867, 0x16, 0xa6, 0x849, 0x0, 0x100, 0x477, 0x1, 0x496, 0x862, 0x10]⟩

private def fullFiveWeights : Fin 11 → ℕ :=
  ![(0x600079000770006000008000740000400005000800004400000000900000 +
     0x3300007000800007200000000500002300044000000003 * 2 ^ 240),
    (0x5000a10002a0005700009000a10007900006000100009100004000100000 +
     0x3a00002000900000a0000000060000a200010000400002 * 2 ^ 240),
    (0x4000a00003a0004800009000a10008800007000100008100003000000000 +
     0x3a00003000900000000000000700000200010000300002 * 2 ^ 240),
    (0x5000180001100050000090001a0000a0000600080000aa00000000800000 +
     0x33000010009000023000000006000032000a9000000002 * 2 ^ 240),
    0,
    0,
    (0x43000840000800000000470008300000000400003700003000300000 +
     0x700008000000003800000000000008000078000300000 * 2 ^ 240),
    0,
    (0x10004400084000170000a00047000730000a000400003700004000400000 +
     0x700008000a00003700000000a00007100078000400001 * 2 ^ 240),
    (0x10008800048000130000a00083000370000a000700007300008000800000 +
     0x400004000a00007300000000a00003100034000800001 * 2 ^ 240),
    0]

private theorem fullFive_ready :
    fullFiveFrame.Ready heptad (fourSeven 5) fullFiveWeights := by
  unfold Frame.Ready Line BaseTest CycleTest
  decide +kernel

private theorem fullFive_times : ∀ y, fullFiveFrame.total y = 2047 →
    ∃ j, ∀ i, observed j ⟨fullFiveFrame.times y i, Nat.mod_lt _ (by decide)⟩ = fourSeven 5 i := by
  apply tuple_two
  decide +kernel

private theorem fullFive_limit (sys : Equations heptad (fourSeven 5) t) :
    ∃ x, Numbered t 4 5 x ∧ ∃ j, ∀ i, observed j (x i) = fourSeven 5 i := by
  obtain ⟨x, num, y, eq, total⟩ := Frame.eleven fullFive_ready sys
  obtain ⟨j, hj⟩ := fullFive_times y total
  refine ⟨x, num, j, fun i => ?_⟩
  exact (congrArg (observed j) (Fin.ext (eq i))).trans (hj i)

private def fullTenFrame : Frame 11 2 :=
  ⟨4, 5, ![7, 10],
    ![0x510, 0x7a0, 0x268, 0x248, 0x0, 0x100, 0x494, 0x1, 0x768, 0x574, 0x10]⟩

private def fullTenWeights : Fin 11 → ℕ :=
  ![(0x40001800061000410000a0001a0001500007000200005a0000a000800000 +
     0x3900006000a000083000000007000031000a3000a00001 * 2 ^ 240),
    (0x3000170005100031000000001a0001600008000200006a0000a000700000 +
     0x39000050000000084000000008000040000a3000a00000 * 2 ^ 240),
    (0x40000a40000800002000470008100000000300001700003000000000 +
     0x380000a000200004000000000000000900077000300009 * 2 ^ 240),
    (0xa00004a0000800003000a10008700000000200007100003000000000 +
     0x390000400030000a000000000000000800011000300008 * 2 ^ 240),
    0,
    0,
    (0x400077000870004400007000740004300007000100003400007000700000 +
     0xa00008000700003400000000700004400048000700004 * 2 ^ 240),
    0,
    (0x800034000430008700003000380007700003000100007800004000400000 +
     0xa00004000300007700000000300007800084000400008 * 2 ^ 240),
    (0x300077000770003400008000740004400008000000004400007000700000 +
     0x7000800004400000000800004300047000700003 * 2 ^ 240),
    0]

private theorem fullTen_ready :
    fullTenFrame.Ready heptad (fourSeven 10) fullTenWeights := by
  unfold Frame.Ready Line BaseTest CycleTest
  decide +kernel

private theorem fullTen_times : ∀ y, fullTenFrame.total y = 2047 →
    ∃ j, ∀ i, observed j ⟨fullTenFrame.times y i, Nat.mod_lt _ (by decide)⟩ = fourSeven 10 i := by
  apply tuple_two
  decide +kernel

private theorem fullTen_limit (sys : Equations heptad (fourSeven 10) t) :
    ∃ x, Numbered t 4 5 x ∧ ∃ j, ∀ i, observed j (x i) = fourSeven 10 i := by
  obtain ⟨x, num, y, eq, total⟩ := Frame.eleven fullTen_ready sys
  obtain ⟨j, hj⟩ := fullTen_times y total
  refine ⟨x, num, j, fun i => ?_⟩
  exact (congrArg (observed j) (Fin.ext (eq i))).trans (hj i)

private def pairsZeroFrame : Frame 11 2 :=
  ⟨4, 5, ![7, 10],
    ![0x159, 0x238, 0x2a7, 0x365, 0x0, 0x100, 0x385, 0x1, 0xa51, 0x68, 0x10]⟩

private def pairsZeroWeights : Fin 11 → ℕ :=
  ![(0x500000000a00005300004000200003100006000300001900008000000009 +
     0x280000a000400008000002000600000700003000800007 * 2 ^ 240),
    (0xa0000400090000a400002000300004200001000700002800007000400008 +
     0xa400009000200004700003000100007900007000700009 * 2 ^ 240),
    (0xa0000100090000a700009000400007200001000500002700004000100007 +
     0x4600009000900006a0000400010000a200005000400002 * 2 ^ 240),
    (0xa0000900080000a900004000600009300001000300003500002000900005 +
     0x9800008000400008200006000100002700003000200007 * 2 ^ 240),
    0,
    0,
    (0x400005000800004800006000500008300007000a00003600003000500006 +
     0x110000800060000160000500070000650000a000300005 * 2 ^ 240),
    0,
    (0x3000100000900004000a00009a0000000020000a100002000300001 +
     0x690000100040000980000a000000008700002000200007 * 2 ^ 240),
    (0x500000000a00005400004000300004100006000300001800007000000008 +
     0x280000a000400008000003000600000700003000700007 * 2 ^ 240),
    0]

private theorem pairsZero_ready :
    pairsZeroFrame.Ready heptad (fourPairs 0) pairsZeroWeights := by
  unfold Frame.Ready Line BaseTest CycleTest
  decide +kernel

private theorem pairsZero_times : ∀ y, pairsZeroFrame.total y ≠ 2047 := by
  apply tuple_two
  decide +kernel

private theorem pairsZero_excluded (sys : Equations heptad (fourPairs 0) t) : False := by
  obtain ⟨_, _, y, _, total⟩ := Frame.eleven pairsZero_ready sys
  exact pairsZero_times y total

private def pairsTenFrame : Frame 11 2 :=
  ⟨4, 5, ![7, 9],
    ![0xa99, 0x302, 0x5aa, 0x201, 0x0, 0x100, 0x7aa, 0x1, 0x233, 0x10, 0x308]⟩

private def pairsTenWeights : Fin 11 → ℕ :=
  ![(0x10000600040000190000000020000970000a000900007900002000600009 +
     0x8200004000000002500002000a00005000009000200000 * 2 ^ 240),
    (0x1000a00000900001000900009100000000a00001200002000100002 +
     0x10000a000100001a0000900000000aa0000a00020000a * 2 ^ 240),
    (0x3000800000500000000100005300000000400003a0000600030000a +
     0x4700008000000007800001000000008000004000600000 * 2 ^ 240),
    (0x1000000000a00000000a0000a000000000a00000100001000100001 +
     0x100000000000001a0000a00000000a00000a000100000 * 2 ^ 240),
    0,
    0,
    (0x4000700000400000000000004400000000400004000007000400000 +
     0x4700007000000007700000000000007000004000700000 * 2 ^ 240),
    0,
    (0xa0000500070000a10000000080000140000100020000430000a000500003 +
     0x3900007000000009600008000100006000002000a00000 * 2 ^ 240),
    0,
    (0x200080000060000a000300006300000000500003800005000200008 +
     0x4600008000a00006900003000000009100005000500001 * 2 ^ 240)]

private theorem pairsTen_ready :
    pairsTenFrame.Ready heptad (fourPairs 10) pairsTenWeights := by
  unfold Frame.Ready Line BaseTest CycleTest
  decide +kernel

private theorem pairsTen_times : ∀ y, pairsTenFrame.total y ≠ 2047 := by
  apply tuple_two
  decide +kernel

private theorem pairsTen_excluded (sys : Equations heptad (fourPairs 10) t) : False := by
  obtain ⟨_, _, y, _, total⟩ := Frame.eleven pairsTen_ready sys
  exact pairsTen_times y total

private def pairsFifteenFrame : Frame 11 2 :=
  ⟨4, 5, ![7, 10],
    ![0x239, 0x833, 0x982, 0x588, 0x0, 0x100, 0x10a, 0x1, 0x397, 0x414, 0x10]⟩

private def pairsFifteenWeights : Fin 11 → ℕ :=
  ![(0x700080000a00007000006000230008100004000000001900003000000009 +
     0xa00003a000600003000002000480000500008000000005 * 2 ^ 240),
    (0x10008000040000100000600083000870000a000500007300003000000003 +
     0xa600034000600009000008000a80000500002000000005 * 2 ^ 240),
    (0x300020000100003000004000990002a0000800000000a200009000000002 +
     0x1000091000400009000009000820000700002000000007 * 2 ^ 240),
    (0x900030000700009a00004000380002400002000500004800009000000008 +
     0x1600087000400003000003000230000700008000100007 * 2 ^ 240),
    0,
    0,
    (0xa0000000000000a00000a000000000000001000000000000000000000000 +
     0xa00000000000000100000100000000000001 * 2 ^ 240),
    0,
    (0x900020000600009000004000490002500002000600005700009000000007 +
     0x1500096000400003000004000220000700008000000007 * 2 ^ 240),
    (0x5000a000050000510000a000710000600006000600006400000000000004 +
     0x500015000a000060000070006a0000100005000a00001 * 2 ^ 240),
    0]

private theorem pairsFifteen_ready :
    pairsFifteenFrame.Ready heptad (fourPairs 15) pairsFifteenWeights := by
  unfold Frame.Ready Line BaseTest CycleTest
  decide +kernel

private theorem pairsFifteen_times : ∀ y, pairsFifteenFrame.total y ≠ 2047 := by
  apply tuple_two
  decide +kernel

private theorem pairsFifteen_excluded (sys : Equations heptad (fourPairs 15) t) : False := by
  obtain ⟨_, _, y, _, total⟩ := Frame.eleven pairsFifteen_ready sys
  exact pairsFifteen_times y total

theorem observed_times {W : Fin 11 → ℕ} (sys : Equations heptad W t) (live : Survives W) :
    ∃ x, Numbered t 4 5 x ∧ ∃ j, ∀ i, observed j (x i) = W i := by
  rcases live with rfl | rfl | rfl | rfl | rfl | rfl
  · exact fullZero_limit sys
  · exact fullFive_limit sys
  · exact fullTen_limit sys
  · exact (pairsZero_excluded sys).elim
  · exact (pairsTen_excluded sys).elim
  exact (pairsFifteen_excluded sys).elim

end ConductorDescent.SmallNorm.Time.Eleven
