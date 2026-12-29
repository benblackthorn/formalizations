# Finite reciprocal Fourier fibres and the cyclic 14- and 22-root schemes

Benedek Blackthorn, Independent researcher ([ORCID](https://orcid.org/0009-0004-3906-2919))

## Lean project

RF stands for reciprocal Fourier. T21, T31, T41 and T51 refer to Theorems 2.1, 3.1, 4.1 and 5.1. The modules starting with `RFT21` and `RFT31` concern the reciprocal equations and the input lists. The `RFT41` modules give the circuit argument. The `RFT51` and `Cyc22` modules cover the two scheme lengths, the boundary construction and the calculations at 22.

The entry module [`RFArticlePositive`](RFArticlePositive.lean) imports the results. The [component map](rf-component-map.json) gives the full scope of each result and its proof declaration. The table pairs each statement with the declaration used to compare it with the proof.

| Article | Statement | Proof of the displayed statement |
| --- | --- | --- |
| Theorem 2.1 | `Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.claim` | `Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Native.full_face_conforms` |
| Theorem 3.1, input lists and circles | `Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered.PrintedCompactFullClauses` | `Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered.printed_compact_full_exact_conformance` |
| Theorem 3.1, all ternary inputs and full reciprocal fibres for both shores in all 49 named classes | `Legendre.Kary.Signed.Laurent.FourierNewton.MateRange.conclusion` | `Legendre.Kary.Signed.Laurent.FourierNewton.MateRange.fixed_row_range` |
| Theorem 4.1 | `Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary.ordinaryClaim` | `Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary.ordinary_conformance` |
| Theorem 5.1 | `RF.CyclicRootRoles.T51.PrintedFull` | `RF.CyclicRootRoles.T51.native_full_cyclic_conformance` |
| Distinct solutions after Theorem 5.1 | `RF.CyclicRootRoles.T51.DistinctAt14` | `RF.CyclicRootRoles.T51.distinct_at_14` |

The Lake library `ProtectedOwners` contains the component modules. The prefix `RFProtected_` marks shared definitions and lemmas on Fourier matrices, ranks and arrangements. The `Cyc22L198` files give the order-22 arrangement and boundary argument. The `Cyc22SquareTideZone` files with `Draft` in their names are tables of finite cases and proofs for those tables.

## Reading the length proofs

At 14, `cyclicRows14_length` in [RFT41C14LiteralPositive](RFT41C14LiteralPositive.lean) computes the dimension of the coordinate algebra. The number of distinct complex solutions is a different quantity. In [RFT51ScalingWitness](RFT51ScalingWitness.lean), `scaling_instance` uses finite dimensionality to obtain a complete finite list of distinct solutions. Multiplication by the fourteenth roots of unity partitions the list into orbits of size 14. This rules out 8,464,307 as the distinct count without determining that count.

At 22, [Cyc22LengthTerms](Cyc22LengthTerms.lean) defines the two counts separately. The negative of `labelledEuler` sums over all pairs of subsets of the coordinate and frequency labels and equals 495,308,262,856. A pair `(A, V)` belongs to `roster` when both sets have size 11, the restricted Fourier matrix has rank 10, and two vectors with supports `A` and `V` have Fourier supports the complements of `V` and `A`, respectively.

[Cyc22PhysicalCoverage](Cyc22PhysicalCoverage.lean) identifies those pairs with the boundary labels by taking the coordinate set to be `A` and the frequency set to be the complement of `−V`. It gives 3,968,800 pairs. [RFT51NativePrintedConformance](RFT51NativePrintedConformance.lean) uses both counts at one primitive root. [RFT51JointFromPayments](RFT51JointFromPayments.lean) applies the radial test to the whole list. The archived program's individual rank subtotals and modular residues are separate checks.

## Build

Use Lean 4.37.1 and the Mathlib commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` recorded in [the lock file](lake-manifest.json). From this directory, in a separate working copy, run

```sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake --no-cache --keep-toolchain build RFArticlePositive
```

Use a machine with enough memory for Mathlib. Limit concurrent processes at the operating-system level. A successful build produces the object files for the requested target. The separate kernel checks permit only `propext`, `Quot.sound` and `Classical.choice`. Building with Lake alone gives no independent kernel verdict or registry comparison.

## Licence

Benedek Blackthorn offers this Lean project under the MIT licence or the Apache License, Version 2.0. Its dependencies retain their own terms.
