# Approximate Duality from the Entropy of Linear Combinations

Benedek Blackthorn, Independent researcher. Responsible maintainer: Benedek Blackthorn.

The project formalizes the entropy estimates, the binary and character rectangle theorems, and their applications to matching vectors and integer lifts. The theorem names below are in the namespace `ApproximateDuality`.

| In the paper | In Lean |
| --- | --- |
| Theorem 1.1, binary inputs | `binary_holds` |
| Theorem 1.2, weighted characters | `duality_holds` |
| Theorem 1.3, matching vectors | `matching_holds` |
| Theorem 1.4, mixing and growth | `mixing_holds`, `growth_holds` |
| Theorem 1.5, repetitions | `repetition_holds` |
| Theorem 2.1, tuple compression | `compression_holds` |
| Theorem 7.1, integer lifts | `integerLift_holds` |

Lean proves all 58 statements in the [alignment](formalization.yaml). They include the seven theorems, their supporting results and the cited estimate (2.1). The proof of tuple compression uses `marton_holds` for (2.1). Its proof takes the explicit constant 128 from `marton_128`, which uses the Polynomial Freiman–Ruzsa (PFR) project. The only permitted logical axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Build and inspect

Use Elan, Git and a network connection for the first build. In this directory run

```sh
lean --version
lake exe cache get
lake --no-cache --wfail build
lake --no-cache build Challenge
```

Use Lean 4.37.0 and the Mathlib commit `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. Lake builds the required PFR modules from [commit `f494b1178185ae80757f60a08276e1b2fbdbc66f`](https://github.com/teorth/pfr/tree/f494b1178185ae80757f60a08276e1b2fbdbc66f) with this project’s Lean and Mathlib versions. Keep the revisions in [the manifest](lake-manifest.json). The default targets compile the proofs with warnings treated as errors. The separate Challenge target gives an expected placeholder warning for each of its 58 statements. No proof module imports it.

## The entropy bound in Section 2

In [Theorem 1.3 of Gowers, Green, Manners and Tao](https://arxiv.org/abs/2404.02244v2), the distance uses a sum as in their equation (1.1). To obtain (2.1), take $X$ of law $P$ and an independent copy $X'$, then apply the theorem to the laws of $X$ and $-X'$. In the PFR project, organized by Yaël Dillies and Terence Tao, [`dist_of_X_U_H_le`](https://github.com/teorth/pfr/blob/f494b1178185ae80757f60a08276e1b2fbdbc66f/PFR/TorsionEndgame.lean#L717-L726) uses the difference $X-X'$ directly.

[ADMarton.lean](ADMarton.lean) imports `PFR.TorsionEndgame`. It represents a finite law by a discrete probability measure. Dividing PFR’s entropies by $\ln 2$ gives bits.

For two independent draws of law $P$, the entropic Ruzsa distance in bits is $\Delta(P)=H(X-X')-H(X)$. PFR supplies a subgroup $V$ for which the distance $d$ from $P$ to the uniform law on $V$ satisfies $d\le 64q^3\Delta(P)$. The [projection and entropy bounds](https://github.com/teorth/pfr/blob/f494b1178185ae80757f60a08276e1b2fbdbc66f/PFR/ForMathlib/Entropy/RuzsaDist.lean#L260-L300) give $H(q_V X)\le 2d$ and $|H(X)-\ell(V)|\le 2d$, where $\ell(V)=\log_2|V|$. Thus `marton_holds` proves `marton`, the two inequalities in (2.1), with $K=128$ in $A=Kq^3$.

## Reading the project

Start with [ApproximateDuality.lean](ApproximateDuality.lean) for the vocabulary and statements. The eight groups of supporting results each have a proof file ending in `Proofs.lean` and an input file ending in `Examples.lean`.

* [ADTuple.lean](ADTuple.lean) constructs the whole path of subgroup choices. [ADReturn.lean](ADReturn.lean) conditions independent differences on their sum. [ADScale.lean](ADScale.lean) and [ADSigned.lean](ADSigned.lean) treat repeated sums.
* [ADDuality.lean](ADDuality.lean) finishes the character estimate. [ADMatching.lean](ADMatching.lean) and [ADLift.lean](ADLift.lean) give the applications. [ADTensor.lean](ADTensor.lean) removes the finite error in the min-entropy bound.
* [ADResults.lean](ADResults.lean) assembles the main consequences. [ADExamples.lean](ADExamples.lean) gives inputs for these theorems. In `Examples.binary_example`, two independent fair bits have product zero on three of the four equally likely pairs. Their bias is $(3-1)/4=1/2$, exactly the threshold in Theorem 1.1 for $n=h=1$. The example `Examples.binary_applied` then uses `binary_holds` on these inputs to obtain the affine rectangle. Look for names ending in `_applied` to see how the examples use the constants supplied by the theorems.
* [ADReplay.lean](ADReplay.lean) imports the complete solution. For each result the [component map](component-map.json) lists the statement, a proof used in the argument and the declaration with that exact statement.

## Comparing statements

[Challenge.lean](Challenge.lean) restates the definitions and propositions independently of the solution, importing only Mathlib. [comparator.json](comparator.json) selects all 58 declarations for Lean Comparator. A matching statement alone does not establish its interpretation in the paper. Read the definitions and [alignment](formalization.yaml) together. No Palomar registration is claimed here.

## Supporting calculations

The following declarations let a reader check individual steps and the examples separately. Names omit the leading `ApproximateDuality.`.

| Passage | Additional declarations and their use |
| --- | --- |
| Section 1 | `weights_restriction_needed` rules out dropping the weight restriction. `exists_bit_law` constructs the one-bit law. |
| Sections 1 and 6 | `exists_nonempty_matching` and `matching_moving_witness` check that both ranges admit examples. `matching_moving_atTop` gives the limit along a sequence of moduli. |
| Section 2 | `ent_sub_add_le_ent_pair_add` allows arbitrary independent common noise. `Tuple.depth_bound` gives decay at every depth of the finite tree in `Tuple.History`. |
| Sections 3 and 4 | `binary_of_compression` gives the shortcut, `independent_addition` writes the entropy inequality on a product space, `Tuple.collision_top` gives the cost at the full subgroup, and `signed_holds` handles every choice of signs. `Dependent.return_last_two_dependent` gives the dependent pair of sums after a return. |
| Section 5 | `perfect.card_quot_eq` equates the quotient orders. `coarse_loss_le` handles the larger phase loss. `binary_sharp_exists` constructs the Bernoulli laws. `logSize_add_logSize_le_of_constant` and `cosetMass_bernoulli_le` give the dimension and mass bounds. |
| Section 8 | `cost_piLaw_pi` evaluates a product subgroup before the minimum is taken over arbitrary subgroups. |

## Licence

The files here use the [MIT licence](LICENSE). Lake fetches PFR separately under the [Apache License 2.0](https://github.com/teorth/pfr/blob/f494b1178185ae80757f60a08276e1b2fbdbc66f/LICENSE).
