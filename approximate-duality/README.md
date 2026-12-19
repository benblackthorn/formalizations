# Approximate Duality from the Entropy of Linear Combinations

Benedek Blackthorn, Independent researcher. Responsible maintainer: Benedek Blackthorn.

This project formalizes [version 1.0.0 of the paper](https://doi.org/10.5281/zenodo.25267421). The [original source](https://github.com/benblackthorn/formalizations/tree/9a6cc2757fb2b50a89d3204f64e95f2e9ec7679d) matches the published supplement. The supplement uses Lean and Mathlib 4.37.0. This checkout uses 4.37.1 for both. [The Mathlib update](https://github.com/leanprover-community/mathlib4/compare/b19a33db3379b26e9dd8e640ee93c4f0548fca0a...58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) changes only its `lean-toolchain` file. The Lean definitions, statements and proofs are unchanged. This checkout adds documentation to the Challenge, expands the guide and metadata, and retains the original MIT grant alongside Apache-2.0.

The declaration names below omit the prefix `ApproximateDuality.`.

## What the theorems say

All logarithms are base two. A loss of $L$ bits on a side of a rectangle means that the side has probability at least $2^{-L}$ under its own input law. The constants $C$ are absolute and may differ between results.

### Constant rectangles and matching vectors

**Theorem 1.1** (`binary_holds`). Let $X,Y$ be independent vectors in $\mathbb F_2^n$, with $n\ge 1$ and $0\le h\le n$. If $|\mathbb E(-1)^{X\cdot Y}|\ge 2^{-h}$, there are affine subspaces $A,B$ on whose product the dot product is constant. Each side loses at most $C\sqrt{nh}$ bits. The input laws can be nonuniform.

For uniform inputs on sets this gives [Ben-Sasson and Ron-Zewi’s Conjecture 1.1](https://eccc.weizmann.ac.il/report/2010/144/revision/1/download/). Section 1 of the paper compares the loss with $O((n^A h)^{1/(A+1)})$ for an absolute $A\ge 1$ in Doron and Goodman, *Low-error extractors*, Theorem 1.3. The Bernoulli example shows that the $\sqrt{nh}$ order is sharp for probability laws. The uniform layer example gives sharpness for sets at constant bias.

**Theorem 1.2** (`duality_holds`). Let $G$ be a finite abelian group with $qG=0$ for an integer $q\ge 2$, and set $n=\log |G|$. Pair $G$ with its dual by a perfect character pairing $e$. For independent inputs $X,Y$ on the two sides, assume $0\le h\le n$ and

$$
\big|\mathbb E[f(X)g(Y)e(X,Y)]\big|\ge 2^{-h}.
$$

The complex weights have modulus at most one. **When $h\lt 1$, both weights must be identically one.** There are cosets on whose product $e$ itself is constant, each losing at most $q^C\sqrt{nh}$ bits. The one-bit example in `Noise.weights_verified` explains the restriction on the weights.

**Theorem 1.3** (`matching_holds`). For $m\ge 2$ and $d\ge 1$, suppose $u_i,v_i\in(\mathbb Z/m\mathbb Z)^d$ for $1\le i\le N$. If $u_i\cdot v_j=0$ modulo $m$ exactly when $i=j$, then $N\le 2^{m^C\sqrt d}$. There is no restriction on which nonzero residues occur.

### Sums and compression

Write $H$ for Shannon entropy. Collision entropy $H_2(X)=-\log\Pr[X=X']$ measures how often two independent copies coincide. Min-entropy $H_\infty(X)=-\log\max_x\Pr[X=x]$ measures the largest atom. As in Theorem 1.2, $G$ is finite abelian and $qG=0$ with $q\ge 2$.

Let $X_1,\ldots,X_k$ be independent $G$-valued variables, $k\ge 1$, and put $S=\sum_i X_i$. For a subgroup $B$, write $\pi_B$ for projection onto $G/B$ and $\ell(B)=\log |B|$. For real $s\ge 1$, define

$$
M_s=\min_{B\le G}\left(\ell(B)+s\sum_{i=1}^k H_2(\pi_B X_i)\right).
$$

This counts the size of one common subgroup in bits and charges separately for the uncertainty left by each summand modulo that subgroup.

**Theorem 1.4** (`mixing_holds`, `growth_holds`). The collision entropy of the sum satisfies

$$
H_2(S)\le M_1\le Cq^4 H_2(S).
$$

In particular, suppose a law retains at least $b$ bits of collision entropy modulo every subgroup of log size at most $D$, where $b,D\gt 0$. The sum of $t\ge 1$ independent draws then has at least $\min(D,tb)/(Cq^4)$ bits of collision entropy.

**Theorem 1.5** (`repetition_holds`). Let $S_t$ be the sum of $t\ge 1$ independent copies of the whole sum $S$. For every $s\ge 1$,

$$
\left(1-C\cdot 2^{-t/(q^C s)}\right)M_s
\le H_\infty(S_t)\le H_2(S_t)\le M_t.
$$

Thus the bound on the largest point probability improves exponentially in $t/(q^C s)$ at each fixed scale $s$.

**Theorem 2.1** (`compression_holds`). Now the coordinates of $Z=(Z_1,\ldots,Z_t)$ may have arbitrary dependence. For $t\ge 1$, let $h$ be the average of $H(\sum_i a_i Z_i)$ over coefficient vectors $a$ uniform modulo $q$. Each entropy is computed with $a$ fixed. For $0\lt\eta\le 1$, one can choose a subgroup $B=B(Z)$ deterministically so that

$$
\mathbb E[\ell(B)]\le (1+\eta)h,\qquad
H(B,\pi_B Z_1,\ldots,\pi_B Z_t)\le Cq^3 h/\eta.
$$

The second bound includes the cost of recording which subgroup was chosen. In the step `Tuple.revealClaim_verified`, two coefficient vectors specify two linear forms. The proof conditions the law of the tuple on the **two observed values** of those forms and then averages over the choices of coefficients.

### Rank under agreement with additive offsets

**Theorem 7.1** (`integerLift_holds`). Let $M$ be a finite integer matrix and draw the row $I$ and column $J$ independently. Assume both of the following.

1. For some $u\gt 0$ and **every** pair of complex weights $f,g$ of modulus at most one, the weighted parity correlation satisfies $|\mathbb E[f(I)g(J)(-1)^{M_{IJ}}]|\le 2^{-u}$.
2. For some integer row and column offsets $a_i,b_j$ and $0\lt\rho\le 1$, the agreement set has product mass $\Pr[M_{IJ}=a_I+b_J]\ge\rho$.

Then the rank of $M$ over $\mathbb Q$ is at least $c_\rho u^2$, where $c_\rho\gt 0$ depends only on $\rho$. The agreement is equality of integers.

For uniform independent binary vectors, any integer lift of the binary inner product has $M_{xy}\equiv x\cdot y\pmod 2$. The Walsh estimate gives the first condition with $u=n/2$ for $n\ge1$. With the second condition, the rank is therefore $\Omega_\rho(n^2)$ (`Return.walsh_verified`). Without it, the ordinary integer dot product has rank $n$, the minimum among all such lifts (`Rank.parityRank_verified`).

### Conditioning and subgroups in the proof

In the compression argument, $T_v=\sum_i v_i Z_i$ for a fixed coefficient vector $v$. The parameter $j$ averages $I(T_z;T_w)$ over uniform independent choices of $z,w$, and $j'$ averages $I(T_z;T_w\mid T_v)$ over $v,z,w$. In `Tuple.commonClaim_verified`, for each $v,z$ and observed value $s=T_v$, the law of $T_z$ given $T_v=s$ supplies a subgroup $B(v,z,s)$. The average over the test forms $T_w$ uses that same subgroup. The subgroup may vary with the observation.

For the return argument take independent $X_i$ and an independent copy of the list. Form $D_i=X_i-X'_i$ and condition on $\sum_i D_i=0$. This event has probability $2^{-d}$ for $d=H_2(\sum_i X_i)$. The record in `Return.rect_verified` consists of $B(D)$ and the cosets of the **differences**. At a fixed subgroup $B$, the cost uses the **original inputs** through $\sum_i H_2(\pi_B X_i)$. Only then do we average the cost over the conditioned tuple.

In Section 4, $d_r=H_2(S_r)$ refers to the original lists before differencing. Split $4a$ lists of differences into blocks of $2a,a,a$ lists and condition on a zero total. Write $S$ for the first block sum. Conditional entropies and conditional difference growth are averages over the law of $S$ under this conditioning. For example, $H(T\mid S)=\sum_s\Pr[S=s]H(T\mid S=s)$.

## Proof coverage

Lean proves all 58 statements in the [alignment](formalization.yaml). They include the seven theorems, their supporting results and the cited estimate (2.1). The proof of tuple compression uses `marton_holds` for (2.1). The compared statement asserts existence of a constant. In [ADMarton.lean](ADMarton.lean), the proof supplies the witness 128 via `marton_128`, using the Polynomial Freiman–Ruzsa (PFR) project. The only permitted logical axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Build and inspect

Use Elan, Git and a network connection for the first build. In this directory run

```sh
lean --version
lake exe cache get
lake --no-cache --wfail build
lake --no-cache build Challenge
```

Use Lean 4.37.1 and Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Lake builds the required PFR modules from [commit `f494b1178185ae80757f60a08276e1b2fbdbc66f`](https://github.com/teorth/pfr/tree/f494b1178185ae80757f60a08276e1b2fbdbc66f) with this project’s Lean and Mathlib versions. Keep the revisions in [the manifest](lake-manifest.json). The default targets compile the proofs with warnings treated as errors. The separate Challenge target gives an expected placeholder warning for each of its 58 statements. No proof module imports it.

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

[Challenge.lean](Challenge.lean) restates the definitions and propositions independently of the solution, importing only Mathlib. [comparator.json](comparator.json) selects all 58 declarations for Lean Comparator. A matching statement alone does not establish its interpretation in the paper. Read the definitions and [alignment](formalization.yaml) together. Each compared declaration in the Challenge has a short account of what it proves and where to find it in the paper.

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

## Proof development and review

Codex and Claude Code generated Lean proofs. Separate AI readers compared the article and the formal statements. The [metadata](formalization.yaml) describes their roles and the scope of the comparison. No human proof verification is claimed.

## Licence

This project uses the [Apache License 2.0](LICENSE). You may also use these sources under the [MIT License](LICENSE-MIT). Lake fetches PFR separately under the [Apache License 2.0](https://github.com/teorth/pfr/blob/f494b1178185ae80757f60a08276e1b2fbdbc66f/LICENSE).
