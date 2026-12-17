# Sharp Entropy Bounds for Polynomial Sumset Extractors

Benedek Blackthorn, Independent researcher. Benedek Blackthorn maintains the Lean project.

## The extraction problem

Can one polynomial of low degree extract a bit from the sum of **every** pair of independent sources, even when their laws are chosen after the polynomial? For each fixed degree bound $D\ge 3$ and each fixed error in $(0,1/2)$, a random polynomial succeeds with probability tending to one when the sources each have min-entropy at least $C_{D,\varepsilon} n^{1/(D-1)}$. A constant affine restriction gives the obstruction at the same order. The Lean project proves the sufficient estimates. The obstruction for every polynomial is a cited result of Cohen and Tal.

This directory contains the proof and a separate statement file for [version 1.0.0 of the article](https://doi.org/10.5281/zenodo.25338279). The [alignment](formalization.yaml) gives the printed location and mathematical content of each of the 63 declarations in [the comparison](comparator.json). Forty-five statements cover the 26 numbered results. Eighteen give further consequences and intermediate estimates. The names below omit `PolynomialSums.`. Each name is a theorem, including those whose proof applies a more general lemma.

### Conventions

Write $V_n=\mathbb F_2^n$ and $d=D-1$. A uniform polynomial has independent fair coefficients on **all** squarefree monomials of degree at most $D$, including the constant. A random output tuple has independent polynomials. Parameters measuring dimension, entropy in bits, output length and probability exponents are natural numbers. The exponent zero gives a trivial failure bound. A source has min-entropy at least $k$ if every atom has mass at most $2^{-k}$. The two sources $X,Y$ are independent. Constants in fixed-degree estimates can depend on $D$. The hypotheses state any other dependence.

For a predicate on a finite space, `Rare P t` means that the number of outcomes satisfying $P$, multiplied by $2^t$, is at most the size of the space. Thus the concluding predicate of a probability upper bound describes **failure**. The integer form of a bound with exponent $\lfloor z/C\rfloor$ can equivalently require failure at most $2^{-t}$ for every $t$ with $Ct\le z$ and positive integral $C$.

### Extraction and corrections

For a bit table $H(x,y)$, weighted bias is the absolute value of the average of $u(X)v(Y)(-1)^{H(X,Y)}$ for independent inputs and complex weights of modulus at most one. A bound on weighted bias holds for all the stated inputs and weights. With $v=1$ one can choose $u$ to match the sign of each conditional bias given $X$. This gives twice the total variation distance between $(X,H(X,Y))$ and $(X,U_1)$, where $U_m$ is an independent uniform word of length $m$.

* **Theorem 1.1.** In `grid_extraction` choose $4\le J\le D$, $1\le k\le n$ and integers $b,w,\sigma\ge1$. The constant $C$ is absolute. The hypotheses are $CJw\le k$, $2^{6b}\sigma n\le w^{J-1}$, $2^{2b}\sigma\le w^{\lfloor(J-2)/2\rfloor}$ and $2^{2b}t\le w^J$. Fix a mask $g(x,y)$ before sampling. With failure at most $2^{-t}$ the weighted bias of $f(X+Y)+g(X,Y)$ is at most $2^{-b}$ even after adding a bilinear form and any table of binary rank at most $\rho=2\sigma k$. Both corrections can depend on the sample. In [PolynomialSums.lean](PolynomialSums.lean) the parameter `s` is $\sigma$. A table of rank at most $\rho$ can be written as $A(x)\cdot B(y)$ with $\rho$ coordinates by expressing each row in a row basis and padding with zeros.
* The same event bounds agreement of $f(x+y)+g(x,y)$ with the sum of the corrections on every rectangle with at least $2^k$ rows and $2^k$ columns. A factorization on the rectangle extends by zero outside its two sides. With $a$ agreements in $N$ cells, `GridAgreement` gives $2^{b+1}a\le(2^b+1)N$.
* In `grid_output` replace $t$ by $m+t$ in the hypotheses. The bias and agreement bounds hold for all nonzero parities of $m$ outputs and the corresponding parity of a fixed vector mask. The corrected output $Z$ can also include arbitrary row and column functions. Each nonzero parity of the vector rank correction must have rank at most $\rho$. The factors may vary from parity to parity. Bounds on individual coordinates alone need not give this. With either source revealed, the joint distance from that source paired with $U_m$ is at most $(2^m-1)2^{-b-1}$. The statement includes $m=0$ and can give a trivial estimate for large $m$.
* **Theorem 5.1.** For a cubic, `cubic_bias` assumes the sum table does not split at level $\ell$ in the [sense defined below](#from-monochromatic-sumsets-to-gradient-hits). At $\ell\ge1$, $\ell+h\le k\le n$, $b\ge1$ and $Cnb\le(k-h-\ell)^2$, the weighted bias is strictly below $2^{-b}$ even after adding any table of rank at most $2h$ and any bilinear form. The absolute constant $C$ can be increased as needed. For all $k,n$ and every affine map $T$ from $k$ to $n$ bits, `cubic_ceiling` expresses $f(T(x+y))$ as a table of rank at most $2k$ plus separate functions. For $k\le n$, take both inputs uniform on the same $k$-dimensional linear subspace. Extend the rank factors by zero outside it. The rank term cancels all mixed terms there, and separate signs give weighted bias one.
* **Corollaries 5.2 and 5.3.** For $m$ outputs, `strong_cubic_output` applies the criterion to every nonzero parity with the same parameters. It gives the preceding joint error bound for rank at most $2h$ per nonzero parity, bilinear forms and separate corrections. For random cubics, `cubic_extraction` needs $0\le h<k\le n$, $b\ge1$, $Cnb\le (k-h)^2$ and $C(m+t)\le (k-h)^3$. It gives both conclusions with failure at most $2^{-t}$. These cubic statements do not include an arbitrary fixed mask.

The grid proof interpolates the value at each indexed sum. Polynomials of degree at most $J-2$ in the projected coordinates select a pair of fibers. Within the pair, two further linear factors select the row and the column. The cubic proof takes a different route. Every mixed monomial of a cubic has degree one on at least one side. This gives a character pairing in dimension $2n$. After appending the two rank factors the dimension is at most $4n$. On the rectangle from duality, fix the first $h$ coordinates of one factor and the last $h$ of the other. The correction becomes a sum of separate functions. [PSCubicProofs.lean](PSCubicProofs.lean) takes the weighted duality estimate as a premise. [PSResults.lean](PSResults.lean) supplies `ApproximateDuality.duality_holds` from the [pinned proof](https://github.com/benblackthorn/formalizations/tree/9a6cc2757fb2b50a89d3204f64e95f2e9ec7679d) of [Theorem 1.2 of Approximate Duality](https://doi.org/10.5281/zenodo.25267421). The selected theorem has no additional premise. The proof dependency includes the [PFR project](https://github.com/teorth/pfr) through approximate duality.

### An explicit cubic

Use a linear identification of the binary cube with a field of order $2^n$. In [PolynomialSums.lean](PolynomialSums.lean) the equivalence is called $e$. For deterministic evaluation one can use a power basis as in the article. The statements allow any such identification and do not count the operations used to construct the field.

* **Theorem 5.4.** Take any nonzero binary linear form $T$ on the field. At $n+5\le2\ell\le2n$, `seventh_power` gives a cubic representing $T(x^7)$ and rules out splitting after a correction of rank below $2\ell$. For $\ell\le k\le n$, $b\ge1$ and $Cnb\le(k-\ell)^2$, the weighted bias is below $2^{-b}$ even with a further bilinear correction. The character bound on the graph of the quadratic part gives the dimension estimate. Approximate duality gives the bias estimate.
* **Proposition 5.5.** At $\ell=\lfloor n/2\rfloor+2$, `seventh_boundary` gives a correction of rank at most $2\ell-2$ that permits splitting. For $n\ge7$ it works for each nonzero component, with a correction that can depend on the component. For every positive multiple of four it also gives a component invariant under squaring, including at $n=4$. [PSSeventhParity.lean](PSSeventhParity.lean) uses parity in at least seven variables to find a second common zero of two cubics that vanish at the origin. [PSSeventhLift.lean](PSSeventhLift.lean) uses it to choose a direction whose derivative is affine on an $\ell$-space containing that direction.
* **Corollary 5.6.** For a surjective binary linear map to $m$ bits, `seventh_output` gives error at most $(2^m-1)2^{-b-1}$ with either summand revealed under the entropy hypotheses of Theorem 5.4(2). Each nonzero parity of the correction must have rank less than $2\ell$. Bilinear and separate terms are allowed in addition.
* **Theorem 5.7.** In `seventh_collision` the collision probabilities $c,d$ are the sums of squared point masses of the first and second sources. At binary rank $R$, with a further bilinear correction, the squared weighted bias is at most $\sqrt{17\cdot 2^{n+R}cd^2}+\sqrt{2^{\lfloor n/2\rfloor+2}c}$. If both sources have min-entropy at least $k$, $R\le k$ and $2k\ge n+24$, both joint distances for one bit are strictly below $1/10$. This proof uses two independent copies of the second source and the character bound. It does not require approximate duality.
* **Proposition 5.8.** In positive even dimension `seventh_half` gives a half-dimensional subspace on whose sums the uncorrected component vanishes. The subspace can depend on the component.

The [seven applications](PSSeventhExamples.lean) of these five results include a two-bit projection with two extra bits from the first input and the one-bit bound at $R=k=n=24$.

### Choosing the parameters

* For $0\le k\le n$, the maximum over laws and weights exists by `bias_attained`. The proof uses compactness of capped probability simplices and closed unit disks. In `bias_revealed` one pair of weights gives at least twice the larger of the two joint distances for a bit.
* In `grid_rate` take $w=\lfloor k/(CJ)\rfloor$ and assume $w^{J-1}\ge 2^{6b}n$. Choose the largest admissible $\sigma$ and $t$ in Theorem 1.1 by rounding each upper bound down. Then $\sigma\ge1$ and $t\ge n$. This gives simultaneous estimates at all ranks up to $2\sigma k$. The example in [PSRateExamples.lean](PSRateExamples.lean) makes the two bounds on $\sigma$ equal for a quartic. The separate calculation `grid_price` bounds the cost of recording a square grid, its two sign lists and its corrections by $2^{-2b-6}T^2$ bits when $T\ge 2^{2b+8}(n+\rho+1)$. At a single point, `gradient_uniform` counts the polynomials with a specified gradient for every $D\ge1$.
* For $0\le h<k\le n$ put $K=k-h$. In `cubic_rate` take $K^2\ge 2Cn$, $b=\lfloor K^2/(Cn)\rfloor$, $t=\lfloor K^3/C\rfloor$ and $1\le m\le b/2$. Outside a set of probability at most $2^{-t}$, the joint distance is at most $2^{-m-1}$ with either source revealed. For one bit, `cubic_bit_rate` also gives the rectangle and sign estimates, with the weighted and rectangle tests simultaneous through rank $2h$. For every cubic and $0\le k\le n$, `cubic_saturation` gives a law of min-entropy at least $k$ and a correction of rank at most $2k$ attaining weighted bias one on independent copies of the law. The proof takes the uniform law on the first $k$ coordinates with the remaining bits zero.

### Two comparisons

In `grid_transfer` let a finite mixture of cell laws be within $\delta/2$ in total variation of the target law. The mean of any real test bounded in absolute value by one changes by at most $\delta$. If its target mean exceeds $2\delta$, some member of the mixture has mean above $\delta$. For Section 1 use $\delta=2^{-b-1}$. The Lean statement uses the sum of absolute mass discrepancies and allows arbitrary real arrays for the masses. Only the mixture weights must be nonnegative and sum to one. The sampling estimate itself comes from equations (14) and (15) of Alrabiah et al.

In `bilinear_rank` adding a bilinear form on $n$-bit inputs to a table of binary rank at most $r$ gives rank at most $r+n$. Append the $n$ coefficients to one factor and the other input to the other factor. Section 5 uses this to compare the rank allowances. The comparison uses Li's bound on explicit trace polynomials.

### From monochromatic sumsets to gradient hits

A $(k,r)$-pair consists of subsets $A,B$ of $V_n$, each of cardinality at least $2^k$, whose sumset has affine dimension at least $r$. A table **splits** on the pair if it agrees on the rectangle with a bilinear form plus a row function and a column function. They can all depend on the table. Splitting at level $k$ means splitting on some $(k,k)$-pair. A polynomial constant on $A+B$ gives such a splitting with zero bilinear form.

* **Theorem 1.2.** At $1\le k\le r\le n$ and $k^d\ge Cn$, `span_tail` bounds the probability of any such splitting for $f(x+y)+g(x,y)$ by $2^{-\lfloor crk^d\rfloor}$ for each fixed $g$. Even without a mask, the probability of a constant sumset on such a pair is at least $2^{-Crk^d}$ for the full range $1\le k\le r\le n$ by `span_lower`. At $r=k$ these give `rectangle_tail` and `flat_witness`. Under the upper bound's hypotheses, `localization` conditions on the existence of a monochromatic witness at level $k$. With conditional failure at most $2^{-\lfloor ck^D\rfloor}$ **every** such witness has dimension at most $Ck$.
* **Corollary 1.3.** With the same upper bound hypotheses, `span_parity_tail` allows $m$ outputs and a fixed vector mask. The probability that some nonzero parity splits is at most $2^{m-\lfloor crk^d\rfloor}$. Without a mask, if no parity except zero splits, `span_parity_ceiling` bounds $m$ by $N_{3,D}(k)+(r-k)N_{2,d}(k)$, where $N_{i,j}(k)=\sum_{\ell=i}^j\binom{k}{\ell}$ counts the squarefree monomials on $k$ variables of degrees $i$ through $j$. This deterministic bound includes $0\le k\le r\le n$. The cases $r=k$ are `parity_tail` and `parity_ceiling`.
* **Theorem 2.1.** The gradient uses the coordinate differences of the multilinear representative. For any prescribed map on $V_a$, `gradient_tail` bounds the probability of at least $2^k$ agreements by $2^{-\lfloor cak^d\rfloor}$ when $1\le k\le a$ and $k^d\ge Ca$. The zero map gives at least $2^{-Cak^d}$ for every $1\le k\le a$ by `gradient_lower`. The reduction to these hits takes differences between columns of a split table.
* **Corollary 2.2.** Now consider an affine $n$-flat in $V_n\times V_n$ whose projection on the input has dimension at least $r$. For the event that some such flat contains at least $2^k$ points of the gradient graph, `projected_tail` and `projected_lower` give the exponents and ranges of Theorem 1.2. Taking $r=k$ covers all affine $n$-flats by `section_tail`.

### Counting the dependencies

In Lemmas 3.1 to 4.3, $v_j(x)$ lists the monomials through degree $j$ and $H_j(T)$ is the dimension of their evaluation span on $T$. A set in $V_a$ is spread at level $k$ when every subset of size at least $2^{\lfloor k/2\rfloor}$ spans more than $a/4$ dimensions. A block is a list of linear forms. Different blocks use disjoint coordinate sets. The vector $F(x)$ lists products choosing one form or the constant one from each of $d-2$ blocks. For zero blocks it has just the constant entry.

* **Lemmas 3.1 and 3.2.** `evaluation_rank` gives $H_j(T)\ge c_j h^j$ for $j,h\ge1$ and at least $2^h$ points. For large $k\le a$, `spread_rank` gives $H_d(T)\ge c_d a k^{d-1}$ on any subset of at least $2^{k-2}$ points of a spread set. For large $k\le a\le k^d$, `block_rank` keeps at least half of any $2^k$ points. It uses at most $a/300$ coordinates and $k/100$ forms in equal length blocks. On every remaining subset of size at least $2^{k-\lfloor k/L\rfloor}$, the products have rank at least $c_d k^{d-2}$, with $L$ depending only on $d$.
* **Lemmas 3.3 and 3.4.** Place an ordered list of $\ell=aq$ points in columns. Choose $\lfloor a/100\rfloor$ distinct coordinate rows in order. For admissibility, the restricted degree-$d$ evaluation vectors must be independent. On those rows there must also be equal length blocks using at most $k/100$ forms such that any sublist with product rank $s$ and $ks\le400q$ has length at most $2s$. For large $k\le a\le k^d$ and $1\le q\le k^{d-1}/M$, `selection` gives at least $2^{\lfloor k\ell/2\rfloor}$ lists in a spread set of size $2^k$ with some admissible choice. Here $M$ depends on $d$. For any given admissible initial rows, `direction_bound` counts lists of directions there for which the corresponding tangents of $v_{d-1}$ lie in a fixed space of dimension at most $4q$. There are at most $2^{\lfloor k\ell/20\rfloor}$ for large $k\le a$ and $q\ge1$.
* **Lemmas 4.1 to 4.3.** A relation is a list of directions for which the sum of the directional derivatives of $v_{d+1}$ at the corresponding full points is zero. For a fixed list of length $\ell$, `moment_bound` bounds the probability of matching any prescribed gradient on it by the number of relations times $2^{-a\ell}$. For fixed ordered row indices, large $k\le a\le k^d$, $1\le q\le k^{d-1}$ and $\ell=aq$, `relation_count` bounds the number of admissible lists paired with a relation by $2^{a\ell+\lfloor k\ell/4\rfloor}$. Under the hypotheses of `gradient_tail`, `concentration_tail` gives the same upper bound on probability for $2^{\lfloor k/2\rfloor}$ or more hits inside some linear space of dimension at most $a/4$.

### Read-once programs

A program is a rooted directed acyclic graph with linear queries, two answer edges per internal vertex and bit outputs. Its size $s$ counts all internal vertices, even unused ones. A sink may be the root. In [PolynomialSums.lean](PolynomialSums.lean) the indices of internal vertices increase along each edge. Any such graph has a topological numbering.

At a reachable internal vertex, the **past** spans the queries on all paths from the root through that vertex and the **future** spans all queries from it to sinks. Both include its query. In the strong model their intersection is the span of that query. Across every edge the parent's past and the child's future have zero intersection. An unreachable parent's past and a sink's future are zero. In the weak model a reachable vertex must query a form outside the span of all queries strictly before it on all paths to it. These are conditions on the graph, including paths that no input takes.

* **Theorem 6.1.** A coordinate program queries bits, with none repeated on a path from the root. `coordinate_is_strong` applies even when the order is adaptive. For $1\le k\le n/2$, `strong_program_lower` gives $2s\,2^{2k}>2^n$ for any strong program computing $f$ exactly if its sum table does not split at level $k$. Suppose instead that for every pair of independent uniform draws from sets of size at least $2^k$ and every bit function $h$, the bias of $f(X+Y)+h(Y)$ is at most $2^{-b}$, with $b\ge1$. Then `strong_program_agreement` bounds agreement on a uniform input by $1/2+2^{-b-1}+s\,2^{2k-n}$.
* **Theorem 6.2.** Fix $D=d+1\ge3$ and let $G=\lfloor(d!\,n)^{1/d}\rfloor$. For sufficiently large $n$, `coordinate_program_upper` gives an exact coordinate program of size at most $2^{n-G+d+5}$ for every polynomial. For a uniform polynomial, `coordinate_program_lower` bounds the size of every exact coordinate program below by $2^{n-G-d-6}$ except with probability at most $2^{-\lfloor G^2/400\rfloor}$.
* **Theorem 7.1.** Correlation is the absolute difference between agreement and disagreement probabilities on a uniform input. Write $B(t,k,b,s)=2^{-b}+2(s+1)2^{k+t-n}$. Each correlation estimate is simultaneous over all programs in its model with arbitrarily many independent uniform auxiliary bits. The first two parts concern a uniform polynomial and each has failure probability at most $2^{-q}$.
  * `strong_correlation` bounds correlation with the polynomial plus any lower-degree polynomial by $B(t,t+2b,b,s)$. Assume $D\ge3$, $t\ge1$, $2(t+b)\le n$, $Cn\le t^{D-1}$, $Cb\le t$ and $Cq\le t^D$.
  * `weak_program_lower` bounds correlation with the polynomial by $B(t,k,b,s)$. Assume $D\ge4$, $b,t\ge1$, $k+t\le n$, $C4^b n\le t^{D-2}$, $C4^b t\le k$ and $C4^b q\le k^2t^{D-2}$.
  * `weak_program_upper` gives a deterministic weak program without auxiliary bits of size at most $2^{n-t}$ and error at most $2^{-b}$ for **every** polynomial, including cubics. Fix $D\ge3$ and $b\ge1$, take $n$ sufficiently large and $t\ge1$ with $C_{D,b}t^{D-2}\le n$.

For the section test, split the input linearly into a row $x$ of $n-t$ bits and a column of $t$ bits. Take affine maps $g_i$ from rows to columns, with signs $\sigma_i$, indexed by a uniform binary word of any length. For each fixed row, $g_i(x)$ must be uniform. The test requires fewer than $2^k$ rows where the signed average of $(-1)^f$ on the sections $(x,g_i(x))$ has absolute value above $2^{-b}$. Quantify over every splitting, family and choice of signs. The parallel test uses only maps with a common linear part.

* **Lemma 7.2.** For $k,t\ge1$ and $k+t\le n$, `test_transfer` gives the correlation bound $B(t,k,b,s)$ from the parallel test for strong programs and the general test for weak programs.
* **Lemma 7.3.** For each $t$-space $U$ there must be a space $E$ containing it, of dimension below $2t$. For each direction outside $E$, the derivative taken after adding any lower-degree perturbation must have bias at most $2^{-b}$ on every translate of $U$. For $D\ge3$, $1\le t$, $2t\le n$, $Cn\le t^{D-1}$, $Cb\le t$ and $Cq\le t^D$, `direction_tail` gives this with failure at most $2^{-q}$. For $D\ge1$, $t\ge1$ and $2t\le n$, `direction_test` takes this condition with exponent $2b+1$ and gives the parallel test at $(t,t+2b,b)$ for every lower-degree perturbation. In degree one the premise is impossible because every derivative is constant.
* **Lemma 7.4.** `weak_sections` gives the general section test at $(t,k,b)$ with failure at most $2^{-q}$ under exactly the hypotheses of `weak_program_lower`.

### How much size does a fixed error save?

* For $1\le k\le n/2$, $Cn\le k^{D-1}$ and $Cq\le k^D$, `exact_strong_tail` bounds by $2^{-q}$ the probability that some strong program with $2s\,2^{2k}\le 2^n$ computes the sampled polynomial exactly. For approximation, `small_budget` gives $B(t,k,b,s)\le 2^{1-b}$ if $(s+1)2^{k+t+b+1}\le2^n$.
* Let $p=D-1$ for `strong_window` and $p=D-2$ for `weak_window`, with $p\ge2$ in both cases. Fix $b\ge2$ and put $T=\lfloor n^{1/p}\rfloor$. For large $n$, except with probability at most $2^{-T^D}$, a deterministic program of size at most $2^{n-\lfloor T/A\rfloor}$ has error at most $2^{-b}$. All programs in the same model with $s+1\le 2^{n-AT}$ have correlation at most $2^{-b}$ and error at least $(1-2^{-b})/2$, even with auxiliary bits. For any fixed target error strictly between zero and one half, choose $b$ large enough to put it between the two error bounds.
* For $j\ge1$, `completion_bound` treats a random polynomial of degree at most $j$ in $N$ bits. If $C_j b\le N$ and $C_j q\le N^j$, the probability that some choice of the lower coefficients gives absolute bias above $2^{-b}$ is at most $2^{-q}$. In `independent_bad_tail` fix a $t$-space and $h$ directions independent modulo it. For a random polynomial of degree at most $j+1$ use the same conditions with $t$ in place of $N$. The probability that all $h$ derivatives exceed the bias threshold is at most $2^{-hq}$. Each direction may use its own translate and its own perturbation of degree at most $j$ before differentiation.
* In `quadratic_rows` fix $p\ge2$. For large $k$, any set of at least $2^k$ points in dimension at most $k^p$ contains a subset of positive linear rank $r$ and quadratic evaluation rank at least $c_p r k$.
* Fix a positive degree bound and a positive integer $u$. The theorem `affine_mask_cost` gives a mask dimension and a cost bounding the exceptional mass in the weak program. Adding a constant leaves the cost unchanged. For each polynomial in that dimension within the degree bound, adding a uniform linear function gives mean cost at most $2^{-u}$.

Here is what the cost $B(g)$ guarantees for any function $g$ on the $s$ mask bits. Let $W$ be an affine map to the mask space and $L$ an affine bit. Suppose every mask direction lifts to an available input direction in $U$ that fixes $L$. A program with fewer than $2^s$ internal vertices computes $g(W(z))+L(z)$ whenever the mask $W(z)$ lies outside a set of relative size at most $B(g)$. Each reachable query has a direction in $U$ that changes it and fixes all its strict ancestors (`WeakOn U`). Thus the same exceptional set works across all earlier answers. For general functions a terminal leaf can be exceptional because its restriction is constant or non-affine. The partition used to bound the mean for polynomials lowers the degree to one, so only constant restrictions contribute there.

## Build and inspect

Use Elan, Git and a network connection for the first build. From the directory containing `lakefile.toml` run

```sh
lean --version
export MATHLIB_NO_CACHE_ON_UPDATE=1
lake --no-cache --keep-toolchain --wfail build
lake --no-cache --keep-toolchain build PSChallenge
```

Use Lean 4.37.1 with the revisions in [lake-manifest.json](lake-manifest.json), including Mathlib `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. This Mathlib revision targets Lean 4.37.0. The commands keep the project on 4.37.1 and compile the dependencies from source. Use a fresh extraction to avoid old compiled files. The default targets compile the solution, including applications at admissible inputs. The only logical axioms allowed in the solution are `propext`, `Classical.choice` and `Quot.sound`.

[PSChallenge.lean](PSChallenge.lean) imports only Mathlib and states all 63 targets separately. Its build gives one expected placeholder warning per target. No solution module imports the Challenge. [PSReplay.lean](PSReplay.lean) imports the complete solution. Run the following command here to inspect a proof. Standard input keeps the source directory unchanged.

```sh
lake env lean --stdin <<'LEAN'
import PSReplay
#print PolynomialSums.GridExtraction
#print PolynomialSums.grid_extraction
#print axioms PolynomialSums.grid_extraction
#print axioms PolynomialSums.cubic_bias
LEAN
```

The [component map](component-map.json) links each proposition to a mathematical proof and the theorem with all intermediate hypotheses discharged. The files ending in `Examples.lean` apply the results, for example [PSGridExamples.lean](PSGridExamples.lean) for the two grid statements. The [Comparator configuration](comparator.json) pairs the selected declarations with the Challenge. A local comparison establishes agreement with those statements. Their mathematical interpretation requires separate review.

## Context and scope

[Alrabiah, Goodman, Mosheiff and Ribeiro](https://arxiv.org/abs/2405.10297v2) obtain independent evaluations on a grid by choosing one representative per label. For fixed even degree their Theorem 6 already gives the upper probability exponent for monochromatic sumsets in a higher entropy range. The present grid proof takes several points per label. The dimension-sensitive probability estimate uses gradient relations instead of the grid argument. For the extraction threshold we compared the conference and full versions, their references and work on low-degree sumset and affine extractors located by keyword and citation searches in December 2026. This comparison does not establish priority. The obstruction from [Cohen and Tal](https://arxiv.org/abs/1404.0654v1) and other results cited for comparison are external. The statements above give finite inequalities for the rates proved in the article.

For fixed $D\ge4$ and fixed $b$, the choices of $w$ and $\sigma$ yield rank of order $\min\{k^D/n,k^{\lfloor D/2\rfloor}\}$ above the entropy threshold. On a common $k$-space the unmasked table has rank at most $2\sum_{i=0}^{\lfloor D/2\rfloor}\binom{k}{i}$. This is the [Croot–Lev–Pach expansion](https://doi.org/10.4007/annals.2017.185.1.7) in the form of [Dvir and Edelman, Lemma 2.1](https://doi.org/10.4086/toc.2019.v015a008). This comparison is sharp in order for $k\ge C_{D,b}n^{1/\lceil D/2\rceil}$. The general upper rank estimate is cited. The cubic case after removing separate terms is proved here.

Codex assisted with the mathematics, translated the statements and generated proofs. Claude Code reviewed proofs, compared selected statements with the article and suggested an asymmetric example. Independent readers compared the printed and Lean statements. [formalization.yaml](formalization.yaml) records the scope of the review.

## Building the Zenodo supplement

The [v1.0.0 supplement](https://doi.org/10.5281/zenodo.25338279) names the former Git repository for Approximate Duality. This repository preserves the [exact commit](https://github.com/benblackthorn/formalizations/tree/9a6cc2757fb2b50a89d3204f64e95f2e9ec7679d), with the Lake package at the root of that historical tree. The checkout above already uses the new URL.

For an unmodified extraction of the supplement, run these commands in its `formal/` directory before the build. They redirect Git for this shell only. Keep both the manifest and the pinned revision unchanged.

```sh
export GIT_CONFIG_COUNT=1
export GIT_CONFIG_KEY_0=url.https://github.com/benblackthorn/formalizations.git.insteadOf
export GIT_CONFIG_VALUE_0=https://github.com/benblackthorn/approximate-duality.git
```

## Licence

This project uses the [Apache License 2.0](LICENSE). You may also use these sources under the [MIT License](LICENSE-MIT).
