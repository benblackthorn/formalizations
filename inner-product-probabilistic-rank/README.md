# Inner Product against Low Probabilistic Rank

Benedek Blackthorn

How well can a sign table predict binary inner product if it has a randomized low-rank representation? The random matrix must match the table at each entry with probability at least two thirds. On failure it may take any complex value. The main theorem bounds the correlation of the table with the Walsh matrix.

## Build and inspect

Use Git and [Elan](https://github.com/leanprover/elan) with network access for the first build. Run the commands in the directory containing this file. Elan reads [lean-toolchain](lean-toolchain) and installs the official Lean release on first use. To install it explicitly, run `elan toolchain install leanprover/lean4:v4.37.1`.

```sh
lean --version
export MATHLIB_NO_CACHE_ON_UPDATE=1
lake --no-cache --keep-toolchain --wfail build
lake --no-cache --keep-toolchain build WChallenge
```

Use Lean 4.37.1 and the revisions in [lake-manifest.json](lake-manifest.json). The Mathlib 4.37.1 release at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` uses the same Lean version. The commands build all dependencies from source. Allow time and disk space for the first build.

[WReplay](WReplay.lean) imports the solution and examples. The separate [WChallenge](WChallenge.lean) imports only Mathlib. It repeats the definitions and has 33 intentional placeholders, one per name in [comparator.json](comparator.json). Expect 33 warnings in the second build. No proof imports the Challenge. The [separate comparison](#comparing-the-statements) uses Comparator, included in Lake.

To inspect the correlation theorem, the test on sums and the axiom dependencies, run

```sh
lake env lean --stdin <<'LEAN'
import WReplay
#print WalshRank.Correlation
#print WalshRank.SumTest
#print WalshRank.Verified.correlation
#print axioms WalshRank.Verified.correlation
#print axioms WalshRank.Verified.sums
LEAN
```

Inspect the types as well as the axiom lists. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The planar obstruction is proved in the project. The [source notes](PROVENANCE.md) identify the imported proofs and the changes to them.

### Comparing the statements

For a separate check, use an unprivileged Linux account with Git, Python 3, [Elan](https://github.com/leanprover/elan) and bubblewrap. Start in a fresh copy of `formal/` with no `.lake` directory. Review the package, its dependencies and the [Challenge](WChallenge.lean) first. Use `lake help comparator` for the sandbox and trust assumptions. The command `lake comparator` uses [comparator.json](comparator.json) and the Lean kernel.

To check the same 33 statements with Lean, nanoda and verified con-ron, run the following **instead**. The temporary configuration adds only the paths of the two extra kernels shipped with Lean. The build needs access to the pinned dependencies.

```bash
(
  set -eu
  export MATHLIB_NO_CACHE_ON_UPDATE=1
  tmp=$(mktemp -d)
  trap 'rm -rf -- "$tmp"' EXIT
  python3 -I -S -B - "$(lean --print-prefix)" "$tmp/config.json" <<'PY'
import json
import sys
from pathlib import Path

tools = Path(sys.argv[1]) / "bin"
config = json.loads(Path("comparator.json").read_text())
config["external_kernels"] = {
    "nanoda": [str(tools / "nanoda_bin")],
    "con-ron": [str(tools / "con-ron")],
}
Path(sys.argv[2]).write_text(json.dumps(config))
PY
  lake comparator --config="$tmp/config.json"
)
```

Expect all three kernels to accept the solution. This checks that the Lean conclusions match the Challenge. It cannot decide whether those statements accurately represent the printed claims.

## Cost of a tensor

At a site, a local map may use only the labels held there. A wire costs its length times the base-two logarithm of its alphabet size, without rounding. Add these costs over all wires.

A tensor has cost at most $P$ if for every $ε>0$ and every sufficiently large $t$ its $t$th tensor power is exactly a sum of at most $2^{εt}$ arrays. Each array must be obtained by local linear maps from wires of total cost at most $(P+ε)t$. Different summands may use different wires.

## Guide to the modules

Start with [OAIWireData](OAIWireData.lean) for the layout and wire data and [WalshRank](WalshRank.lean) for the definitions and statements. [WSolution](WSolution.lean) gives each result below a name under `WalshRank.Verified`. Links in the table lead to the proofs. Each row groups results that use the same part of the argument.

| Argument | Selected declarations |
| --- | --- |
| Random prediction and accuracy | [law](WLaw.lean), [agreement](WInterpretation.lean), [sign](WSign.lean), [amplify](WBoost.lean), [fix](WSelect.lean) |
| Copying and the two rectangle prices | [copy, rankcost, sparsecost](WGeoBounds.lean) |
| Planar obstruction, sampling and crossing wires | [grid, sampling](WGeoBounds.lean), [angle](WGeoFinal.lean) |
| Comparing the prices with the Walsh cosine | [comparison](WGeoCompare.lean), [margin](WInterpretation.lean), [overlap](WRGap.lean) |
| Tolerance and prediction | [rigidity](WTolerance.lean), [nearby](WInterpretation.lean), [correlation](WCorrelation.lean), [advantage](WGeoMain.lean) |
| Products and independent sums | [product](WMultiProduct.lean), [sums](WMultiTest.lean) |
| Inputs to circuits | [equality, rectangle, order](WGLeaves.lean), [affine, conjunction](WGAffine.lean) |
| From a single gate to the whole circuit | [hash](WGHash.lean), [isolation](WGIsolation.lean), [evaluate](WGEvaluate.lean), [gate](WGOne.lean), [rank](WGLevels.lean) |
| Weighted correlation and special cases | [weights](WGWeights.lean), [circuits](WGCircuit.lean), [rates](WGeoMain.lean) |

To follow the main argument backwards, [WCorrelation](WCorrelation.lean) fixes the coins of an amplified predictor. [WRGap](WRGap.lean) obtains the required cosine bound from [WGeoCompare](WGeoCompare.lean). A cosine above the bound set by the rectangle cost would give a fixed saving on a grid of wires. Each use of the residual array adds a surcharge, offset by exponential decay of its entries. [WGeoObstruction](WGeoObstruction.lean) rules out that saving using [WiresAssembled](WiresAssembled.lean).

For an application of the sum test, see [WProductInputs](WProductInputs.lean). The two labels can have different underlying spaces. The bound on each sum is relative to uniform measure. Independence is required between the two sides as well as among the copies on each side.

[formalization.yaml](formalization.yaml) connects the declarations to the article. The files ending in `Inputs` give closed applications. The two files ending in `Examples` supply common data for them. The [component map](component-map.json) gives the statement, proof and conformance names for each entry.

## Credit and licence

Benedek Blackthorn is the author and maintainer. AI agents developed the Lean proofs and reviewed their correspondence with the article. [formalization.yaml](formalization.yaml) describes their roles. [Apache-2.0](LICENSE) covers the project. The original work is also available under [MIT](LICENSE-MIT). The MIT option excludes the OpenAI sources and their adaptations.
