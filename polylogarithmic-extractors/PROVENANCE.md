# Proof sources

Benedek Blackthorn wrote the original papers. The PE modules formalize this paper. The AD modules supply the repeated-sum estimate used in the partition argument. Both sets of files are available under either Apache-2.0 or MIT. See [LICENSE](LICENSE) and [LICENSE-MIT](LICENSE-MIT).

## Approximate duality

The source is [Approximate Duality, commit 18bf05d](https://github.com/benblackthorn/formalizations/tree/18bf05d67bf53618e6c2edfc1be082572a51fade/approximate-duality), by Benedek Blackthorn. We compile the portion needed for the repeated-list estimate in ADResults with Lean 4.37.1 and the Mathlib and PFR revisions in lake-manifest.json. The original project used Lean 4.37.0.

Of the 37 included modules, 23 are byte for byte the originals. The table gives the original line ranges removed from each of the others, including blank lines. Apart from the source notice in each changed file, the only additions replace the introductory comments in ADBinary and ADResults and import ADCharacters, ADImage and ADReturn directly in ADSpread. The proofs we retain have the original bodies. The omitted branches include matching vectors, matrix lifts and the reduction to binary rectangles.

| Module | Lines removed in the source revision |
| --- | --- |
| ADBinary | 4, 6–9, 15–139, 147–154, 161–184, 186–218 |
| ADCharacters | 528–557, 559–564, 579–582, 587–652 |
| ADCost | 76–80 |
| ADImage | 89–103, 112–120 |
| ADLog | 78–85 |
| ADMarton | 78 |
| ADNoise | 467–470, 552–572 |
| ADPiece | 81–207 |
| ADProduct | 352–357, 363–372, 397–411, 443–451 |
| ADResults | 3–5, 8–9, 15–16, 23–49, 54–97 |
| ADReturn | 107–121, 129–186, 335–340, 541–623, 843–857, 860–969 |
| ADSpread | 4, 74–108 |
| ADTuple | 14–24 |
| ApproximateDuality | 4, 80–97, 105–153, 172–1072, 1139–1318 |

## Other imports

Lake fetches [Inner Product against Low Probabilistic Rank](https://github.com/benblackthorn/formalizations/tree/18bf05d67bf53618e6c2edfc1be082572a51fade/inner-product-probabilistic-rank) from the same commit. Its [source notes](https://github.com/benblackthorn/formalizations/blob/18bf05d67bf53618e6c2edfc1be082572a51fade/inner-product-probabilistic-rank/PROVENANCE.md) describe the port of the OpenAI planar wire argument. The manifest fixes the revisions of this dependency, Mathlib, PFR and their imports. These packages keep their own licences.

## Independent statements

The [seven Challenges](README.md#where-to-compare) repeat the definitions used by their respective goals. Their only theorem placeholders are the declarations selected for comparison. No proof or example imports a Challenge.
