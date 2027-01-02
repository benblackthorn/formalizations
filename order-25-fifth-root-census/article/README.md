# Enumeration and defect gaps for fifth-root Hadamard matrices of order 25 with a nonzero projective translation

The twenty-five comparisons concern the row or column translation subclass. An ordinary class permits independent row and column permutations and rephasings. The counts that also identify transposes are separate. The Fourier baseline is the character table of the product of two groups of order five.

Run `lake build` here using the pinned Lean toolchain. Lake imports the `Order25Proofs` package from the adjacent `formal` directory. Its library target is `Order25Protected`. Keep both directories together. `Order25ArticleChallenge.lean` gives the statements for comparison. Its placeholders describe the questions. `Order25ArticleAnswer.lean` imports the proofs. `Order25ArticleExamples.lean` tests the statements on concrete inputs. The Challenge and Answer define the same terms in the `Census25` namespace so that Lean gives the auxiliary proofs identical names. Each Answer uses the corresponding theorem from `LegendrePairs` directly. The selection and the correspondence to the article are in `comparator.json` and `formalization.yaml`.

## Licence

This Palomar snapshot uses [Apache-2.0](../LICENSE), as declared in [formalization.yaml](formalization.yaml). Benedek Blackthorn also offers his original Lean sources, project configuration, Comparator statements and metadata in [article/](.) and [formal/](../formal/) under the [MIT licence](../LICENSE-MIT). The separate MIT grant is documented in `LICENSES.md` in the [version 1.0.0 supplement](https://doi.org/10.5281/zenodo.25657873). Dependencies retain their own licences.
