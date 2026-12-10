# PC-6508 work log

## Selection and scope

On 2026-12-10, we checked the task index, the public Physics Commons issue tracker, and literature indexed under the question and its key terms. We found no public complete solution to PC-6508. Dereudre and Digneaux's Remark 2.3 asks for failure of number rigidity as measurable reconstruction. The tensor-product sine example in the task background concerns linear reconstruction and does not close this question.

## Construction and formalization

- Nested squares of side (4^{k+5}) carry independent bounded edge flows. Two parity classes carry disjoint horizontal and vertical routes, and another carries reservoirs.
- The displaced labels have an explicit inverse through the output lattice sites and occupied reservoir positions. The counts alone determine the occupied slots.
- A cyclic increment along the infinite ancestor chain preserves the conditional product law. With positive probability all increments avoid wraparound. The starting reservoir loses one occupied slot and the other reservoirs preserve their counts.
- Coherent (2)-adic offsets and an independent parity phase give integer translation invariance. The addition of an independent continuous uniform phase gives real joint stationarity. Integrating over the translated unit cells gives unit intensity.
- We bounded the mean squared displacement by first summing the charge over a fixed square of lattice labels. It meets at most four parent tiles and the expected charge is constant across labels. The resulting per-level upper bound is summable.
- A separate Python diagnostic checked disjointness across 4,369 squares and 27,968 routes through level three. It also checked finite-chain count conservation. The Lean proof handles the infinite hierarchy.

## Verification environment

The local verifier command used the original `PC-006508/tests/verifier/check.py` with `python3 -I` against `submission/`. The environment used Python 3.10.12, Lean 4.35.0, Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679` and Physlib revision `4a0b4acf65e13854b5c99a167749d295f849c958`.

The unmodified challenge file has SHA-256 `0f6f7018195044ec9bf580faf8dd9839e6421872c992e7335c30aea74bc93d4f`. During development, Lean reported elaboration and kernel checking issues in the dependent index reindexing, the conditional rotation, and the real coercions in the transport cost. The final verifier output records the actual result for the submission file.

OpenAI Codex assisted with literature search, the construction and proof, Lean implementation, and local verification.
