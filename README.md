# PC-6508 · A nonrigid stationary planar lattice perturbation

This submission gives an affirmative construction. The process is simple and locally finite with unit intensity. Its matching to a uniformly shifted square lattice is jointly stationary under every real translation and has finite mean squared displacement. On a positive-probability event, a law-preserving modification deletes exactly one point in a fixed bounded square while preserving the exterior counting measure. This rules out every measurable reconstruction of the interior count.

The full argument is in [Proof.md](Proof.md). The Lean entry point in [submission/Solution.lean](submission/Solution.lean) is `exists_non_number_rigid_stationary_l2_perturbed_lattice`.

## Reproduce

Obtain task `PC-006508` from the [official Physics Commons task dataset](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks). Use the Linux environment described in the task's `environment/Dockerfile`, which provides Lean 4.35.0 and the pinned Mathlib and Physlib packages. From the root of this submission repository, run the original checker with Python 3.

```sh
python3 -I /path/to/PC-006508/tests/verifier/check.py "$PWD/submission"
```

The original checker accepted the single target theorem in 140 seconds, within the task's 1,500-second verifier limit. It reported grade A, milestone L4, and score 1. See the [full checker output](check_output.txt), [work log](log.md) and [redacted Codex trajectory](trace/codex-pc6508.jsonl).

## Sources

- The official problem statement. [Physics Commons PC-6508](https://openrsi.foundation/openrsi-physics/#commons/p/PC-6508)
- David Dereudre and Rafaël Digneaux, *Rigidity of one-dimensional point processes via optimal transport*, Remark 2.3. [arXiv:2510.17257v2](https://arxiv.org/abs/2510.17257v2)
- Raphaël Lachièze-Rey, *Hyperuniform random measures, transport and rigidity*, Theorem 4.7 and §5.1.1, for related matching and linear rigidity results. [arXiv:2510.18392v2](https://arxiv.org/abs/2510.18392v2)
- Mathlib for Lean's measure theory, including product measures, Haar measure, and (2)-adic integers. [Mathlib revision 56a0058](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679)
