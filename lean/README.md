# Lean 4 proof of Theorem 1.1

[Paper (PDF)](../paper/Formation_of_the_Full_Cusp_Surface_for_a_Simple_Genuinely_Nonlinear_Characteristic_Family_near_Plane_Symmetry.pdf) · [Paper and Lean, clause by clause](../FORMALIZATION.md) · [Verification](../README.md#verification)

Start with [`Cusp.Branch.Symmetric.theorem_1_1`](full_cusp/modules/FullCuspPaperMain.lean#L86). The four directories below follow the order of the proof.

| Directory | Role in the proof |
| --- | --- |
| [`base/`](base/CuspFormation.lean) | The amplitude coordinates and energy estimates give the first cusp under a uniform local existence hypothesis. See the [base theorem](base/StrongCauchy.lean). |
| [`native3/`](native3/README.md) | The Friedrichs construction supplies the uniform time of existence in three space dimensions. |
| [`terminal_atlas/`](terminal_atlas/README.md) | The proof identifies every singular point on the first singular slice and computes its longitudinal trace. |
| [`full_cusp/`](full_cusp/README.md) | Changes of time and local comparison give the entire cusp surface and the greatest classical development. |

To check all four stages, run the following commands from the repository root with the [pinned dependencies](../lake-manifest.json) installed.

```bash
lake exe cache get
bash verify-3d.sh
```
