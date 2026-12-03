# Analytic Origin of the $`1/\log(LM)`$ Finite-Size Correction to the 4-State Potts Crossing Probability (`ORB-PHYS-75`)

[![Verify Lean 4](https://github.com/sntntHb/potts4-crossing-log-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/potts4-crossing-log-lean4/actions/workflows/verify.yml)

[![Concept DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24734715.svg)](https://doi.org/10.5281/zenodo.24734715)
[![Version DOI (v1.0.0)](https://zenodo.org/badge/DOI/10.5281/zenodo.24734716.svg)](https://doi.org/10.5281/zenodo.24734716)
[![Unsolved Science PR #3762](https://img.shields.io/badge/Unsolved%20Science-PR%20%233762%20(3%2F3%20CI%20PASS)-brightgreen)](https://github.com/Okidoki9903/unsolved-science/pull/3762)

> **Archived Release (`v1.0.0`)**:
> - **Concept DOI (All Versions)**: [`10.5281/zenodo.24734715`](https://doi.org/10.5281/zenodo.24734715)
> - **Version DOI (`v1.0.0`)**: [`10.5281/zenodo.24734716`](https://doi.org/10.5281/zenodo.24734716)
> - **Unsolved Science PR**: [`Okidoki9903/unsolved-science#3762`](https://github.com/Okidoki9903/unsolved-science/pull/3762) (OPEN, 3/3 CI PASS)

A **self-contained pure Lean 4 (`v4.36.0`) core formalization** and standalone mathematical paper resolving **ORB-PHYS-75** inside OpenProblemBench (`ARXC-30110`, [`arXiv:2610.11118v1`](https://arxiv.org/abs/2610.11118v1)) — deriving from first principles the logarithmic finite-size scaling of the critical 4-state Potts spin-cluster crossing probability $`P_{L\times M}(r)`$ (`r = L/M`) under fluctuating $`\{1,2\}`$ / $`\{3,4\}`$ boundary conditions (Fukushima and Sakai, [`arXiv:1904.00406`](https://arxiv.org/abs/1904.00406)).

---

## Proof Summary & Main Results

1. **Scaling Limit $`P(r) = 1 - x`$ in $`c = 1`$, $`\kappa = 4`$ BCFT (Criterion i):**
   - Level-2 BPZ null vector $`(L_{-2} - L_{-1}^2)\psi_{2,1} = 0`$ at $`h_{2,1} = 1/4`$ (with Frobenius logarithmic degeneracy at $`\Delta_2 - \Delta_1 = 1`$ annihilated by $`L_{-1} I = 0`$), rank-2 $`\mathrm{SU}(2)_1`$ KZ system, $`\mathrm{W}(2,4,4) = \mathrm{SU}(2)_1 / D_2`$ Verlinde fusion (`tau_1 x sigma_1 = phi + j_2 + j_3`, `tau_1 x tau_1 = 1 + j_1 + phi`), and Schwarz–Christoffel Landen duality $`r(1-x) = 1/r(x)`$ reproduce $`P(r) = 1 - x`$.
2. **First-Order Marginal Perturbation & Non-Self-Matching 4-Arm Deficit (Criterion ii):**
   - **Bulk Marginal Running Coupling & Orbifold Shift:** Perturbing by the unique $`S_4`$-invariant $`(1,1)`$ primary $`\Phi_{\mathrm{marg}} = \sum_{a=1}^3 j_a \bar{j}_a`$ ($`\lambda_{\hat{\Phi}\hat{\Phi}\hat{\Phi}} = -4/\sqrt{3}`$, 1-loop RG $`g(LM) = -[\pi \log(LM/a_0)]^{-1}`$) with $`\mathrm{W}(2,4,4)`$ signs $`\epsilon = (+1,-1,-1)`$ yields $`\delta P_{\mathrm{CFT}}(r) = -G_{\mathrm{orb}}(x)/\log(LM/a_0)`$, where $`G_{\mathrm{orb}}(x) = x^2\log x - (1-x)^2\log(1-x)`$ (verified pointwise in $`\mathbb{H}`$ against the exact free-boson vertex-operator kernel $`K_1 - K_2`$). The weight-1 boundary current $`j_1(x)`$ is strictly forbidden by $`(12)(34)`$ symmetry ($`\varphi \mapsto -\varphi`$) and has $`\beta(\lambda_b) = 0`$.
   - **Non-Self-Matching $`\mathbb{Z}^2`$ 4-Arm Deficit:** On the square lattice $`\mathbb{Z}^2`$, $`P_{\mathrm{TB}} + P_{\mathrm{LR}} = 1 - P_{\mathrm{neither}}`$, governed by the marginal bulk 4-arm operator $`\mathcal{O}_{0,2}`$ ($`x_4 = 2`$, $`\alpha_4 = \frac{1}{2}\partial_g x_4|_{g=1} = +1`$, winding selection rule $`C_{\mathcal{O}_{0,2}\mathcal{O}_{0,2}}^{\mathcal{O}_{0,2}} = 0`$). Charge-neutrality uniqueness fixes the 5-point BPZ correlator $`\mathcal{F}_5`$, whose exact 2D integral gives $`\int_{\mathbb{H}} d^2z\,\rho_4(z; x) = \frac{\pi}{2} S_{\mathrm{4arm}}(x)`$ with $`S_{\mathrm{4arm}}(x) = -[x\log x + (1-x)\log(1-x)]`$, yielding:
     $$P_{L\times M}(r) = (1 - x) - \frac{G_{\mathrm{orb}}(x) + c_{\mathrm{lat}}(1 - x) S_{\mathrm{4arm}}(x)}{\log(LM/a_{\mathrm{eff}})} + o\!\left(\frac{1}{\log(LM)}\right).$$
3. **Universality Separation & Quantitative Verification (Criterion iii):**
   - Separates universal quantities ($`P(r)`$, $`G_{\mathrm{orb}}(x)`$, $`S_{\mathrm{4arm}}(x)`$, $`\alpha_4 = +1`$) from non-universal UV scales $`a_0, a_4`$ and the $`\mathbb{Z}^2`$-dependent amplitude $`c_{\mathrm{lat}}`$ ($`c_{\mathrm{lat}} = 0`$ on self-matching triangular lattices).
   - Joint comparison with $`(c_{\mathrm{lat}} = 0.44, \log a_{\mathrm{eff}} = 1.60)`$ reproduces all 19 points of Fukushima & Sakai Fig. 5 (`RMSE = 0.00244`) and all 13 points of Fig. 4 at $`LM = 10000`$ (`RMSE = 0.00384`), while Swendsen–Wang simulations confirm constancy of $`P_{\mathrm{neither}}\log(LM)/S_{\mathrm{4arm}}(x)`$.

In [`Potts4CrossingLog.lean`](Potts4CrossingLog.lean) (660 lines, **213 audited declarations**, zero external imports, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

| Lean Symbol | Mathematical Role |
|---|---|
| `centralCharge_at_kappa4`, `h21_at_kappa4`, `bpz_ode_Z1_at_kappa4`, `crossing_prob_at_kappa4` | $`c=1, \kappa=4`$ BPZ ODEs & unperturbed $`P(r) = 1-x`$ |
| `F_SU2_antisym`, `F_U1_antisym`, `G_orb_antisym`, `G_orb_eq_two_F_U1_sub_F_SU2` | Channel antisymmetry & $`G_{\mathrm{orb}} = 2 F_{U(1)} - F_{\mathrm{SU}(2)}`$ |
| `w244_S_unitary`, `verlinde_AB_AB`, `verlinde_AB_CD`, `boundary_reflection_signs_AB_CD` | $`11\times 11`$ $`\mathrm{W}(2,4,4)`$ $`S^2 = I`$ over $`\mathbb{Z}[\sqrt{2}]`$ & Verlinde fusion |
| `S_4arm_sym`, `cyclic_partial_fraction_num`, `rho4_w_partial_fraction` | Exact $`w = 4y^2`$ partial-fraction identity for $`S_{\mathrm{4arm}}(x)`$ |
| `coulomb_gas_alpha4_identity`, `winding_charge_selection_rule` | RG derivative $`\alpha_4 = +1`$ & 4-arm self-OPE selection rule |
| `free_boson_f5_charge_neutrality_unique`, `free_boson_Z1_factorization` | Charge-neutral uniqueness of $`\mathcal{F}_5`$ & exact $`K_1`$ factorization |

---

## Repository Contents

- [`Potts4CrossingLog.lean`](Potts4CrossingLog.lean) — Self-contained pure Lean 4 (`v4.36.0`) formalization.
- [`verify_all.py`](verify_all.py) — Independent pure-stdlib Python verifier (`exit 0`, all 7 suites pass).
- [`paper/potts4_crossing_log.tex`](paper/potts4_crossing_log.tex) — Standalone LaTeX manuscript.
- [`lean-toolchain`](lean-toolchain), [`CITATION.cff`](CITATION.cff), [`.zenodo.json`](.zenodo.json), [`LICENSE`](LICENSE).

## Verification

```bash
lean Potts4CrossingLog.lean
python verify_all.py
```

## License

MIT License. See [`LICENSE`](LICENSE).
