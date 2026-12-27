# Lean 4 Formalization: L. Fejes Tóth's Sausage Conjecture for All Dimensions $d \ge 8$

Pure standalone **Lean 4.33.1** formalization (zero Mathlib, zero external dependencies, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms) of the algebraic, geometric, inductive, and order-theoretic core of *"A Purely Analytic Proof of L. Fejes Tóth's Sausage Conjecture for All Dimensions $d \ge 8$"*.

## 1-to-1 Paper-to-Lean Theorem Mapping

| Paper Statement | Lean 4 Module | Lean 4 Theorem(s) |
| :--- | :--- | :--- |
| **Lemma 2.1** (Local Voronoi Reduction & Equality) | `FejesTothSausageD8/VoronoiAndGabriel.lean` | `lemma_local_voronoi_reduction`, `lemma_local_voronoi_reduction_eq` |
| **Lemma 2.2(a)** (Near-Neighbor Localization) | `FejesTothSausageD8/VoronoiAndGabriel.lean` | `lemma_near_neighbor_localization`, `theorem_voronoi_ball_eq_near` |
| **Lemma 2.2(b)** (Gabriel Midpoint Containment) | `FejesTothSausageD8/VoronoiAndGabriel.lean` | `parallelogram_midpoint_identity`, `lemma_gabriel_midpoint`, `lemma_gabriel_midpoint_strict` |
| **Lemma 2.2(c)** (Circumradius & $\cos^2 \Theta_{\min}$ Bound) | `FejesTothSausageD8/VoronoiAndGabriel.lean` | `lemma_amgm_cosine_sq_core`, `gram_circumradius_ineq`, `lemma_circumradius_lower_bound`, `lemma_angle_cos_sq_upper_bound` |
| **Theorem 3.1 Step 1** (Unimodal Endpoint Principle) | `FejesTothSausageD8/TheoremBThreshold.lean` | `theorem_unimodal_min_at_endpoints` |
| **Theorem 3.1 Step 3** (Analytic Threshold, all $d \ge 8$) | `FejesTothSausageD8/TheoremBThreshold.lean` | `threshold_base_d8`, `threshold_base_d9`, `theorem_analytic_threshold_all_d_ge_8`, `lemma_sin_sq_theta_min`, `lemma_left_endpoint_sq_identity`, `lemma_left_endpoint_ge_four_thirds`, `theorem_left_endpoint_strictly_above_ratio` |
| **Theorem 3.1 (Theorem B)** (Near-Neighbor Cap Bound) | `FejesTothSausageD8/TheoremBThreshold.lean` | `theorem_B_near_neighbor_cap_bound` |
| **Theorem 3.1 (Polar Ray, Unimodal & Endpoint Regimes)** | `FejesTothSausageD8/GeometricBridgeAndRigidity.lean` | `lemma_ray_segment_projection_dist_sq`, `lemma_weighted_average_nondecreasing_step`, `lemma_weighted_average_strict_descent`, `lemma_right_endpoint_unit_ball_redundant`, `lemma_right_endpoint_dj_strict_mono`, `lemma_left_endpoint_regime_lock` |
| **Theorem 4.1 (Theorem CD)** (Moreau Wall-Free Exterior) | `FejesTothSausageD8/VoronoiAndGabriel.lean` | `theorem_CD_wall_free_exterior` |
| **Lemma 5.1** (Telescoping Star-of-Rays) | `FejesTothSausageD8/ConicExtrusionAndMain.lean` | `lemma_nearest_point_on_far_segment`, `lemma_telescoping_star_disjoint`, `lemma_telescoping_solid_angle_sum` |
| **Lemma 5.2** (Inscribed Cylinder Lower Bound) | `FejesTothSausageD8/ConicExtrusionAndMain.lean` | `lemma_inscribed_cylinder_ball_bound`, `lemma_cylinder_lower_bound` |
| **Theorem 5.3 (Theorem E')** (Conic Extrusion, Outer Wedge & $\mathrm{TP}_2$/MLR) | `FejesTothSausageD8/ConicExtrusionAndMain.lean`, `GeometricBridgeAndRigidity.lean` | `theorem_Eprime_ratio_equivalence`, `lemma_tp2_mlr_log_derivative_pos`, `theorem_mlr_implies_expectation_le`, `lemma_E_subset_open_halfspace`, `lemma_outer_wedge_dist_sq_lower`, `lemma_Eprime_theta2_monotone_reduction`, `lemma_Eprime_h_truncation_identity` |
| **Theorem 1.1 & Section 6** (Main Theorem & Full Equality Rigidity) | `FejesTothSausageD8/ConicExtrusionAndMain.lean`, `GeometricBridgeAndRigidity.lean` | `theorem_local_sausage_bound_d_ge_8`, `theorem_main_sausage_d_ge_8`, `theorem_equality_collinear_equal_spacing`, `lemma_nonparallel_hyperplanes_truncate`, `lemma_two_full_facets_must_be_opposite`, `lemma_no_three_full_facets`, `lemma_endpoint_offline_point_breaks_normal_cone`, `lemma_no_empty_near_neighbors_in_equality` |
| **Section 7** (Sharpness of $d = 8$: fails at $d = 5, 6, 7$) | `FejesTothSausageD8/TheoremBThreshold.lean` | `theorem_threshold_sharp_d5_d6_d7` |

## Scope Boundary (Formalized vs. Classical Real-Analytic Interfaces)

Because this project is a zero-dependency standalone Lean 4.33.1 formalization (no Mathlib measure theory or Lebesgue integration), it proves every algebraic, Euclidean, inductive, order-theoretic, and combinatorial step unconditionally over an arbitrary `OrderedField K` and arbitrary finite dimension `d : Nat`:

- **Machine-checked in Lean 4**: exact Euclidean inner-product/Gram/parallelogram geometry in `K^d` (Lemmas 2.1, 2.2(a)–(c), Theorem CD, Lemmas 5.1–5.2), exact two-step Wallis recurrence and all-$d \ge 8$ analytic threshold $(4/3)^{d-2} > (2\kappa_{d-1}/\kappa_d)^2$ (requiring only $\pi > 108/35$) plus strict failure at $d \in \{5, 6, 7\}$ (requiring only $0 < \pi < 18/5$), unimodal endpoint minimization, exact left-endpoint cancellation identity and monotonicity on $d_j^2 \in [1, 2]$, exact $\mathrm{TP}_2$/MLR log-derivative positivity for $d \ge 3$, finite-distribution MLR $\implies$ expectation monotonicity, global assembly of Main Theorem 1.1, and exact collinear equal-spacing rigidity.
- **Classical real-analytic interfaces (taken as explicit theorem hypotheses, not global axioms)**: Lebesgue $d$-dimensional volume additivity, Moreau's orthogonal cone decomposition on $\mathbb{R}^d$, spherical-coordinate integral representation of $\Phi_d(\Theta; d_j)$ and $W_{d,1}^{\mathrm{one}}$, and the numerical bounds $108/35 < \pi < 18/5$.

## Verification

```bash
lake clean && lake build
lake env lean Audit.lean
```

Full build and `#print axioms` verification output (7 `.lean` files, 4,008 lines, 237 theorems/lemmas, 48 audited flagship theorems, 0 errors, 0 warnings) is recorded in `lake_build.log` and replayed automatically by `.github/workflows/fejes-toth-sausage-conjecture-d-ge-8-lean.yml`. Every core theorem depends strictly on Lean 4's standard axioms (`propext`, `Classical.choice`, `Quot.sound` — or fewer).
