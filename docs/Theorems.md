# Theorem and Specification Index

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Verification](Verification.md)

This index lists the eight Palomar comparison targets in
[`comparator.json`](../comparator.json), the core specification definitions in
[`Challenge.lean`](../Challenge.lean), and the additional public theorems
exposed by [`Solution.lean`](../Solution.lean).

## Comparison targets (`comparator.json`)

| # | Declaration | Challenge line | Proof location | Mathematical statement |
| ---: | --- | --- | --- | --- |
| 1 | `Moat.canonical_mk` | [`Challenge.lean#L545`](../Challenge.lean#L545) | [`Solution.lean#L379`](../Solution.lean#L379) | Conjunction of `Spec.FiniteModel`, `Spec.Thermodynamic`, and `Spec.MK`. |
| 2 | `Moat.mk` | [`Challenge.lean#L548`](../Challenge.lean#L548) | [`Solution.lean#L371`](../Solution.lean#L371) | Unconditional integral convergence (`Spec.LZ1`, `Spec.LZ2`, `Spec.LZ3`) and `Spec.MK1 γ u` for all $\gamma > 0$ and $u \in (0, \infty]$. |
| 3 | `Moat.canonical_limit` | [`Challenge.lean#L551`](../Challenge.lean#L551) | [`Solution.lean#L323`](../Solution.lean#L323) | Convergence $\gamma E_u(L_j, N_j)/L_j^2 \to e_u(n)$ for every sequence $L_j \to \infty$, $N_j/L_j^2 \to n \in (0, 1)$. |
| 4 | `Moat.contour_constants` | [`Challenge.lean#L557`](../Challenge.lean#L557) | [`Solution.lean#L346`](../Solution.lean#L346) | Arc integrability of $c(q)^{-1/2}$ and $c(q)^{1/2}$ along $\mathcal{M}$ and strict positivity $\mathcal{I} > 0$, $C_D > 0$. |
| 5 | `Moat.energy_expansion` | [`Challenge.lean#L563`](../Challenge.lean#L563) | [`Moat/EnergyExpansion.lean#L19`](../Moat/EnergyExpansion.lean#L19) | Existence of a $\gamma$-independent remainder $r_u(n) \to 0$ with strictly positive radicand $T + B_u^* + r_u(n) > 0$ and $e_u(n) = \gamma n^{5/2}/(\mathcal{I}\sqrt{T + B_u^* + r_u(n)})$ for all $\gamma > 0$. |
| 6 | `Moat.additive` | [`Challenge.lean#L570`](../Challenge.lean#L570) | [`Moat/SharpAdditive.lean#L20`](../Moat/SharpAdditive.lean#L20) | Additive expansion $(e_u(n)/\gamma - E_0(n)/\mathcal{I})/E_1(n) \to -\mathcal{B}/\mathcal{I}^2 - C_D/(2u)$. |
| 7 | `Moat.af14` | [`Challenge.lean#L573`](../Challenge.lean#L573) | [`Moat/SharpAdditive.lean#L26`](../Moat/SharpAdditive.lean#L26) | Coupling contrast $(e_v(n) - e_u(n))/(\gamma s(n)) \to (C_D/2)(1/u - 1/v)$ for all $u, v \in (0, \infty]$. |
| 8 | `Moat.af3` | [`Challenge.lean#L576`](../Challenge.lean#L576) | [`Solution.lean#L376`](../Solution.lean#L376) | Universal sequential limit $C_D/u^2$ for the normalized site-averaged ordered-pair density across arbitrary families of finite-volume ground states at every finite $u > 0$. |

## Core specification definitions in `Challenge.lean`

| Category | Key declarations and line anchors |
| --- | --- |
| Fock space and operators | [`pairing`](../Challenge.lean#L45), [`Occ`](../Challenge.lean#L88), [`Wave`](../Challenge.lean#L90), [`ann`](../Challenge.lean#L98), [`number`](../Challenge.lean#L114), [`Fixed`](../Challenge.lean#L117) |
| Lattice Hamiltonian and energy | [`Repulsion`](../Challenge.lean#L138), [`g`](../Challenge.lean#L154), [`dispersion`](../Challenge.lean#L157), [`Site`](../Challenge.lean#L160), [`State`](../Challenge.lean#L189), [`stencil`](../Challenge.lean#L199), [`kinetic`](../Challenge.lean#L209), [`pairs`](../Challenge.lean#L184), [`form`](../Challenge.lean#L212), [`ground`](../Challenge.lean#L221), [`box`](../Challenge.lean#L225), [`reduced`](../Challenge.lean#L232), [`energy`](../Challenge.lean#L236) |
| Finite-model and bulk specs | [`Spec.ak`](../Challenge.lean#L241), [`Spec.q`](../Challenge.lean#L246), [`Spec.FiniteModel`](../Challenge.lean#L251), [`Spec.Bulk`](../Challenge.lean#L264), [`Spec.Thermodynamic`](../Challenge.lean#L270) |
| Moat contour and constants | [`Contour.curve`](../Challenge.lean#L285), [`Contour.arc`](../Challenge.lean#L306), [`Contour.J`](../Challenge.lean#L312), [`Contour.cost`](../Challenge.lean#L314), [`Contour.density`](../Challenge.lean#L325), [`Contour.omega`](../Challenge.lean#L330), [`Contour.phaseI`](../Challenge.lean#L338), [`Contour.contactD`](../Challenge.lean#L341), [`Contour.radial`](../Challenge.lean#L344) |
| Scattering and response integrals | [`LZ.Q`](../Challenge.lean#L354), [`LZ.h₂`](../Challenge.lean#L359), [`LZ.finitePart`](../Challenge.lean#L366), [`LZ.R`](../Challenge.lean#L370), [`LZ.kRow`](../Challenge.lean#L387), [`LZ.nRow`](../Challenge.lean#L389), [`LZ.K`](../Challenge.lean#L391), [`LZ.N`](../Challenge.lean#L393), [`LZ.dStar`](../Challenge.lean#L395), [`LZ.difference`](../Challenge.lean#L403), [`LZ.B₁`](../Challenge.lean#L426), [`LZ.B₂`](../Challenge.lean#L428), [`LZ.B`](../Challenge.lean#L430), [`Bstar`](../Challenge.lean#L435) |
| Dilute and contact specs | [`Spec.LZ1`](../Challenge.lean#L453), [`Spec.LZ2`](../Challenge.lean#L458), [`Spec.LZ3`](../Challenge.lean#L465), [`Spec.AF14`](../Challenge.lean#L469), [`Spec.Additive`](../Challenge.lean#L474), [`Spec.MK1`](../Challenge.lean#L479), [`Spec.MK`](../Challenge.lean#L484), [`Contact.dilute`](../Challenge.lean#L507), [`Contact.response`](../Challenge.lean#L526), [`Spec.AF3`](../Challenge.lean#L534) |

## Additional public theorems in `Solution.lean`

Beyond the eight comparison targets in `comparator.json`, `Solution.lean`
exposes the following proved theorems (not compared against `Challenge.lean`
but verified in the same `Solution` closure):

| Declaration | Location | Summary |
| --- | --- | --- |
| `Moat.finite_model` | [`Solution.lean#L315`](../Solution.lean#L315) | Finite-volume variational attainment, Parseval mass identity, and momentum-space energy form. |
| `Moat.thermodynamic_limit` | [`Solution.lean#L321`](../Solution.lean#L321) | Existence and uniqueness of `Spec.Bulk u n e` for every $u \in (0, \infty]$ and $n \in (0, 1)$. |
| `Moat.all_state_lower` | [`Solution.lean#L329`](../Solution.lean#L329) | Finite-volume cubic lower bound $n_L^3 L^2 \le (823296 + 8/u)\mathcal{E}_u(\psi)$ for every state with $0 < n_L \le 1$ and $n_L L \ge 32$. |
| `Moat.positive_energy` | [`Solution.lean#L335`](../Solution.lean#L335) | Strict positivity $0 < \gamma n^3 / (823296 + 8/u) \le e_u(n)$ for all $n \in (0, 1)$. |
| `Moat.upper_five_halves` | [`Solution.lean#L341`](../Solution.lean#L341) | Global five-halves upper bound $e_u(n) \le 10^{29}\gamma n^{5/2}$ for all $n \in (0, 1)$. |
| `Moat.mk_iff_hard_and_difference` | [`Solution.lean#L353`](../Solution.lean#L353) | Reduction of `Spec.MK` to hard-core `Spec.Additive` and coupling contrasts `Spec.AF14`. |
| `Moat.leading_iff_residual` | [`Solution.lean#L357`](../Solution.lean#L357) | Equivalence of leading order $e_u(n)/(\gamma n^{5/2}/\sqrt{\ell}) \to 1/\mathcal{I}$ with $\mathcal{R}_{\gamma,u}(n)/\ell \to 0$. |
| `Moat.mk_of_hard_and_contact` | [`Solution.lean#L362`](../Solution.lean#L362) | Alternative sufficiency criterion deducing `Spec.MK` from hard-core `Additive`, `AF3`, and force control. |
| `Moat.contact_of_mk` | [`Solution.lean#L366`](../Solution.lean#L366) | Deduction of universal pair-density asymptotics `Spec.AF3` from `Spec.MK` via variational secants. |
