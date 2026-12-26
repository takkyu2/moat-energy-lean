# Mathematical Proof Guide

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Theorem index](Theorems.md) ·
[Verification](Verification.md)

This guide outlines the five stages of the formal proof in
[`Moat/`](../Moat/) leading to the eight comparison targets in
[`Challenge.lean`](../Challenge.lean) and [`Solution.lean`](../Solution.lean).

## Stage 1: Canonical model, thermodynamic limit, and global bounds

- **Fock space and Fourier dispersion.** [`Moat/Ket.lean`](../Moat/Ket.lean),
  [`Moat/Fock.lean`](../Moat/Fock.lean), [`Moat/Model.lean`](../Moat/Model.lean),
  and [`Moat/Fourier.lean`](../Moat/Fourier.lean) construct the untruncated
  bosonic Fock space on $\Lambda_L = (\mathbb{Z}/L\mathbb{Z})^2$, prove exact
  canonical commutation relations, establish compactness of each canonical unit
  sphere (`exists_ground`), and diagonalize the five-point kinetic stencil via
  Parseval's identity (`hamiltonian`, `finite_model`).
- **Translated cuts and box packing.** [`Moat/Cut.lean`](../Moat/Cut.lean)
  defines the nonnegative local kinetic saving $s_x(\psi)$ with
  $\sum_x s_x(\psi) = 25 N - T(\psi)$ and selects a translation cut incurring
  at most $100 N/L$ boundary energy (`cut_trial`).
  [`Moat/Tile.lean`](../Moat/Tile.lean) packs $p \le \lfloor K/L \rfloor^2$
  disjoint $L \times L$ boxes into $\Lambda_K$ and populates uncovered sites
  at energy cost at most $9$ per extra particle (`pack_ground`).
  [`Moat/Thermo.lean`](../Moat/Thermo.lean) deduces existence and sequence
  independence of the canonical thermodynamic limit $e_u(n)$ for all
  $n \in (0, 1)$, monotonicity in $u$, and vacuum-dilution sublinearity
  $e_u(n) \le (n/m) e_u(m)$ (`thermo`, `reduced_bulk`, `reduced_dilute`).
- **Non-asymptotic bounds.** [`Moat/Response.lean`](../Moat/Response.lean) and
  [`Moat/CubicLower.lean`](../Moat/CubicLower.lean) telescope a local
  two-annihilation test operator across dyadic momentum shells
  $`S_s \subset S_{4s} \subset \dots \subset \Lambda_L`$
  to prove the all-state lower bound
  $`n_L^3 L^2 \le (823296 + 8/u)\mathcal{E}_u(\psi)`$ (`cubic_form`,
  `energy_pos`). [`Moat/PowerUpper.lean`](../Moat/PowerUpper.lean) and
  [`Moat/LogUpper.lean`](../Moat/LogUpper.lean) construct hard-core exponential
  two- and three-body cluster trial states yielding $`e_u(n) \le 10^{29}\gamma n^{5/2}`$
  and $`e_u(n) \le 2.56 \times 10^{11}\gamma n^{5/2}/\sqrt{\ell}`$ for
  $\ell \ge 3000$. [`Moat/Repulsion.lean`](../Moat/Repulsion.lean) proves the
  strong-repulsion comparison $`e_\infty(n) \le (1 + 54/u) e_u(n)`$ for
  $n \in (0, 1/2)$ (`hard_comparison`).

## Stage 2: Moat contour geometry and dual variational constant

- **Eight-arc parametrization and constants.**
  [`Moat/Contour.lean`](../Moat/Contour.lean),
  [`Moat/Jacobian.lean`](../Moat/Jacobian.lean),
  [`Moat/Constants.lean`](../Moat/Constants.lean), and
  [`Moat/Radial.lean`](../Moat/Radial.lean) parametrize $\mathcal{M}$ by eight
  open arcs via $\cos q_{\min} = z^4/2$, verify the coarea identity
  $\rho(z) = \lvert\alpha_e'(z)\rvert / ((2\pi)^2\lvert\nabla g(\alpha_e(z))\rvert)$,
  cancel the axial $z/z$ singularity in $\rho(z) c(\alpha_e(z))^{-1/2}$
  (`cancel_axis`), prove $\mathcal{I} > 0$ and $C_D > 0$, and establish the
  normal Lorentzian identities $\int_\mathbb{R} (t^2 + c)^{-1} dt = \pi c^{-1/2}$
  and $\int_\mathbb{R} Z_q(t)^2 dt = (\pi/2)\sqrt{c(q)}$.
- **Two-body finite part and response integrals.**
  [`Moat/AreaError.lean`](../Moat/AreaError.lean),
  [`Moat/FinitePart.lean`](../Moat/FinitePart.lean), and
  [`Moat/FiniteIntegrals.lean`](../Moat/FiniteIntegrals.lean) prove sublevel-set
  area estimates for $h_2(Q - q, k)$ around the two transverse crossings
  $k = Q$ and $k = -q$, yielding convergence of the renormalized finite part
  $R(q)$ (`Spec.LZ1`) and the growth bound
  $\lvert R(q)\rvert \le C_R(1 + \lvert\log J(q)\rvert)/J(q)$.
  [`Moat/LZRows.lean`](../Moat/LZRows.lean) establishes `Spec.LZ2`:
  $0 < K(D) \le \mathcal{I}/2$, $0 \le N(D) \le 2 K(D)$, and
  $-2 \le d^*(D) = -N(D)/K(D) \le 0$.
  [`Moat/LZFirst.lean`](../Moat/LZFirst.lean) and
  [`Moat/LZSecond.lean`](../Moat/LZSecond.lean) establish absolute integrability
  of both chart integrands (`Spec.LZ3`).
- **Dual variational characterization.**
  [`Moat/TransferDomain.lean`](../Moat/TransferDomain.lean),
  [`Moat/TransferSquare.lean`](../Moat/TransferSquare.lean),
  [`Moat/TransferChart.lean`](../Moat/TransferChart.lean),
  [`Moat/TransferInf.lean`](../Moat/TransferInf.lean), and
  [`Moat/BalanceValue.lean`](../Moat/BalanceValue.lean) complete the square
  pointwise in both the displacement profile $d(D)$ and the exchange-symmetric
  transfer field $\beta(D, q, t)$ (invariant under
  $`(D, q, t) \mapsto (D, -q, t + \nabla g(q)\cdot D)`$). Theorem `Balance.both`
  produces, for every $\varepsilon > 0$, smooth compactly supported admissible
  fields $(d, \beta)$ satisfying
  $`\mathcal{B} \le \mathrm{price}(d) \le \mathcal{B}_1 + \mathrm{charge}(d, \beta) < \mathcal{B} + \varepsilon`$.

## Stage 3: Sharp multi-body upper bound

- [`Moat/Asymptotic.lean`](../Moat/Asymptotic.lean) and
  [`Moat/CanopyTangent.lean`](../Moat/CanopyTangent.lean) establish the
  algebraic equivalence between the additive coefficient $`A_{\gamma,u}(n)`$ and
  the inverse-square-root residual $`\mathcal{R}_{\gamma,u}(n)`$, together with
  the global tangent bound $`-2\mathcal{I} A_{\gamma,u}(n) \le \mathcal{R}_{\gamma,u}(n)`$.
- [`Moat/LarchAttain.lean`](../Moat/LarchAttain.lean) solves the lattice
  massive two- and three-body problem with a smooth off-axis profile
  $d \approx d^*$, achieving $S^4 w / \mathcal{I} + (c_v + \varepsilon) S^2 w^3$.
- [`Moat/FourBillResult.lean`](../Moat/FourBillResult.lean) constructs a fully
  symmetric four-body correlation tensor controlling occupation, single-stencil
  kinetic energy, double-stencil bending, and the sharp contact defect.
- [`Moat/BoughTransport.lean`](../Moat/BoughTransport.lean),
  [`Moat/CanopyHard.lean`](../Moat/CanopyHard.lean), and
  [`Moat/CanopyResult.lean`](../Moat/CanopyResult.lean) transport the
  multi-body trial state into canonical boxes and send the auxiliary hard-core
  projection coupling $v = 2(9 + c)$ to infinity, proving
  `sharp_additive_upper` and `sharp_residual_floor` for all $u \in (0, \infty]$.

## Stage 4: Iterated-logarithm bounds and hard-core lower bound

- [`Moat/SecondResult.lean`](../Moat/SecondResult.lean) proves the
  intermediate two-logarithm expansion and $O(1)$ residual bound (`LT1`, `LT2`,
  `loglog`) for every fixed $u \in (0, \infty]$.
- [`Moat/FloretCanonical.lean`](../Moat/FloretCanonical.lean),
  [`Moat/MallowJoin.lean`](../Moat/MallowJoin.lean),
  [`Moat/MallowResult.lean`](../Moat/MallowResult.lean),
  [`Moat/CarawayLower.lean`](../Moat/CarawayLower.lean), and
  [`Moat/CarawayHard.lean`](../Moat/CarawayHard.lean) localize canonical
  low-energy states onto normal momentum fibers around the eight moat arcs,
  couple the finite-volume trimer and quartet channels to a smooth admissible
  pair $(d, \beta)$ from `Balance.both`, and optimize over $(d, \beta)$ to
  close the exact hard-core limit $A_{\gamma,\infty}(n) \to -\mathcal{B}/\mathcal{I}^2$
  (`hard_additive`, `hard_mk1`).

## Stage 5: Finite-repulsion compression and universal pair density

- **Exact contact-field compression.**
  [`Moat/NettleLabels.lean`](../Moat/NettleLabels.lean),
  [`Moat/NettleEnergy.lean`](../Moat/NettleEnergy.lean), and
  [`Moat/NettleSelect.lean`](../Moat/NettleSelect.lean) split an arbitrary
  untruncated $N$-particle state $\psi$ by its multiply-occupied-site tag
  $j(x) = m(x)\mathbf{1}_{\{m(x)\ge 2\}}$ to extract a normalized $M$-particle
  hard-core state $\phi$, defect set $\lvert S \rvert \le N - M$, and contact
  field $D_x$ (hard-core and occupied at $x$ for $x \notin S$) preserving the
  kinetic cross term:
  $`\sum_k g(q_k)^2 \lVert a_k\phi + \widehat{D}(k) \rVert^2 + b\sum_x \lVert D_x \rVert^2 + \mu(N - M) \le \mathcal{E}_u(\psi)`$
  for all $b, \mu \ge 0$ with $b + \mu \le u/2$ (`Nettle.select`).
- **Sharp finite-coupling lower bound.**
  [`Moat/SpruceResult.lean`](../Moat/SpruceResult.lean),
  [`Moat/SeaweedResult.lean`](../Moat/SeaweedResult.lean),
  [`Moat/YuccaResult.lean`](../Moat/YuccaResult.lean),
  [`Moat/FigCanonical.lean`](../Moat/FigCanonical.lean),
  [`Moat/QuinceCanonical.lean`](../Moat/QuinceCanonical.lean),
  [`Moat/QuincePick.lean`](../Moat/QuincePick.lean), and
  [`Moat/QuinceLower.lean`](../Moat/QuinceLower.lean) evaluate the contact
  response against $`b\sum_x \lVert D_x \rVert^2`$ and choose $b = u/2 - \xi$,
  $\mu = \xi \downarrow 0$ (`Quince.pick`), recovering the exact coefficient
  shift $-C_D/(2u)$ (`sharp_additive_lower`).
- **Assembly and universal contact law.**
  [`Moat/SharpAdditive.lean`](../Moat/SharpAdditive.lean) and
  [`Moat/EnergyExpansion.lean`](../Moat/EnergyExpansion.lean) combine the sharp
  upper and lower bounds to prove `additive`, `af14`, `mk1`, and
  `energy_expansion`. Finally,
  [`Moat/DoubleLimit.lean`](../Moat/DoubleLimit.lean),
  [`Moat/Secants.lean`](../Moat/Secants.lean), and
  [`Moat/Partitions.lean`](../Moat/Partitions.lean) apply finite-volume
  variational secant bounds $`e_v(L, N) - e_u(L, N) \le \frac{v - u}{2}\rho_{\mathrm{pair}}(\psi_u)`$
  from above ($v \downarrow u$) and below ($v \uparrow u$) to prove `af3` and
  its equivalence with finite-coupling contrasts (`contact_iff_finite`).
