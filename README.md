# Exact Dilute Ground-State Energy and Contact Law for Square-Lattice Moat-Band Bosons

This standalone Lean 4.36.0 formalization proves the canonical thermodynamic
limit, the exact three-term dilute ground-state energy expansion, coupling
contrasts, and universal finite-volume on-site pair-density (contact)
asymptotics for two-dimensional square-lattice bosons in a single moat band
$\varepsilon_\gamma(q) = \gamma(\cos q_1 + \cos q_2 - 1)^2$ ($\gamma > 0$)
with either untruncated finite on-site repulsion $u = U_0/\gamma > 0$ or the
hard-core constraint ($n_x \le 1$, $1/u = 0$).

[Independent specification](Challenge.lean) · [Proofs](Solution.lean) ·
[Theorem index](docs/Theorems.md) · [Proof guide](docs/Proof.md) ·
[Verification](docs/Verification.md) · [Metadata](formalization.yaml) ·
[Citation](CITATION.cff)

## Model and order of limits

On a periodic square lattice $\Lambda_L = (\mathbb{Z}/L\mathbb{Z})^2$ of side
length $L \ge 1$ and volume $V_L = L^2$ ([`Site`](Challenge.lean#L160),
[`volume`](Challenge.lean#L168)), bosonic occupation configurations
$m : \Lambda_L \to \mathbb{N}$ ([`Occ`](Challenge.lean#L88)) carry no fixed
upper occupation cutoff in the finite-repulsion sector, and states are finitely
supported complex amplitudes $\psi : \mathbb{N}^{\Lambda_L} \to \mathbb{C}$
([`Wave`](Challenge.lean#L90)) with the standard $\ell^2$ inner product
([`pairing`](Challenge.lean#L45)). The site annihilation operator $a_x$
([`ann`](Challenge.lean#L98)) acts with the usual bosonic factor
$\sqrt{m(x) + 1}$.

In position space, the signed five-point kinetic stencil
([`stencil`](Challenge.lean#L199), [`ga`](Challenge.lean#L203)) is

$$
g(a)_x = \frac{1}{2}\bigl(a_{x+e_1} + a_{x-e_1} + a_{x+e_2} + a_{x-e_2}\bigr) - a_x,
$$

whose Fourier symbol on crystal momenta $q_k = (2\pi k_1/L, 2\pi k_2/L)$
([`Spec.q`](Challenge.lean#L246)) is $g(q) = \cos q_1 + \cos q_2 - 1$
([`g`](Challenge.lean#L154)), giving single-particle band energy
$\varepsilon_\gamma(q) = \gamma g(q)^2$ ([`dispersion`](Challenge.lean#L157)).
Its zero set $\mathcal{M} = \{q \in [-\pi,\pi]^2 : g(q) = 0\}$
([`Contour.curve`](Challenge.lean#L285)) forms a closed one-dimensional moat in
the Brillouin zone. With normalized Fourier annihilators
$a_k = L^{-1}\sum_x e^{-2\pi i (k_1 x_1 + k_2 x_2)/L} a_x$
([`Spec.ak`](Challenge.lean#L241)), the dimensionless quadratic form
([`form`](Challenge.lean#L212)) is

$$
\mathcal{E}_u(\psi) = \sum_{x \in \Lambda_L} \lVert g(a)_x \psi \rVert^2 + \frac{u_{\mathrm{str}}}{2} \sum_{x \in \Lambda_L} \lVert a_x^2 \psi \rVert^2,
$$

where the interaction type [`Repulsion`](Challenge.lean#L138) comprises both
finite strictly positive couplings $u > 0$ ($u_{\mathrm{str}} = u$, arbitrary
occupations allowed) and the hard-core sector ($u = \infty$,
$u_{\mathrm{str}} = 0$, $u^{-1} = 0$, site occupations restricted to
$m(x) \le 1$ via [`Allowed`](Challenge.lean#L176) and
[`Fits`](Challenge.lean#L180)). The canonical ground-state energy
$E_u(L, N)$ ([`ground`](Challenge.lean#L221)) is the infimum of
$\mathcal{E}_u(\psi)$ over all normalized $N$-particle states
([`State`](Challenge.lean#L189)), with per-site energy $E_u(L, N)/L^2$
([`box`](Challenge.lean#L225); the dummy value `box u 0 N = 0` at $L = 0$ is
never sampled on the tail of a thermodynamic sequence).

The limit order is strictly sequential:
1. For each fixed density $n \in (0, 1)$, take the canonical thermodynamic
   limit $L \to \infty$ and $N/L^2 \to n$ along arbitrary sequences, yielding a
   unique energy per site $e_u(n) = \gamma e_u^{\mathrm{red}}(n)$
   ([`reduced`](Challenge.lean#L232), [`energy`](Challenge.lean#L236),
   [`Spec.Bulk`](Challenge.lean#L264),
   [`Spec.Thermodynamic`](Challenge.lean#L270)).
2. Take the dilute limit $n \downarrow 0$ afterward at fixed $u \in (0, \infty]$.

## Main results

Write $\ell = \log(1/n)$ ([`ell`](Challenge.lean#L278)),
$T = \ell + \log\ell$ ([`twiceLog`](Challenge.lean#L438)),
$E_0(n) = n^{5/2}/\sqrt{T}$ ([`E₀`](Challenge.lean#L440)),
$E_1(n) = E_0(n)/T$ ([`E₁`](Challenge.lean#L442)), and
$s(n) = n^{5/2}/\ell^{3/2}$ ([`Contact.scale`](Challenge.lean#L523)).

**1. Contour geometry and variational constants.**
The moat $\mathcal{M}$ is covered by eight pairwise-disjoint open symmetry arcs
([`Contour.arc`](Challenge.lean#L306)) parametrized by $z \in (0, 1)$ via
$\cos q_{\min} = z^4/2$, carrying the Brillouin-zone coarea measure
$d\omega = ds / ((2\pi)^2 \lvert \nabla g(q) \rvert)$
([`Contour.omega`](Challenge.lean#L330)). Relative to the reference momentum
$Q = (\pi/2, 0)$ ([`LZ.Q`](Challenge.lean#L354)), the two-body crossing
Jacobian is $J(q) = \lvert \sin q_2 \rvert$ ([`Contour.J`](Challenge.lean#L312))
and the angular cost is $c(q) = 4\pi J(q)$
([`Contour.cost`](Challenge.lean#L314)). Both $c(q)^{-1/2}$ and $c(q)^{1/2}$
are integrable with respect to $d\omega$ and define strictly positive constants
([`contour_constants`](Challenge.lean#L557)):

$$
\mathcal{I} = \pi \int_{\mathcal{M}} c(q)^{-1/2} \thinspace d\omega(q) > 0,
\qquad
C_D = \frac{\pi}{2\mathcal{I}^2} \int_{\mathcal{M}} c(q)^{1/2} \thinspace d\omega(q) > 0.
$$

With normal Lorentzian profile $Z_q(t) = c(q)/(t^2 + c(q))$
([`LZ.Z`](Challenge.lean#L377)), the truncated Brillouin-zone average of the
inverse two-body energy $h_2(Q - q, k) = g(k)^2 + g(Q - q - k)^2$ minus
$\log(1/a)/(\pi J(q))$ converges as $a \downarrow 0$ to a finite limit $R(q)$
for every $q \in \mathcal{M}$ with $J(q) > 0$
([`Spec.LZ1`](Challenge.lean#L453)). For every displacement $D \in \mathbb{R}^2$,
the shifted normal response integrals $K(D) > 0$ and $N(D)$ converge with
optimal displacement profile $d^*(D) = -N(D)/K(D) \in [-2, 0]$
([`Spec.LZ2`](Challenge.lean#L458)), and the two chart integrands defining
$\mathcal{B}_1$ and the pointwise-subtracted integral $\mathcal{B}_2$ are
absolutely integrable ([`Spec.LZ3`](Challenge.lean#L465)), defining the
$u$-independent constant $\mathcal{B} = \mathcal{B}_1 + \mathcal{B}_2$
([`LZ.B`](Challenge.lean#L430)) and the coupling-dependent shift
([`Bstar`](Challenge.lean#L435))

$$
B_u^* = \frac{2\mathcal{B}}{\mathcal{I}} + \frac{\mathcal{I} C_D}{u}.
$$

**2. Exact three-term dilute ground-state energy expansion.**
For every fixed coupling $u \in (0, \infty]$, there exists a $\gamma$-independent
remainder $r_u(n) \to 0$ as $n \downarrow 0$ such that on a single small-density
neighborhood the radicand $T + B_u^* + r_u(n)$ is strictly positive and,
simultaneously for all $\gamma > 0$ ([`energy_expansion`](Challenge.lean#L563),
[`mk`](Challenge.lean#L548)),

$$
e_u(n) = \frac{\gamma n^{5/2}}{\mathcal{I}\sqrt{\ell + \log\ell + 2\mathcal{B}/\mathcal{I} + \mathcal{I} C_D/u + r_u(n)}}.
$$

Equivalently, at the additive scale $E_1(n)$
([`additive`](Challenge.lean#L570)),

$$
\lim_{n \downarrow 0} \frac{e_u(n)/\gamma - E_0(n)/\mathcal{I}}{E_1(n)}
  = -\frac{\mathcal{B}}{\mathcal{I}^2} - \frac{C_D}{2u}.
$$

Both the leading amplitude $\gamma/\mathcal{I}$ and the iterated logarithm
$\log\ell$ are independent of $u$; the interaction strength enters for the
first time at third order solely through the linear $1/u$ term.

**3. Coupling contrasts and universal finite-volume on-site pair density.**
For every $\gamma > 0$ and any two fixed couplings $u, v \in (0, \infty]$
([`af14`](Challenge.lean#L573)),

$$
\lim_{n \downarrow 0} \frac{e_v(n) - e_u(n)}{\gamma n^{5/2}/\ell^{3/2}}
  = \frac{C_D}{2}\left(\frac{1}{u} - \frac{1}{v}\right).
$$

For every fixed finite repulsion $u > 0$ and every family of finite-volume
ground states $\psi_{n,L,N}$ attaining $E_u(L, N)$ (allowing arbitrary selection
across degenerate ground spaces), the per-site ordered-pair density
$L^{-2}\sum_x \lVert a_x^2 \psi_{n,L,N} \rVert^2$ divided by $s(n)$ converges
to $C_D/u^2$ along the sequential thermodynamic-then-dilute filter
[`Contact.dilute`](Challenge.lean#L507) ([`af3`](Challenge.lean#L576)):

$$
\lim_{n \downarrow 0} \limsup_{L \to \infty, \thinspace N/L^2 \to n}
  \left\lvert
    \frac{L^{-2}\sum_x \langle n_x(n_x - 1)\rangle}{n^{5/2}/\ell^{3/2}}
    - \frac{C_D}{u^2}
  \right\rvert
  = 0.
$$

**Scope boundaries.** These theorems establish the canonical ground-state
energy expansion and site-averaged ordered-pair density in the sequential
thermodynamic-then-dilute limit. They make no claim of uniformity across
$u \downarrow 0$, differentiability of $e_u(n)$ in density or coupling
(pressure, chemical potential, or supporting slopes), or the presence or
absence of Bose–Einstein condensation, fragmentation, or a Bose-metal phase.

## The eight comparison targets

All 8 comparison targets listed in [`comparator.json`](comparator.json) are
stated independently in [`Challenge.lean`](Challenge.lean) (importing only 17
Mathlib modules) and proved from first principles in
[`Solution.lean`](Solution.lean) (which never imports `Challenge.lean`). See
[`docs/Theorems.md`](docs/Theorems.md) for the complete line-anchored index
including additional public theorems in `Solution.lean`.

| Target in `comparator.json` | Statement in `Challenge.lean` | Summary |
| --- | --- | --- |
| `Moat.canonical_mk` | [`Challenge.lean#L545`](Challenge.lean#L545) | Finite-volume variational attainment and Fourier dispersion (`Spec.FiniteModel`), unique canonical thermodynamic limit for $0 < n < 1$ (`Spec.Thermodynamic`), and `Spec.MK` |
| `Moat.mk` | [`Challenge.lean#L548`](Challenge.lean#L548) | Unconditional convergence of all coefficient integrals (`Spec.LZ1`–`Spec.LZ3`), eventual positivity of $e_u(n)$, and residual convergence to $B_u^*$ for all $\gamma > 0$ and all $u \in (0, \infty]$ |
| `Moat.canonical_limit` | [`Challenge.lean#L551`](Challenge.lean#L551) | Physical per-site energy convergence $\gamma E_u(L_j, N_j)/L_j^2 \to e_u(n)$ along every canonical sequence $L_j \to \infty$, $N_j/L_j^2 \to n \in (0, 1)$ |
| `Moat.contour_constants` | [`Challenge.lean#L557`](Challenge.lean#L557) | Arc integrability of $c(q)^{\mp 1/2}$ with respect to $d\omega$ and strict positivity $\mathcal{I} > 0$, $C_D > 0$ |
| `Moat.energy_expansion` | [`Challenge.lean#L563`](Challenge.lean#L563) | Inverse-square-root formula with a $\gamma$-independent remainder $r_u(n) \to 0$ and strictly positive radicand for each fixed $u$ |
| `Moat.additive` | [`Challenge.lean#L570`](Challenge.lean#L570) | Exact additive expansion $(e_u(n)/\gamma - E_0(n)/\mathcal{I})/E_1(n) \to -\mathcal{B}/\mathcal{I}^2 - C_D/(2u)$ |
| `Moat.af14` | [`Challenge.lean#L573`](Challenge.lean#L573) | Coupling contrast $(e_v(n) - e_u(n))/(\gamma s(n)) \to (C_D/2)(1/u - 1/v)$ for any two fixed couplings $u, v \in (0, \infty]$ |
| `Moat.af3` | [`Challenge.lean#L576`](Challenge.lean#L576) | Universal sequential limit $C_D/u^2$ for the normalized site-averaged ordered-pair density across arbitrary families of finite-volume ground states |

## Proof architecture

The proof is organized across [`Solution.lean`](Solution.lean),
[`Spec.lean`](Spec.lean), and 2,247 Lean `module` files under
[`Moat/`](Moat/) (all 2,249 reachable from `Solution.lean`, with zero unused
files):

1. **Finite model, canonical limit, and global bounds.** Translated boundary
   cuts with surface cost $100 N/L$ pack disjoint boxes to prove the unique
   canonical thermodynamic limit ([`Moat/Cut.lean`](Moat/Cut.lean),
   [`Moat/Tile.lean`](Moat/Tile.lean), [`Moat/Thermo.lean`](Moat/Thermo.lean)).
   Dyadic shell telescoping gives the finite-volume cubic lower bound
   $`n_L^3 L^2 \le (823296 + 8/u)\mathcal{E}_u(\psi)`$
   ([`Moat/CubicLower.lean`](Moat/CubicLower.lean)), while hard-core cluster
   ansatze give the uniform $n^{5/2}$ and $n^{5/2}/\sqrt{\ell}$ upper bounds
   and the $1 + 54/u$ strong-repulsion comparison
   ([`Moat/PowerUpper.lean`](Moat/PowerUpper.lean),
   [`Moat/LogUpper.lean`](Moat/LogUpper.lean),
   [`Moat/Repulsion.lean`](Moat/Repulsion.lean)).
2. **Moat geometry and dual variational constant.** Quartic eight-arc
   parametrization cancels the axial $J(q)^{-1/2}$ singularity pointwise
   ([`Moat/Constants.lean`](Moat/Constants.lean)). Sublevel-set area estimates
   establish $R(q)$ and its logarithmic bound
   ([`Moat/FiniteIntegrals.lean`](Moat/FiniteIntegrals.lean)), and pointwise
   completion of the square characterizes $`\mathcal{B} = \mathcal{B}_1 + \mathcal{B}_2`$
   simultaneously over smooth off-axis displacement profiles $d$ and
   exchange-symmetric transfer fields $\beta$
   ([`Moat/TransferSquare.lean`](Moat/TransferSquare.lean),
   [`Moat/BalanceValue.lean`](Moat/BalanceValue.lean)).
3. **Sharp multi-body upper bound.** Solving the lattice massive two- and
   three-body auxiliary problem, assembling a symmetric four-body tensor, and
   transporting into canonical boxes matches $`c_u = -\mathcal{B}/\mathcal{I}^2 - C_D/(2u)`$
   from above for every $u \in (0, \infty]$
   ([`Moat/LarchAttain.lean`](Moat/LarchAttain.lean),
   [`Moat/FourBillResult.lean`](Moat/FourBillResult.lean),
   [`Moat/BoughTransport.lean`](Moat/BoughTransport.lean),
   [`Moat/CanopyResult.lean`](Moat/CanopyResult.lean)).
4. **Iterated-logarithm bounds and hard-core lower bound.** Normal-fiber
   localization establishes the universal iterated logarithm and $O(1)$
   residual ([`Moat/SecondResult.lean`](Moat/SecondResult.lean)), and coupling
   canonical trimer and quartet channels to $(d, \beta)$ closes the exact
   constant $-\mathcal{B}/\mathcal{I}^2$ for hard-core bosons
   ([`Moat/MallowResult.lean`](Moat/MallowResult.lean),
   [`Moat/CarawayHard.lean`](Moat/CarawayHard.lean)).
5. **Finite-repulsion compression and universal contact limit.** Splitting an
   arbitrary untruncated $N$-particle state $\psi$ by its multiply-occupied-site
   tag $j(x) = m(x)\mathbf{1}_{\{m(x)\ge 2\}}$ extracts an $M$-particle
   hard-core state $\phi$, defect set $\lvert S \rvert \le N - M$, and contact
   field $D_x$ (whose components outside $S$ are hard-core and occupied at $x$)
   satisfying
   $`\sum_k g(q_k)^2 \lVert a_k\phi + \widehat{D}(k)\rVert^2 + b\sum_x \lVert D_x\rVert^2 + \mu(N - M) \le \mathcal{E}_u(\psi)`$
   for $b + \mu \le u/2$ ([`Moat/NettleSelect.lean`](Moat/NettleSelect.lean)).
   Optimizing $b = u/2 - \xi$, $\mu = \xi \downarrow 0$ yields the exact
   $-C_D/(2u)$ shift ([`Moat/QuincePick.lean`](Moat/QuincePick.lean),
   [`Moat/QuinceLower.lean`](Moat/QuinceLower.lean),
   [`Moat/SharpAdditive.lean`](Moat/SharpAdditive.lean),
   [`Moat/EnergyExpansion.lean`](Moat/EnergyExpansion.lean)), and finite-volume
   variational secants deduce `Moat.af3`
   ([`Moat/Secants.lean`](Moat/Secants.lean),
   [`Moat/Partitions.lean`](Moat/Partitions.lean)).

See [`docs/Proof.md`](docs/Proof.md) for the stage-by-stage mathematical guide.

## Repository layout

- [`Challenge.lean`](Challenge.lean) — self-contained Mathlib-only specification of all supporting definitions and the 8 comparison targets (578 lines, 23,914 bytes).
- [`Solution.lean`](Solution.lean) — public proof entry point importing `Spec.lean` and `Moat/` and proving all 8 comparison targets plus 9 auxiliary public theorems.
- [`Spec.lean`](Spec.lean) and [`Moat/`](Moat/) — 2,248 proof and definition modules, all reachable from `Solution.lean`.
- [`comparator.json`](comparator.json), [`formalization.yaml`](formalization.yaml), [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE), [`NOTICE`](NOTICE) — Palomar Registry configuration, v0.4 metadata, citation metadata, verbatim Apache-2.0 license, and attribution notice.
- [`scripts/`](scripts/) — offline static and manifest check (`check.py`), build and comparison driver (`verify.sh`), and dual-kernel Lake Comparator runner (`compare.sh`).
- [`docs/`](docs/) — theorem index ([`Theorems.md`](docs/Theorems.md)), proof guide ([`Proof.md`](docs/Proof.md)), verification report ([`Verification.md`](docs/Verification.md)), and archived Linux verification logs ([`docs/verification/`](docs/verification/)).

## Verification and reproduction

This repository pins Lean `v4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
and Mathlib `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) via
[`lean-toolchain`](lean-toolchain), [`lakefile.toml`](lakefile.toml), and
[`lake-manifest.json`](lake-manifest.json). On a fresh Linux checkout with
unprivileged Bubblewrap support and `CON_RON` pointing to the pinned `con-ron`
binary (`v4.37.0-rc2`, Linux SHA-256
`ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de`), run:

```sh
python3 -B scripts/check.py --manifest
lake exe cache get
VERIFY_JOBS=4 ./scripts/verify.sh
```

Building `Challenge.lean` emits eight expected `sorry` warnings at the
comparison slots; all 2,249 `Solution` modules contain zero `sorry` and depend
only on `[propext, Classical.choice, Quot.sound]`. Full measured Linux build,
Comparator, `con-ron` (66,414 declarations accepted in 19.21 s), advisory
NanoDa (24.97 s), Verso render (65.41 s, 73 files), and 7,483-module modular
`con-ron` (543,318 declarations) records are documented in
[`docs/Verification.md`](docs/Verification.md).

## Background references

The following works provide the physical and mathematical-physics background
for moat-band bosons, dilute two-dimensional Bose gases, and contact relations.
No theorem or numerical constant from any external work is assumed in the Lean
proofs:

* **S. Gopalakrishnan, A. Lamacraft, and P. M. Goldbart (2011)**, *Universal
  phase structure of dilute Bose gases with Rashba spin-orbit coupling*, Phys.
  Rev. A **84**, 061604(R) ([DOI](https://doi.org/10.1103/PhysRevA.84.061604)).
* **T. A. Sedrakyan, A. Kamenev, and L. I. Glazman (2012)**, *Composite fermion
  state of spin-orbit-coupled bosons*, Phys. Rev. A **86**, 063639
  ([DOI](https://doi.org/10.1103/PhysRevA.86.063639)).
* **T. A. Sedrakyan, L. I. Glazman, and A. Kamenev (2014)**, *Absence of Bose
  condensation on lattices with moat bands*, Phys. Rev. B **89**, 201112(R)
  ([DOI](https://doi.org/10.1103/PhysRevB.89.201112)).
* **T. A. Sedrakyan, V. M. Galitski, and A. Kamenev (2015)**, *Statistical
  transmutation in Floquet driven optical lattices*, Phys. Rev. Lett. **115**,
  195301 ([DOI](https://doi.org/10.1103/PhysRevLett.115.195301)).
* **M. Schick (1971)**, *Two-dimensional system of hard-core bosons*, Phys.
  Rev. A **3**, 1067–1073 ([DOI](https://doi.org/10.1103/PhysRevA.3.1067)).
* **E. H. Lieb and J. Yngvason (2001)**, *The ground state energy of a dilute
  two-dimensional Bose gas*, J. Stat. Phys. **103**, 509–526
  ([DOI](https://doi.org/10.1023/A:1010337215241)).
* **C. Mora and Y. Castin (2009)**, *Ground state energy of the two-dimensional
  weakly interacting Bose gas: first correction beyond Bogoliubov theory*,
  Phys. Rev. Lett. **102**, 180404
  ([DOI](https://doi.org/10.1103/PhysRevLett.102.180404)).
* **S. Fournais, T. Girardot, L. Junge, L. Morin, and M. Olivieri (2024)**,
  *The ground state energy of a two-dimensional Bose gas*, Commun. Math. Phys.
  **405**, 59 ([DOI](https://doi.org/10.1007/s00220-023-04907-2)).
* **S. Tan (2008)**, *Energetics of a strongly correlated Fermi gas*, Ann.
  Phys. **323**, 2952–2970
  ([DOI](https://doi.org/10.1016/j.aop.2008.03.004)).
* **F. Werner and Y. Castin (2012)**, *General relations for quantum gases in
  two and three dimensions. II. Bosons and mixtures*, Phys. Rev. A **86**,
  053633 ([DOI](https://doi.org/10.1103/PhysRevA.86.053633)).

## Provenance, licensing, and Palomar preflight

This standalone Lean 4.36.0 repository is authored and maintained by Kou Misaki
(Sakana AI, [ORCID 0009-0002-7439-7066](https://orcid.org/0009-0002-7439-7066))
and released under the [Apache License, Version 2.0](LICENSE) (see also
[NOTICE](NOTICE)). Under the author's research direction and specification
review, OpenAI Codex contributed substantially to mathematical proof
development, Lean implementation, documentation, and automated verification.
The recorded checks in [`docs/Verification.md`](docs/Verification.md)
constitute a local self-assessment and do not constitute independent human peer
review or registry acceptance.

Citation metadata is provided in [`CITATION.cff`](CITATION.cff), and
[`formalization.yaml`](formalization.yaml) follows Palomar's v0.4 layout. The
manual GitHub Actions workflow
[`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml)
invokes `PalomarRegistry/PalomarSubmission` on `palomar-standard-v1` to run a
mechanical preflight prior to registry submission (which requires the
repository to be public).
