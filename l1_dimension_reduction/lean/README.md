# Dimension reduction in L₁ via local Hilbert maps

This Lean 4 formalization proves the two dimension bounds in
[Dimension reduction in L₁ via local Hilbert maps](../paper/L1-Dimension-Reduction-Two-Bounds.pdf)
([LaTeX](../paper/L1-Dimension-Reduction-Two-Bounds.tex),
[bibliography](../paper/L1-Dimension-Reduction-Two-Bounds.bib)).

- **Theorem 1.1 and Corollary 1.2** give distortion $O(\sqrt{\log k})$ in
  $O(n/k+\log n)$ coordinates, or $O(ne^{-cD^2}+\log n)$ coordinates at distortion $D$.
- **Proposition 1.3** gives the comparison from earlier work, with distortion
  $O(\log k)$ in the same dimension, or $O(ne^{-D/C_1}+\log n)$ coordinates at distortion $D$.

Both estimates at prescribed distortion hold for sufficiently large $D$.
The [sharpness argument](../paper/L1-Dimension-Reduction-Two-Bounds.pdf#page=6)
for Lemma 2.2 at the end of Section 3 is outside the formalization.

`import DimensionReduction` brings the four theorems below into scope in
the `L1DR` namespace. Each proves an upper bound on the minimum dimension
and shows that this minimum is attained.

## Statements and constants (Section 1)

The input is an $n$-element subset of Mathlib's `MeasureTheory.Lp ℝ 1 μ`
for an arbitrary measure space. Both maps take values in
`PiLp 1 (fun _ : Fin m => ℝ)`. Lean proves their existence noncomputably.
For $2\le k\le n$, their [common dimension](DimensionReduction/Dimension.lean#L26) is

$$
m=36\lfloor n/k\rfloor+\lceil1024\log n\rceil
\le 36n/k+1026\log n.
$$

Logarithms are natural. The scale is included in each map, so (1.1) reads
$d(x,y)\le \lVert F(x)-F(y)\rVert_1\le Dd(x,y)$ for every pair of input points.

Lean uses $C_2$ for the paper's $C$ and $C_1$ for the comparison constant.
The rank bounds use the common dimension above. The last column gives the
dimension after choosing $k$ as a function of $D$.

| [Paper](../paper/L1-Dimension-Reduction-Two-Bounds.pdf#page=1) | At rank $k$ | At distortion $D$ | Upper bound on $m_1(n,D)$ |
| --- | --- | --- | --- |
| Theorem 1.1 and Corollary 1.2 | [`rank_II`](DimensionReduction/Bounds.lean#L33) at $C_2\sqrt{\log k}$ | [`bound_II`](DimensionReduction/Bounds.lean#L79) for $D\ge C_2$ | $72n\exp(-c_2D^2)+1098\log n$ |
| Proposition 1.3 | [`rank_I`](DimensionReduction/Bounds.lean#L27) at $C_1\log k$ | [`bound_I`](DimensionReduction/Bounds.lean#L69) for $D\ge C_1$ | $72n\exp(-c_1D)+1098\log n$ |

The [distortion constants](DimensionReduction/Dimension.lean#L74) are
$C_1=13824$ and $C_2=500012\cdot 2^{36}$. Lean checks that
[both are at least two](DimensionReduction/Dimension.lean#L78-L79). The
[exponents](DimensionReduction/Bounds.lean#L65) use $c_1=C_1^{-1}$ and $c_2=C_2^{-2}$.

[`Fits n m D`](DimensionReduction/Dimension.lean#L18) means that dimension
$m$ works for every such set in the chosen universe of measure spaces.
The constants are uniform in that universe.
[`m₁ n D`](DimensionReduction/Dimension.lean#L24) takes the infimum in the
natural numbers. [`minimum_at_rank`](DimensionReduction/Bounds.lean#L20)
bounds this minimum by $36n/k+1026\log n$ for either construction.
[`convert_rank`](DimensionReduction/Bounds.lean#L40) uses
$k=\min(n,\lfloor\exp(c_jD^j)\rfloor)$ to exhibit a feasible dimension and
prove that the infimum itself works in the stated range.

## Where to find each argument

All names below are in the `L1DR` namespace. The Lean proofs share the net,
its embedding and the final combination. Each construction supplies its
own way of lifting the net embedding to the full set in [`of_net`](DimensionReduction/Dimension.lean#L39).

### Common construction (Sections 2.1–2.2)

| Paper | Lean proof |
| --- | --- |
| [(2.1)](../paper/L1-Dimension-Reduction-Two-Bounds.pdf#page=2)–[(2.2) and (2.6)](../paper/L1-Dimension-Reduction-Two-Bounds.pdf#page=3) | [`Rank`](DimensionReduction/Net.lean#L55) counts the center and allows ties. [`Rank.lip`](DimensionReduction/Net.lean#L94) and [`Rank.net`](DimensionReduction/Net.lean#L101) control the radii and the representatives. [`trunc` and `LocalMap`](DimensionReduction/Basic.lean#L57) specify the local lower bound. |
| [(2.3)](../paper/L1-Dimension-Reduction-Two-Bounds.pdf#page=3) | [`cutsOfL1`](DimensionReduction/Cuts.lean#L140) integrates the widths of threshold cuts. [`Cuts.root_sq`](DimensionReduction/Basic.lean#L86) realizes their sum as squared Hilbert distance. |
| [(2.4)](../paper/L1-Dimension-Reduction-Two-Bounds.pdf#page=3) | [`Cuts.sparse`](DimensionReduction/SparseCuts.lean#L28) applies [`BSS.Frame.sparsify`](DimensionReduction/Sparsify.lean#L118) using the [two barriers](DimensionReduction/Barrier.lean) and [rank-one update](DimensionReduction/BarrierStep.lean). |
| [(2.8)](../paper/L1-Dimension-Reduction-Two-Bounds.pdf#page=3) | [`Projection.hilbert_to_l1`](DimensionReduction/Projection.lean#L194) uses [sign moments](DimensionReduction/Signs.lean#L112) and [finite averages](DimensionReduction/Average.lean) to select [the projection rows](DimensionReduction/Projection.lean#L99). |
| [Lemma 2.1 and (2.5)](../paper/L1-Dimension-Reduction-Two-Bounds.pdf#page=3) | [`combine`](DimensionReduction/Combine.lean#L26) adds the two coordinate blocks. [`net_metric`](DimensionReduction/Combine.lean#L62) bounds the error of the representative labels. [`Target.dist_l1`](DimensionReduction/Basic.lean#L19) identifies the coordinate sum with Mathlib's distance. |

### Proposition 1.3 · Logarithmic distortion (Section 2.3)

[Section 2.3](../paper/L1-Dimension-Reduction-Two-Bounds.pdf#page=4)
applies Lemmas 2.8 and 2.9 of [Charikar, Makarychev and
Makarychev](https://konstantin.makarychev.net/pdf/LocalGlobal.pdf#page=9)
with subset size $s=\lceil n/k\rceil$ and rank $q=\lceil n/s\rceil\le k$.
It removes ties by a limit. In Lean, [`construction_I`](DimensionReduction/Dimension.lean#L85)
uses two inputs to Lemma 2.1 proved directly at rank $k$, allowing ties.
Write $\ell=\lceil 2\log k\rceil+1$.

- For (2.7), [`CMM.long`](DimensionReduction/Representative.lean#L52)
  averages the representative labels with
  [normalized powers](DimensionReduction/PowerWeights.lean#L132).
  At net distortion two this gives $A=16$ and $B=1344\ell$.
- For (2.6), [`CMM.short`](DimensionReduction/Bourgain.lean#L141) integrates the
  separation obtained by [sampling subsets](DimensionReduction/Sampling.lean#L102),
  giving $L=20\ell$.

### Theorem 1.1 · Square-root distortion (Sections 2.4, 3 and 4)

[`construction_II`](DimensionReduction/Dimension.lean#L98) uses one Hilbert map
both to separate nearby points and to smooth the representative labels.
[`Rank.local_hilbert`](DimensionReduction/Local.lean#L160) supplies
[Lemma 2.2](../paper/L1-Dimension-Reduction-Two-Bounds.pdf#page=4).
[Section 3](../paper/L1-Dimension-Reduction-Two-Bounds.pdf#page=4)
applies random zero sets to a Hilbert realization of the
square root of the metric. The formal proof uses cuts,
a finite set of scales and random signs to prove the same inequalities
for the required inputs.

1. [`Cuts.sphere`](DimensionReduction/Sphere.lean#L63) produces unit vectors
   from cuts. [`compress`](DimensionReduction/Net.lean#L119) limits the
   number of vectors in a small ball.
2. [`Signs.variance_max`](DimensionReduction/Variance.lean#L102) and
   [`Signs.osc_second`](DimensionReduction/Oscillation.lean#L67) control
   the [average of local maxima](DimensionReduction/MaxAverage.lean#L87).
3. [`FixedScale.of_sphere`](DimensionReduction/Scale.lean#L112) constructs
   each block. [`Rank.piece_cost`](DimensionReduction/ScaleBudget.lean#L163)
   bounds its squared cost by a difference that
   [telescopes over the scales](DimensionReduction/Local.lean#L51).

In Lemma 4.3, one choice of stopping weights gives the endpoint estimate
(4.6) for every start while the energy of the Hilbert map controls the cost
in (4.5). This keeps the displacement in Lemma 2.3 independent of $L$.
The paper uses Sion's minimax theorem in Lemma 4.1.
Lean derives the weights by minimization, keeps the factor $K$ throughout,
uses ordered pairs and averages the two weights on each short edge.
[`Short`](DimensionReduction/Localization.lean#L22) uses (4.1) even on the
diagonal, where the squared distance contributes zero.

| Paper | Lean proof |
| --- | --- |
| [Lemma 2.3 and Section 2.4](../paper/L1-Dimension-Reduction-Two-Bounds.pdf#page=4) | [`Target.smoothing`](DimensionReduction/Smoothing.lean#L25) smooths the labels in their original target. [`extend_net`](DimensionReduction/Smoothing.lean#L56) invokes Lemma 2.1. |
| [Lemma 4.1 and (4.2)](../paper/L1-Dimension-Reduction-Two-Bounds.pdf#page=7) | [`feasible`](DimensionReduction/Feasibility.lean#L60) and [`Target.Constraints.simultaneous`](DimensionReduction/Constraints.lean#L162) convert [`Target.weighted`](DimensionReduction/Weighted.lean#L36) to simultaneous inequalities by minimizing squared positive residuals. |
| [Lemma 4.2](../paper/L1-Dimension-Reduction-Two-Bounds.pdf#page=8) | [`Walk.cotype`](DimensionReduction/Cotype.lean#L104) proves the needed target estimate using [threshold labels](DimensionReduction/Labels.lean#L99) and a [cubic remainder bound](DimensionReduction/Cubic.lean#L100). [`Walk.expect`](DimensionReduction/Walk.lean#L99) represents the endpoint law by a linear system. |
| [Lemma 4.3](../paper/L1-Dimension-Reduction-Two-Bounds.pdf#page=9) | [`Graph.minimizing`](DimensionReduction/Energy.lean#L108) supplies the energy minimizer. [`Graph.stopped_walk`](DimensionReduction/Localization.lean#L155) chooses the stopping weights (4.7). [`Walk.barrier_floor`](DimensionReduction/Localization.lean#L30) proves (4.8) for the [comparison inside a ball](DimensionReduction/Localization.lean#L83) using [`Walk.compare_on`](DimensionReduction/Walk.lean#L54). |

## Verify the proofs

From `l1_dimension_reduction/` run

```sh
./lean/check.sh --paranoid
```

The paranoid check requires Linux with
[Bubblewrap](https://github.com/containers/bubblewrap) (`bwrap`) installed and
permitted to create a sandbox. Use `./lean/check.sh` for the build and axiom
audit alone. From this directory (`lean/`), use `./check.sh --paranoid`
or `./check.sh`.

[`check.sh`](check.sh) installs Elan if necessary, runs
[Lean 4.35.0](lean-toolchain), downloads the dependencies pinned in
[`lake-manifest.json`](lake-manifest.json) and fetches the Mathlib cache.
The first run needs network access, Bash, Git, curl and standard Unix
tools. The installer leaves the shell profile and default Lean toolchain
unchanged. Build products and dependencies live under the ignored `.lake/`.

Both modes treat build warnings as errors. The script prints the axioms
of the [four results](check.sh#L31-L34) and audits the transitive axioms of
**every declaration in every local Lean module**. A file outside the
[import graph](DimensionReduction.lean), an unsafe or partial declaration,
`sorryAx` (including `sorry` and `admit`), or any axiom beyond `propext`,
`Quot.sound` and `Classical.choice` fails the check.

With `--paranoid`, `leanexport` exports all local declarations and their
dependencies. The script collects the names from Lean's module data and
runs `lake check --paranoid --from-export` on the temporary export. All six
checkers must accept it, including Lean's default and paranoid kernels,
Lean4Lean, nanoda, con-leche and con-ron.

## Build the paper

From this directory, with a TeX distribution containing the AMS packages,
BibTeX and `latexmk`, run

```sh
cd ../paper
latexmk -pdf L1-Dimension-Reduction-Two-Bounds.tex
```
