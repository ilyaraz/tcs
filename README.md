# AI-generated TCS results

This repository contains a number of AI-generated TCS results in the form of papers as well as Lean proofs.

## Why?

These days, it's quite easy to solve a math or TCS problem using state-of-the-art Large Language Model (LLM). Yet we still
see the benefits of releasing such results for the following reasons:
* The problems we are attempting to solve are dear to our hearts and we just really wanted to know the answers;
* In the pre-LLM era these results would easily be publishable in the top TCS conferences, and we are still fascinated
by the fact that the models are capable of producing such results fairly autonomously;
* It is interesting to explore the limits of publicly available models;
* Such results provide good synthetic training data for the next generation of LLMs.

We did not attempt to make the papers particularly readable aside from minor human editing, and the best strategy to engage
with the material in this repo might be to point an agent to it and ask it questions.

We do not claim any priority for these results and anyone is welcome to do whatever they want with them.

## Released results

* Dimension reduction for $n$ points in $\ell_1$ to $n / e^{\Omega(D^2)}$ dimensions for a (large) constant distortion $D > 1$.
The previous best bound was $n / \Omega(D)$ due to Andoni–Naor–Neiman.
[Paper](l1_dimension_reduction/paper/L1-Dimension-Reduction-Two-Bounds.pdf) · [Lean proofs](l1_dimension_reduction/lean/README.md)

## Upcoming releases

* Lower bound of $\log^{\Omega_D(\log \log \log n)} n$ for the number of linear measurements for a $D$-approximate linear sketch
for planar Earth Mover Distance (EMD) (again, $D > 1$ is a sufficiently large constant).
No nontrivial lower bound was known. The best known upper bound is
$n^{O(1 / D)}$ by Andoni–Do Ba–Indyk–Woodruff.
* $O(\log \log d)$-approximate nearest neighbor data structure for $n$-point datasets in
an arbitrary symmetric $d$-dimensional normed space with preprocessing time $n^{1.0001} \cdot d^{O(1)}$ and query time
$n^{0.0001} \cdot d^{O(1)}$. The previous best approximation was $O(\log^2 \log n \cdot \log \log d)$
by Andoni–Nguyen–Nikolov–Razenshteyn–Waingarten.
* Simplified version of the embedding of edit distance on $\lbrace 0, 1\rbrace^d$ into $\ell_1$ with distortion $2^{O(\sqrt{\log d \log \log d})}$,
which was shown before by Ostrovsky–Rabani.
* Better time-space trade-off for nearest neighbor search for **random** high-dimensional instances for $\ell_1$ and $\ell_2$
metrics that improves upon results of Andoni–Laarhoven–Razenshteyn–Waingarten and an appropriately generalized version of
McCauley’s result. The new data structure uses algebraic techniques that originate in the literature about locally decodable
codes (LDCs) and private information retrieval (PIR).
* Greatly simplified and arguably "practical" version of the algorithm of Andoni–Laarhoven–Razenshteyn–Waingarten
for time-space trade-offs for approximate nearest neighbor search for **worst-case** high-dimensional instances for $\ell_1$
and $\ell_2$ metrics.

## Related results

* $O_{\varepsilon}(\log d)$-approximate nearest neighbor data structure for $n$-point datasets in a general $d$-dimensional normed space with preprocessing time and space
$n^{1 + \varepsilon} \cdot d^{O(1)}$ and query time $n^{\varepsilon} \cdot d^{O(1)}$. The previous best
approximation in this regime was $e^{O(\log^{2/3} d \log^{1/3} \log d)}$ by Andoni–Naor–Nikolov–Razenshteyn–Waingarten. See
[here](https://github.com/thesasho/NNS-anynorm).
