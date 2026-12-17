# Hadamard-Dilation Generalized Matrix Functions

Companion verification and formalization repository for:

> **Hadamard-Dilation Generalized Matrix Functions: Complete Linear-Character Classification, Higher-Degree Constructions, and Refutation of Merris's Oppenheim Conjecture**
> Author: Lluis Eriksson (2026)

## Main Results

1. **Theorem 1 (Complete All-$n$ Linear-Character Classification, Zhang 2016 Question 7):** For every $n \ge 1$, every subgroup $H \le S_n$, and every linear character $\chi: H \to \mathbb{C}^\times$, $d_\chi^H$ is Hadamard-dilation on the correlation elliptope $\mathcal{C}_n$ if and only if it satisfies the full Oppenheim inequality on $\mathcal{H}_n^+$, if and only if $H = \prod_{s=1}^t \Delta_{m_s}(S_{k_s})$ acts diagonally on pairwise disjoint families of equal-sized blocks with $\chi = \bigotimes_{s=1}^t \operatorname{sgn}$.
2. **Theorem 2 (Higher-Degree Constructions and Complete All-Degree Classification for $n \le 4$):** Closure under disjoint direct products and diagonal embeddings, an infinite affine-group family $(\operatorname{AGL}_1(\mathbb{F}_{2^q}), \chi)$ of irreducible degree $2^q - 1$ ($q \ge 2$), and complete classification of all $13$ irreducible pairs in $S_3$ ($5$ passing, $8$ refuted) and all $95$ irreducible pairs across the $30$ subgroups of $S_4$ ($23$ passing, $72$ refuted).
3. **Theorem 3 (Refutation of Merris's 1987 Oppenheim Conjecture for All $k \ge 5$):** Exact block-diagonal hook immanant identity $d_k(\bigoplus_{i=1}^r J_{a_i}) = (\prod_{i=1}^r a_i!)\binom{r-1}{n-k}$, refuting Merris's (1987) conjecture ($2 \le k \le n/2$) at $n = 2k$ via $A = I_{2k}$, $B = J_{k-1} \oplus I_{k+1}$ for every $k \ge 5$, and proving a quadratic dimension threshold $n = \Omega(k^2)$.
4. **Theorem 4 (Infinitesimal Spectral SDP Certificate and Direct 2-Block Fischer Proof for $d_2$, $n \ge 4$):** Positive semidefiniteness of the complex Hermitian sensitivity matrix $L_2(A) \succeq 0$ for every $A \in \mathcal{C}_n$ ($A \succ 0, n \ge 4$) via a discrete anti-monotone potential identity, together with a direct 6-line 2-block Fischer proof for $d_2$.

## Verification Layers

| Layer | Command | Scope |
|---|---|---|
| Layer 1 (Zero-float AST & exact $\mathbb{Q}/\mathbb{Q}(i)/\mathbb{Q}(\omega_3)$) | `python verify/check_ast.py && python verify/verify_zero_float.py` | Exhaustive EMO check for $S_1\dots S_5$, all 13/95 irreducible pairs of $S_3/S_4$, wreath products, $\operatorname{AGL}_1(\mathbb{F}_8)$, Merris $k=5\dots 50$, exact rational $L_2(A)$ and 2-block Fischer checks |
| Layer 2 (50-digit `mpmath`) | `python verify/hp_check.py` | 50-digit complex correlation tests for Theorems 1, 2, 3, and 4 (`HP_ALL_PASS`) |
| Layer 3 (`pytest -W error`) | `pytest -W error -v` | Unit tests and adversarial negative controls |
| Layer 4 (Lean 4.36.0 `Init`-only) | `cd lean && lake build HadamardDilation && lake env lean -DwarningAsError=true AuditAxioms.lean` | Universal all-$k$/all-$n$/all-$q$ algebraic, combinatorial, and inductive cores (standard axioms $\subseteq \{\texttt{propext}, \texttt{Quot.sound}\}$) |
| Layer 5 (LaTeX PDF) | `paper/main.tex` / `paper/main.pdf` | Self-contained manuscript with complete rational certificate appendix |

## License

MIT License. Copyright (c) 2026 Lluis Eriksson.
