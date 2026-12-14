# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Dramburg’s question on injectivity of the tangent map of a split ideal

## Original statement

    Let $k$ be any field, and let $A=\bigoplus_{i\in\mathbb{Z}}A_i$ be a locally finite, standard graded, semiconnected unital $k$-algebra, allowing noncommutative multiplication. Let $J$ be a two-sided ideal split with respect to this grading. Write $q_J:A\to A/J$ for the quotient map and $\iota_0:A_0\hookrightarrow A$ for the inclusion, and set $\pi_J=(q_J\circ\iota_0)^{-1}\circ q_J$, with values viewed in $A_0\subseteq A$. Consider the tangent map
    
    $$
    \overline{\psi}_J:A_1\longrightarrow J/J^2,\qquad m\longmapsto (m-\pi_J(m))+J^2
    $$
    
    Proposition 4.5 shows that this is a surjective $A_0$-bimodule map. Must it also be injective for every such $A$ and $J$? For the positive-degree ideal $A_+=\bigoplus_{i>0}A_i$, standard grading gives $A_+/A_+^2\cong A_1$. By local finiteness and surjectivity, the question is equivalent to asking whether $\dim_k(J/J^2)=\dim_k(A_+/A_+^2)$ always holds.
    
    Proposition 4.7 treats the case of another locally finite, standard graded, semiconnected $k$-algebra $B=\bigoplus_{i\in\mathbb{Z}}B_i$ with positive-degree ideal $B_+=\bigoplus_{i>0}B_i$ and an isomorphism $\phi:A\to B$ of the underlying $k$-algebras. Then $I=\phi^{-1}(B_+)$ and $K=\phi(A_+)$ are split ideals in $A$ and $B$, respectively. By applying the surjectivity argument in both directions, the paper obtains the bimodule isomorphisms $\overline{\psi}_I:A_1\to I/I^2$ and $\overline{\psi}_K:B_1\to K/K^2$ over $A_0$ and $B_0$, respectively.

## Source or original work

    Darius Dramburg, Isomorphisms of graded semiconnected algebras, arXiv:2609.03288v1 (2026). DOI 10.48550/arXiv.2609.03288. §4, Remark 4.6(2), printed p. 5 (PDF p. 5), immediately after Proposition 4.5. See also Definition 1.1 (p. 1), Definitions 4.1 and 4.3 (p. 4), Proposition 4.5 (p. 5), and Proposition 4.7 (p. 6).

## Definitions and assumptions

    Semiconnected means $A_i=0$ for $i<0$ and $A_0$ is a semisimple ring. Standard graded means $A_0\cup A_1$ generates $A$ as a $k$-algebra. Local finiteness means $\dim_k A_i<\infty$ for every $i\in\mathbb{Z}$. The split hypothesis means $q_J\circ\iota_0$ is a $k$-algebra isomorphism and allows $J$ to be nonhomogeneous. Here $J^2$ is the square of the ideal, and $\ker\pi_J=J$ gives $m-\pi_J(m)\in J$.
