# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Braunstein–Ghosh–Severini Conjecture 6.7 on the Star Maximum for Entanglement of Formation

## Original statement

    For every factorization $n=pq\ge 2$ into positive integers, take the product basis of $\mathbb{C}^p\otimes\mathbb{C}^q$ as the vertex labels. Among all connected simple graphs $G$ on this vertex set, the star $K_{1,n-1}$ centered at the first product-basis label maximizes entanglement of formation.
    $$
    \max_G E_F(\sigma(G))=E_F(\sigma(K_{1,n-1})).
    $$

## Source or original work

    Samuel L. Braunstein, Sibasish Ghosh, and Simone Severini, The laplacian of a graph as a density matrix: a basic combinatorial approach to separability of mixed states. arXiv:quant-ph/0406165v2 (9 October 2006). Annals of Combinatorics 10 (2006), DOI 10.1007/s00026-006-0289-3. §6, Conjecture 6.7, p. 18.

## Definitions and assumptions

    For a graph $G$ with at least one edge, write $L(G)=D(G)-A(G)$ for its combinatorial Laplacian, where $D(G)$ is the diagonal degree matrix and $A(G)$ is the adjacency matrix. Its density matrix is $\sigma(G)=L(G)/\operatorname{tr}L(G)$, with $\operatorname{tr}L(G)=\sum_{v\in V(G)}\deg_G(v)$. For a density matrix $\rho$ on the fixed product space, $E_F(\rho)$ is the infimum of $\sum_i w_i S(\operatorname{tr}_B(|\psi_i\rangle\langle\psi_i|))$ over finite decompositions $\rho=\sum_i w_i|\psi_i\rangle\langle\psi_i|$ into unit pure states $|\psi_i\rangle$, with $w_i\ge 0$ and $\sum_i w_i=1$. Here $S$ is von Neumann entropy in bits and $\operatorname{tr}_B$ traces out the second factor.
