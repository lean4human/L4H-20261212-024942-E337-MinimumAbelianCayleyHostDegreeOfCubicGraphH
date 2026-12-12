# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Minimum abelian Cayley host degree of the cubic graph H

## Original statement

    Determine the minimum degree $\rho_{\mathrm{ab}}(H)$ of a finite abelian Cayley graph containing $H$ as an induced subgraph. The source gives $6\leq \rho_{\mathrm{ab}}(H)\leq 8$.
    
    Give the exact integer $d$ in $\{6,7,8\}$, exhibit a host of degree $d$, and prove that every finite abelian Cayley host of $H$ has degree at least $d$.

## Source or original work

    Rigobert Fokam Souop and Laurent Bitjoka, Degree deficiency, rigidity and a spectral obstruction for induced embeddings into abelian Cayley graphs, arXiv:2611.38617v1 (28 November 2026). Section Eight, Problem One, the subquestion on the minimum host degree of the cubic graph H.

## Definitions and assumptions

    To form $J$, take the complete graph on vertices $a,b,c,d$ and subdivide the edge $cd$ by a new vertex $s$. The graph $H$ consists of three disjoint copies of $J$ and a common vertex $z$, joined in each copy only to its subdivision vertex.
    
    A host $\operatorname{Cay}(\Gamma,S)$ uses a finite abelian group $\Gamma$ written additively and a connection set $S\subseteq\Gamma\setminus\{0\}$ with $S=-S$. An induced embedding is an injection $\lambda\colon V(H)\to\Gamma$ such that for every pair of distinct vertices $u,v$, they are adjacent in $H$ if and only if $\lambda(u)-\lambda(v)\in S$. The host has degree $|S|$. The minimum ranges over all finite abelian group orders, and the host may be disconnected.
