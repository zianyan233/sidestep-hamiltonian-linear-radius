# Linear-radius hardness for Sidestep Hamiltonian Cycle

**Theorem.** It is NP-hard to solve Sidestep Hamiltonian Cycle under edge-edit distance with radius $\lfloor N/60000\rfloor$ on $N$ vertices. Together with Bonnet's polynomial-time result at $N/3$, this gives the linear order of growth, not the optimal coefficient.

## The search problem

Given a simple undirected graph $G$ on a fixed set of $N$ vertices, return a graph $F$ on the same vertices with $|E(F)\mathbin{\triangle} E(G)|\leq\lfloor N/60000\rfloor$. Also return a Hamiltonian cycle of $F$ if one exists, and **nil** otherwise. In particular, a positive answer need not give a cycle in the input graph. We force every legal output to have the same polarity on each side of a promise gap.

## The join lemma

Let $H$ have $m\geq3$ vertices. A *hole* of a cyclic listing is a consecutive pair that is not an edge, including the closing pair. Write $h(H)$ for the fewest holes in a cyclic listing of all vertices. Let $G=H\vee K_k$ be obtained by adjoining $k$ new vertices adjacent to one another and to every old vertex. Suppose $F$ differs from $G$ in at most $d$ undirected edges. Mark the endpoints of all changed pairs, at most $2d$ vertices in all.

**Completeness.** If $h(H)\leq t$, $m>4d$, and $k\geq t+4d$, then $F$ is Hamiltonian. Take an old listing with at most $t$ holes. Among its old adjacencies, at most $2d$ additional holes can arise: each such oriented slot starts at a marked vertex. At least $k-2d\geq t+2d$ new vertices are unmarked. Insert a distinct unmarked new vertex into each hole. This gives a cycle of length at least $m$. Insert the remaining new vertices one by one, including any that were marked. At every step at most $4d$ cyclic slots touch a marked vertex, so a slot with two unmarked endpoints exists. Both adjacencies needed to insert the next vertex in this slot survive. After the last insertion the cycle spans $F$.

**Soundness.** If $F$ is Hamiltonian, then $h(H)\leq k+2d$. In a Hamiltonian cycle of $F$, delete the new vertices from the cyclic listing, keeping all old vertices in order. At most $k$ resulting slots passed through nonempty runs of new vertices. An old slot not of this kind that is missing from $H$ must have been added by an edit, so its starting vertex is marked. This accounts for at most $2d$ further holes. These two estimates hold for *every* edit set, including mixtures of additions and deletions.

## From a symmetric traveling-salesman gap

We use the explicit gap in [Karpinski and Schmied, §8, proof of Theorem 8](https://arxiv.org/pdf/1304.6800#page=9). It is NP-hard to distinguish symmetric $(1,2)$-TSP instances admitting a tour of length at most $(534+\varepsilon')\nu$ from those whose every tour costs at least $(535-\varepsilon')\nu$, for arbitrarily small fixed positive $\varepsilon'$. Here $\nu$ is a positive integer computed in that reduction. For the weaker gap $\varepsilon'=1/4$, take $\varepsilon=\tau=1/8$ in the cited proof. With $w$ original variables, a constant replication makes $3(w+1)+1\leq\tau\nu$, so the YES cost is at most $(534+1/4)\nu$ and the NO cost at least $(535-1/4)\nu$. Set

$$
 A=\left\lfloor\frac{2137\nu}{4}\right\rfloor,\qquad
 B=\left\lceil\frac{2139\nu}{4}\right\rceil .
$$

Keep the weight-one edges as the graph $H$. Every tour has length $m$ plus its number of holes. If $m>A$ the instance cannot be YES; if $2m\leq A$ it cannot be NO. When $m<20000$ we may solve the instance exactly by enumeration, a constant-size exception. In these easy branches output a triangle for YES or an edgeless three-vertex graph for NO; the prescribed radius is zero in both cases.

Otherwise set

$$
 t=A-m,\quad d=\lfloor m/20000\rfloor,\quad
 k=t+4d+1,\quad N=m+k.
$$

Since $0\leq t\leq m$ and $m\geq20000$, we have $N\leq3m$, $\lfloor N/60000\rfloor\leq d$, and $m>4d$. Moreover,

$$
 B-A\geq\nu/2\geq m/1070>6d+1.
$$

The middle inequality follows from $m\leq A\leq2137\nu/4$. For the last one use $6d+1\leq7m/20000$ and $7\cdot1070<20000$.

If the TSP instance is YES, $h(H)\leq t$, so the join lemma guarantees a cycle in every legal output graph. If it is NO, then $h(H)\geq B-m>k+2d$, so the lemma rules out a cycle in every legal output graph. Constructing the join takes $O(m^2)$ time and introduces only linearly many vertices. A single call to the search problem, followed by checking the cycle-or-nil tag, distinguishes the source gap. This proves the theorem. In particular, unless $\mathsf P=\mathsf{NP}$, there is no polynomial-time algorithm at any fixed coefficient $0<c\leq 1/60000$, nor at radius $o(N)$. Eventual domination suffices: finitely many exceptional sizes can be solved exactly.

## Integer budget in the cited upper bound

Bonnet's Theorem 2 is valid, but its direct path-completion step needs rounding care: in $K_{1,3}$ a maximal path misses one vertex, so $1<4/3$, yet two additions are necessary. In a connected graph on $N\geq3$ vertices, set $q=\lfloor N/3\rfloor$. Grow a path of $h$ vertices until neither end extends, and complete directly only if $N-h+1\leq q$. Otherwise $h\leq N-q\leq 2q+2$. If the two endpoint-neighbor index sets in Claim 7 intersect, extend via the resulting cycle and repeat. If not, their sizes sum to at most $h-1\leq 2q+1$, so one endpoint can be isolated within budget. This correction is independent of the hardness proof. See the [audit](../AUDIT.md) for the full argument.

## Scope and sources

The Lean development proves both join implications and their composition with the integer inequalities on the nontrivial branch. The published TSP gap and the complexity-theoretic interpretation are external to Lean. The finite tests are separate checks, not the proof. This AI-assisted research note has not been peer reviewed.

- É. Bonnet, [Answering Related Questions](https://doi.org/10.4230/LIPIcs.ESA.2026.73), ESA 2026, Theorems 2–3 and Question 1.
- M. Karpinski and R. Schmied, [Approximation Hardness of Graphic TSP on Cubic Graphs](https://arxiv.org/abs/1304.6800), §8, specifically the general symmetric $(1,2)$-TSP construction used in the proof of Theorem 8.

