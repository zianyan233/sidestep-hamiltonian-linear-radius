# Audit of the linear-radius reduction

**Verdict.** The reduction gives NP-hardness for the two-sided search problem at
$\lfloor N/60000\rfloor$ edits. It does not determine the best coefficient. The
audit found one rounding problem in the *cited upper-bound argument*, not in
the lower bound: the direct path-completion branch can cost one edge too many.
Theorem 2 of Bonnet still holds, with the correction below.

The baseline was [commit 336c66f](https://github.com/zianyan233/sidestep-hamiltonian-linear-radius/tree/336c66f26c8fa860d8a960ded794d1db28c688d3).
The three original Lean sources are unchanged. Line numbers below refer to the
revised files.

## 1. Which search problem?

[Bonnet, ESA 2026](https://drops.dagstuhl.de/storage/00lipics/lipics-vol388-esa2026/html/LIPIcs.ESA.2026.73.html),
§1 (definition, metrics, and hardness) and §3 (first paragraph), fixes these
conventions:

* The size of a graph instance is its **vertex count**. The distance is infinite
  for different labelled vertex sets; otherwise it is the cardinality of the
  symmetric difference of the undirected edge sets.
* On input $G$, return $(F,C)$ for a Hamiltonian cycle $C$ of $F$ or
  $(F,\mathrm{nil})$ if $F$ has no Hamiltonian cycle. **Both** branches may
  change $G$, including mixtures of insertions and deletions. A negative tag
  is not a certificate that the input graph is negative.
* Hardness for this function problem means polynomial-time Turing hardness.
  On the promised inputs here, **every** legal reply has the correct tag, so
  one query suffices. Checking a purported proof of non-Hamiltonicity is
  neither needed nor assumed.

See [paper, lines 69–75](paper/main.tex#L69-L75). For the exact Lean
specialization, take the ordered label type to be the entire finite vertex
set, for example $\mathrm{Fin}(N)$, partitioned into old vertices $S$ and new
vertices $U$. Extend the simple old adjacency table $H$ by false outside
$S\times S$. The simple join overrides all off-diagonal pairs touching $U$.

1. [Linear.lean, lines 14–28](lean/Linear.lean#L14-L28) enforces a false
   diagonal and symmetry for the simple join. The internal padded diagonal
   used by [Join.lean, lines 38–45](lean/Join.lean#L38-L45) costs no edits:
   [Linear.lean, lines 30–69](lean/Linear.lean#L30-L69) pads both tables alike
   and proves that nontrivial cyclic listings never use the diagonal.
2. The internal edit relation only requires a cover. In
   [Audit.lean, lines 16–35](lean/Audit.lean#L16-L35) each actual undirected
   edge is stored exactly once as $(x,y)$ with $x<y$. The literal edge-set
   symmetric difference covers both orientations of every change by
   symmetry; a pair with $x=y$ cannot change. Thus no factor of two is
   charged to the edit budget.
3. [Join.lean, lines 22–36](lean/Join.lean#L22-L36) counts the closing edge
   and requires a permutation of exactly the requested vertices. Rotate any
   cycle to the chosen old anchor $a$; the cyclic adjacencies are unchanged.
   The graph orders at issue are at least three. No convention about a
   two-vertex walk being a cycle is needed.
4. [Audit.lean, lines 37–48](lean/Audit.lean#L37-L48) specializes the
   [combined implication](lean/Linear.lean#L84-L112) to simple graphs,
   the full vertex set, exact integer thresholds and the actual edit count.
   The applicability to either tag follows from existence or nonexistence
   of a cycle, not from a one-sided promise about allowable edits.

## 2. The external hardness input

The relevant source is **not** a cubic graphic-TSP ratio. Karpinski and
Schmied, [journal version, §3, pp. 652–653](https://www.numdam.org/item/RO_2015__49_4_651_0.pdf#page=2),
describe the symmetric complete instance by an undirected graph of length-one
edges; every other distinct pair costs two. Use the explicit promise in the
[proof of Theorem 8.1, p. 659](https://www.numdam.org/item/RO_2015__49_4_651_0.pdf#page=9),
equivalently [preprint, proof of Theorem 8, p. 9](https://arxiv.org/pdf/1304.6800#page=9).
The later sections on subcubic and cubic cases are not required. No degree
or regularity condition is imposed by our reduction. The explicit promise,
not merely an inapproximability ratio, supplies the two costs.

In the source proof write $w$ for the original variable count, $2\gamma$
for the equation count and $\nu=b\gamma$ after $b$ copies of every equation.
This parameter is known to the composing reduction; the Sidestep solver need
not infer it from a graph. Take $\varepsilon=\tau=1/8$. After unused variables
are discarded, $w\leq6\gamma$, so any sufficiently large fixed even $b\geq176$
allows $3(w+1)+1\leq\tau\nu$ for $\gamma\geq1$. This replication is constant,
not an input-dependent approximation demand.

The source YES cost is at most
$534\nu+3(w+1)-1+\varepsilon\nu\leq(534+1/4)\nu$.
The NO cost is at least
$534\nu+3(w+1)-1+(1-\varepsilon)\nu\geq(535-1/4)\nu$.
For integer costs the cutoffs are therefore
$A=\lfloor2137\nu/4\rfloor$ and $B=\lceil2139\nu/4\rceil$.
This is the source theorem applied with slack, not a new proof of its
gadgets. See [paper, lines 113–128](paper/main.tex#L113-L128).

## 3. Join, edits and integer margins

A cyclic listing on $m$ old vertices has cost $m$ plus the number of missing
adjacencies. The exact tests for short and long tours are
[Linear.lean, lines 71–77](lean/Linear.lean#L71-L77).

* **Small and easy branches** ([paper, lines 130–135](paper/main.tex#L130-L135)).
  Every cost lies in $[m,2m]$. Thus $m>A$ excludes YES, and $2m\leq A$
  excludes NO since $A<B$. For $m<20000$, enumerating all listings has
  a constant size bound. The triangle and the edgeless three-vertex graph
  have radius zero. Only the two promised sides must be distinguished.
* **Nontrivial branch** ([paper, lines 137–152](paper/main.tex#L137-L152);
  [Radius.lean, lines 5–32](lean/Radius.lean#L5-L32)). Put $t=A-m$,
  $d=\lfloor m/20000\rfloor$, $k=t+4d+1$, $N=m+k$. We have $0\leq t\leq m$,
  $4d<m$ and $4d+1\leq m$, so $N\leq3m$. The allowed edit radius
  $\lfloor N/60000\rfloor$ is at most $d$; $d$ is an auxiliary upper bound,
  not the radius defined on the source. Rounding only increases the gap:

$$
 B-A\geq \nu/2\geq 2m/2137\geq m/1070>7m/20000\geq 6d+1 .
$$

* **YES** ([paper, lines 87–97](paper/main.tex#L87-L97);
  [Join.lean, lines 278–320](lean/Join.lean#L278-L320)).
  At most $2d$ marked endpoints can start additional holes. At least
  $k-2d\geq t+2d$ unmarked new vertices remain, so all holes can be
  bridged. The cycle always has at least $m>4d$ positions; at most $4d$
  positions touch any marked endpoint. An untouched position therefore
  exists for each remaining insertion, including a damaged new vertex.
  Only one endpoint of a pair has to be unmarked to guarantee its survival.
* **NO** ([paper, lines 99–106](paper/main.tex#L99-L106);
  [Join.lean, lines 335–385](lean/Join.lean#L335-L385)).
  Shortcutting each of $k$ new vertices costs at most one hole; undoing
  edits costs at most $2d$ further holes. Hence a cycle would give a tour
  of cost at most $m+k+2d=A+6d+1<B$, a contradiction.

The join takes $O(m^2)$ time. A polynomial-time algorithm at any eventually
smaller radius would also solve the hard radius: use it on all sufficiently
large inputs and enumerate at the finitely many smaller orders. This rules
out $o(N)$ and each fixed $0<c\leq1/60000$ for radius $\lfloor cN\rfloor$
unless $\mathsf P=\mathsf{NP}$. It does **not** rule out all positive
linear coefficients. See [paper, lines 154–163](paper/main.tex#L154-L163).

## 4. Integer-budget repair for the cited upper bound

In the opening paragraph of the proof of [Bonnet's Theorem 2, §3](https://drops.dagstuhl.de/storage/00lipics/lipics-vol388-esa2026/html/LIPIcs.ESA.2026.73.html),
a path on $h$ vertices is completed directly when $N-h<N/3$. The available
integer budget is $q=\lfloor N/3\rfloor$. Connecting the remaining vertices
in an arbitrary order and closing the cycle can require $N-h+1$ edges.

**Counterexample to this step only.** For $q\geq1$ and $r\in\{1,2\}$,
put $N=3q+r$ and $h=N-q$. Take the path $v_1,\ldots,v_h$ and attach $q$
extra leaves just to $v_2$. Neither endpoint extends, and $N-h=q<N/3$.
Removing $v_2$ leaves $q+2$ components: $v_1$, the tail beginning at $v_3$,
and the $q$ extra leaves. A Hamiltonian graph remains connected after
one vertex is removed, so at least $q+1$ new edges are needed. This is
attainable by appending the extra leaves to the path and closing the cycle.
The case $N=4$ is the claw. A negative Sidestep reply is still legal.

[Audit.lean, lines 70–147](lean/Audit.lean#L70-L147) proves the obstruction
for all $q,r$ above: deleting the anchor from a cyclic listing leaves a path;
each visited class beyond the first requires a missing adjacency. The labels
are zero-based, so the special vertex is 1. Since an undirected cyclic
ordering of at least three distinct vertices uses no edge twice, the number
of holes is exactly the number of additions needed for that ordering.

**Floor-safe algorithm.** For fewer than three vertices or a disconnected
graph, return the input with the negative tag. Otherwise grow a path until
neither endpoint has a neighbor outside it. Then $h\geq3$.

1. If $N-h+1\leq q$, append the outside vertices in any order and close
   the cycle, adding only missing edges. This includes the spanning case.
2. Otherwise $h\leq N-q\leq2q+2$, and at least one vertex lies outside.
   In the index set $\{1,\ldots,h-1\}$ take
   $L=\{i:v_1v_{i+1}\in E(G)\}$ and $R=\{i:v_iv_h\in E(G)\}$.
   Their cardinalities are the endpoint degrees because the path is
   maximal at both ends.
3. For any $i\in L\cap R$, traverse $v_1,\ldots,v_i$ and then
   $v_h,v_{h-1},\ldots,v_{i+1}$ and close at $v_1$. This is a cycle on
   the path vertices. By connectedness an outside vertex has an edge to it.
   Start with that edge and follow the cycle without closing it, producing
   a path of $h+1$ vertices. Resume greedy extension. No edit was spent.
4. If the sets are disjoint, the degree sum is at most $h-1\leq2q+1$.
   One endpoint therefore has degree at most $q$. Delete its incident
   edges and return the resulting graph with the negative tag.

Every restart increases the path length. The procedure takes polynomial
time and spends at most $q$ edits on either branch. The counting step is
[Audit.lean, lines 52–64](lean/Audit.lean#L52-L64), with indices shifted
down by one. The path operations and polynomial runtime are argued here,
not claimed as formalized. See also [paper, lines 165–177](paper/main.tex#L165-L177).

## 5. Verification boundary

The [pinned run](verification/lean-check.txt) uses Lean 4.25.0 and Mathlib
at revision 1ccd71f89cbbd82ae7d097723ce1722ca7b01c33. The
[compatibility run](verification/lean-check-4.33.1.txt) uses Lean 4.33.1
and Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474.
Both compile the same four source files with no nonstandard axioms in the
reported theorems. The external TSP hardness proof and the complexity
interpretation are not kernel-certified.

[The upper-bound checker](verification/verify_upper.py#L30-L128) tests
all 33,868 labelled graphs of orders 0 through 6. It checks both the edit
count and every output: direct permutation verification for a cycle,
exhaustive exclusion of cycles for a negative reply. A separate subset DP
checks the eight path-with-leaves examples for $1\leq q\leq4$ and both
nonzero residues. [Results](verification/upper-check.json). The finite
checks are regression tests, not a proof of the unbounded claims.
