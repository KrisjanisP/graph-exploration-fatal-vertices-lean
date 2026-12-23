# Online graph exploration with fatal vertices

Lean 4 proofs for the paper

> K. Petručeņa, *An Optimal Survival Strategy for Online Graph Exploration with Fatal Vertices*, [arXiv:2611.23540](https://arxiv.org/abs/2611.23540), version 3.

A walker explores a connected graph that it does not know. Some of the vertices are fatal: the walk ends when the walker enters one of them. At every safe vertex the walker learns the labels of the neighbours, but not which of them are fatal. How likely can the walker be to reach a given target, and how much of the graph can it expect to see?

The paper gives the best possible guarantees for graphs of bounded degree, for graphs with few cycles and for cacti. This repository contains complete formal proofs of its two main theorems and of the exact values for trees.

## The results

The graph $G$ has the vertices $0,\ldots,n-1$. The walk starts at the source $0$, and a set $C$ of $c\ge1$ other vertices is fatal. Let $K$ be the set of the vertices that can be reached from the source without entering $C$, and let $d$ be the number of edges between $K$ and $C$. The adversary chooses $G$ and $C$ in advance. It knows the strategy of the walker, but not its random choices.

**One strategy for all graphs.** There is a randomised depth-first search that visits each fixed vertex of $K$ with probability at least $2^{-d}$. It does not know $n$, $c$, $d$ or the class of graphs. Within $2|E(G)|$ moves it has visited all of $K$ or is captured. If the vertices have nonnegative rewards, it collects on average at least the fraction $2^{-d}$ of the total reward in $K$.

**No strategy has a better guarantee for all sizes.** Let $V_n$ be the best guarantee for the probability of reaching the target $n-1$ if the target belongs to $K$, and let $W_n$ be the best guarantee for the expected fraction of $K$ that the walker visits. For these two values the strategy may depend on $n$, on $c$ and on the class of graphs. Then

$$\inf_{n\ge c+2}V_n=\lim_{n\to\infty}V_n=2^{-D},\qquad \inf_{n\ge c+1}W_n=\lim_{n\to\infty}W_n=2^{-D},$$

where $D$ depends on the class:

| Class of graphs | $D$ |
| --- | --- |
| maximum degree at most $\Delta\ge3$ | $\Delta c$ |
| cycle rank at most $k$ | $c+k$ |
| both conditions | $\min\\{\Delta c,c+k\\}$ |
| cacti | $2c$ |
| cacti of cycle rank at most $k$ | $c+\min\\{c,k\\}$ |

The cycle rank $|E|-|V|+1$ of a connected graph is the number of its independent cycles. For cacti the value of $D$ stays the same if the maximum degree is also required to be at most $\Delta$, and everything remains true if only planar graphs are allowed. Moreover, $W_n\ge2^{-D}+(1-2^{-D})/(n-c)$ for every $n\ge c+1$, and $W_n-2^{-D}=O((\log n)/n)$. For a single $n$ the values can be greater than $2^{-D}$, and then a strategy that is made for this $n$ can be better than the depth-first search.

**Trees.** If only trees are allowed, then $V_n=2^{-c}$ for every $n\ge2c+2$. For one fatal vertex $W_n=\frac12+\frac1{2(n-1)}$ for every $n\ge2$.

## Where to find them

| Paper | Lean |
| --- | --- |
| Section 1.1: Definition 1.1, strategies, $V_n$, $W_n$ | all definitions in [`Model.lean`](FatalVertices/Model.lean) |
| Theorem 1.2, the strategy | `arrival_strategy` in [`Main.lean`](FatalVertices/Main.lean) |
| Theorem 1.2, the values, (a)-(e) | `arrival_optimal` in [`Main.lean`](FatalVertices/Main.lean) |
| Theorem 1.3, the strategy | `coverage_strategy` in [`Main.lean`](FatalVertices/Main.lean) |
| Theorem 1.3, the values, the bound for every $n$ and the rate | `coverage_optimal` in [`Main.lean`](FatalVertices/Main.lean) |
| Section 4.1, trees | `arrival_tree` in [`Trees.lean`](FatalVertices/Trees.lean) |
| Section 4.2, rewards | `coverage_rewards` in [`Main.lean`](FatalVertices/Main.lean) |
| Corollary 4.1 | `coverage_tree` in [`Trees.lean`](FatalVertices/Trees.lean) |
| Theorem 5.2, in part | `arrival_convergence` and `arrival_numerical_bound` in [`Convergence.lean`](FatalVertices/Convergence.lean) |

The numbers are those of version 3 on arXiv. [`statement.tex`](statement.tex) contains Theorems 1.2 and 1.3 as they are written there.

Theorem 5.2 says that $V_n-2^{-\Delta c}$ is of order $O(\lambda^{n/(2\Delta c)})$ with $\lambda=1-2^{1-\Delta}$ for graphs of maximum degree at most $\Delta$. Here this is proved with $\lambda=1-2^{1-\Delta c}$, which is the same number for $c=1$ and a weaker result for $c\ge2$. The numerical bound $V_n<0.125000252$ for $\Delta=3$, $c=1$ and $n\ge296$ is included.

The other results of Section 5 are not formalized:

- Proposition 5.1, the values of $V_n$ for $\Delta=3$, $c=1$ and $n\le9$. The paper proves them by hand for $n\le5$ and by computer for $6\le n\le9$. The programs and data are in [Mendeley Data](https://doi.org/10.17632/72jbvyt3vt.1).
- Proposition 5.3, the exponential rate for graphs of bounded cycle rank.
- Theorem 5.4 about degrees that grow with $n$. Only its lower bound $2^{-\Delta c}$ follows from the results above.

## What a reader has to check

Lean checks the proofs. It does not check that the definitions mean what the paper says. For this it is enough to read [`Model.lean`](FatalVertices/Model.lean), which has about 230 lines and contains only definitions, and the statements of the theorems listed above. The class `Tree` is defined in [`Trees.lean`](FatalVertices/Trees.lean). The following points are worth knowing.

- A deterministic strategy is a function from histories to the next label or to "stop". A history is the list of the visited vertices with their rows, and a row is the set of the labels of the neighbours. A randomised strategy is a probability measure on the deterministic strategies. If a strategy names a label that does not belong to a neighbour, the walk stops.
- In the paper the walk is over when the walker reaches the target. In Lean it may go on. This does not change the probability that the walker reaches the target before it is captured.
- $V_n$ and $W_n$ are suprema and infima of real numbers. In Lean the infimum of the empty set is $0$, so it matters that there are instances. For the values of $n$ in the theorems every class contains a path with $c$ fatal vertices ([`PathInstance.lean`](FatalVertices/PathInstance.lean)).
- Planar graphs are defined by drawings with straight edges. The results hold for every class that contains the graphs with such drawings. Therefore they also hold for planar graphs in the usual sense, and Fáry's theorem is not needed.

[`Audit.lean`](Audit.lean) is part of the build. It checks that the theorems use only the three standard axioms of Lean (`propext`, `Classical.choice` and `Quot.sound`), and it contains some special cases that are easier to read.

## Where the proofs differ from the paper

The proofs follow the paper, with these exceptions.

- **Depth-first search and marked leaves (Lemma 2.1).** The paper uses induction on the components of the unvisited part. Here a number is assigned to every state of the search, and it does not decrease on average in any step ([`Potential.lean`](FatalVertices/Potential.lean)).
- **The strategy for the target.** The same search is used for both theorems, that is, Algorithm 1 without lines 3 and 4. It does not go to the target at once when it sees its label.
- **Additional vertices.** In the construction for the upper bounds they lie between the last fork and the target, and not behind the target. We bound the probability that the walker gets past the last fork.
- **Repeated labels (Lemma 3.2).** Here the graph in which several corridors lead to the same fatal vertex is compared with the graph with separate fatal leaves. For this comparison the paper assigns the labels during the walk. In Lean all labels are fixed in advance, and the comparison is an injective map between the labellings, which depends on the strategy ([`Merge.lean`](FatalVertices/Merge.lean)).
- **The rate in Theorem 1.3.** The argument of Lemma A.2 is applied to all forks at once ([`Geometric.lean`](FatalVertices/Geometric.lean)). This gives the same rate, and Lemma A.1 is not needed.

## Files

| File | Contents |
| --- | --- |
| [`Model`](FatalVertices/Model.lean) | the definitions of the model, of the classes of graphs and of $V_n$ and $W_n$ |
| [`Main`](FatalVertices/Main.lean), [`Trees`](FatalVertices/Trees.lean), [`Convergence`](FatalVertices/Convergence.lean) | the results |
| [`Walk`](FatalVertices/Walk.lean) | the walk of a deterministic strategy; walks on graphs that look the same |
| [`Search`](FatalVertices/Search.lean), [`Replay`](FatalVertices/Replay.lean) | the strategy, and why the walker can carry it out |
| [`Potential`](FatalVertices/Potential.lean), [`Coins`](FatalVertices/Coins.lean), [`Guarantee`](FatalVertices/Guarantee.lean), [`LowerBound`](FatalVertices/LowerBound.lean) | the probability $2^{-d}$ and the number of moves |
| [`Boundary`](FatalVertices/Boundary.lean) | $d\le\Delta c$, $d\le c+k$, and $d\le2c$ for cacti |
| [`Corridors`](FatalVertices/Corridors.lean) | corridors of hidden length with separate fatal leaves (Lemma 3.1) |
| [`Merge`](FatalVertices/Merge.lean), [`Average`](FatalVertices/Average.lean) | corridors that share a fatal vertex, and the probability of a repeat (Lemma 3.2) |
| [`Routes`](FatalVertices/Routes.lean), [`Geometric`](FatalVertices/Geometric.lean), [`Biased`](FatalVertices/Biased.lean) | long corridors that are more likely than short ones (Lemma A.2) |
| [`Layout`](FatalVertices/Layout.lean), [`Planar`](FatalVertices/Planar.lean), [`Cactus`](FatalVertices/Cactus.lean), [`Iso`](FatalVertices/Iso.lean) | the graph of the construction and its properties |
| [`Blocks`](FatalVertices/Blocks.lean), [`Realise`](FatalVertices/Realise.lean), [`PathInstance`](FatalVertices/PathInstance.lean) | the instances with $n$ vertices |
| [`UpperBound`](FatalVertices/UpperBound.lean), [`Values`](FatalVertices/Values.lean) | from random instances to $V_n$ and $W_n$ |

## Checking the proofs

Install [Lean](https://lean-lang.org/install/) and run

```sh
lake exe cache get
lake build
```

The first command downloads the compiled files of Mathlib (about 8 GB on disk), and the second one takes a few minutes. The versions of Lean (4.36.0-rc2) and Mathlib are fixed in `lean-toolchain` and `lake-manifest.json`.

The build fails if a proof is missing or if a result uses another axiom.

After the first command one can also run `python3 check.py --kernels`. This builds the files, exports the results together with everything that they use from Mathlib (about 33,000 declarations), and has them checked again by the programs that come with Lean for this purpose: two versions of the kernel of Lean, `lean4lean`, `nanoda`, `con-leche` and `con-ron`. The outcome is in [`verification.json`](verification.json), with the hashes of the Lean files. GitHub repeats this check after every change. The command `lake check --paranoid` runs the same programs in a sandbox, but it also checks all other parts of Mathlib, which takes much longer.

## Use of AI

The Lean code was written by an AI system under the direction of the author. The definitions and the statements were compared with the paper in three separate reviews by AI systems. The author is responsible for the content.

## Licence and citation

The files are available under the [Apache License 2.0](LICENSE). Version 1.0.0 is archived at Zenodo with the DOI [10.5281/zenodo.25584129](https://doi.org/10.5281/zenodo.25584129). To cite it, see [`CITATION.cff`](CITATION.cff).
