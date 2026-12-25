# An exponential bound for the second Betti number

**Curtis Pro** · California State University, Stanislaus

This project proves a uniform exponential bound on the second Betti number
in Lean 4. It takes nonnegative curvature in the metric sense of Euclidean
lower triangle comparison, also called CBB(0). The formalization was
developed with assistance from OpenAI's Codex.

[Main theorem](Betti/Theorem.lean) · [Verification log](Betti-Verification.txt) · [MIT license](LICENSE)

## Statement

For a closed connected Riemannian manifold of dimension $n$ with nonnegative curvature, and any field $K$, the singular homology group $H_2(M;K)$ is finite-dimensional and

$$
\dim_K H_2(M;K) \leq \exp(10^{14} n).
$$

Start with [Betti/Theorem.lean](Betti/Theorem.lean). The theorem
`Betti.theoremA` quantifies a single real constant before the dimension,
field and manifold. The explicit version is `Betti.exponential_b2`.
`Betti.smooth_b2` specializes the result to a smooth atlas and a smooth
Riemannian metric. The field and manifold share a Lean universe parameter.
The dimension is a natural number, including zero.

[Betti/Support.lean](Betti/Support.lean) uses mathlib's
`singularHomologyFunctor` with coefficients in the one-dimensional module
$K$ in `ModuleCat K`. The proof includes finite-dimensionality because
`Module.finrank` returns zero on an infinite-dimensional vector space.

## Curvature convention

[Betti/Toponogov.lean](Betti/Toponogov.lean) defines
`TriangleComparison M`. If $0\leq t\leq1$ and a point $z$ satisfies
$d(p,z)=t d(p,x)$ and $d(z,x)=(1-t)d(p,x)$, then for every $y$,

$$
d(y,z)^2 \geq (1-t)d(y,p)^2 + t d(y,x)^2 - t(1-t)d(p,x)^2.
$$

This is the Euclidean lower triangle comparison condition, also called
CBB(0) on a geodesic space. The Riemannian theorems assume this metric
form of nonnegative curvature. The derivation of triangle comparison
from a pointwise inequality for the smooth Riemann curvature tensor is
outside this formalization. For the classical implication, see
[Richard Bamler, *Ricci Flow with Surgery*, Theorem 1.3.1(A)](https://math.berkeley.edu/~rbamler/Ricci-flow-with-surgery.pdf#page=9)
with $\kappa=0$. The theorem does prove the existence of
shortest segments from compactness and compatibility of the Riemannian
distance. The manifold model is the whole Euclidean space, so there is
no boundary. The proof also works with a continuously differentiable
atlas and a continuous metric tensor.

## Reproduce

The project pins Lean 4.24.0 and mathlib v4.24.0 in `lean-toolchain`
and `lake-manifest.json`. With elan and Git installed, run these commands
from the project root. The first run needs network access for the
toolchain and dependencies.

```bash
lake exe cache get
LEAN_NUM_THREADS=3 bash check.sh
```

The included [Betti-Verification.txt](Betti-Verification.txt) records the
build, statement inspection, axiom audit and kernel replay. The only
axioms in the main theorem's dependency list are `propext`,
`Classical.choice` and `Quot.sound`.

The script builds the project, prints the statements and their axiom
dependencies using [Audit.lean](Audit.lean), and runs
[Replay.lean](Replay.lean). The latter loads the project declarations,
constructs another environment containing just the external dependencies,
checks that the target is absent, and uses Lean's kernel replay to
recheck the project. Both passes use Lean's kernel. The `._unsafe_rec` entries for
`Mixed.mean` and `Subdiv.refineN` are auxiliary executable code generated
by Lean for recursion. Replay checks the mathematical definitions and all
theorems in an environment without those two compiler helpers.
The source archive omits generated objects, the toolchain and the mathlib cache.

## Proof map

| Question | Main modules in the Betti directory |
| --- | --- |
| How is the theorem assembled? | Theorem, ComparisonBound, Reduction |
| How does comparison produce the tangent vectors? | Segments, Infinitesimal, TangentLimit, AlmostOnto, FullTangent |
| What identifies the homology theory and support spaces? | Support, HomologyChains, HomologyPaths, HomologyLoops, MixedPrism |
| Why do the cover estimates hold? | Subdivision, CoverContraction, CoverRows, CoverMV, CoverLoops |
| What controls loops in balls? | SheetCover, SheetMetric, SheetOrbit, CoverSegment, Lift, Bridge, DoubleScale |
| How is a minimizing tree obtained? | Threshold, Tree, Optimize, Minimum |
| Which comparisons control dispersion and terminal radii? | Advance, CoverOptimal, CoverLeaf, TreeBounds |
| How are the stopping costs bounded? | Annulus, Critical, Replacement, Chain, Stopping |
| What controls the change in a subtree? | MotionFamily, MixedFlow, MixedTrial, MixedVariation, MixedGeometry |
| How are simultaneous choices of labels controlled? | Dual, Paths, Peaks |
| Where are the Gaussian inequalities proved? | Gaussian, Shift, Sudakov, Projection |
| What bounds branching entropy? | Coding, LatticeCode, CoverBranch, Node, Branch |

Three steps in the formal proof deserve special attention.

1. It tests a quotient of the first forbidden finite dimension. This
   avoids assuming finite-dimensional homology before proving it.
2. It uses a finite separation argument to bound simultaneous choices
   of labels. This avoids an existence theorem for optimal Gaussian
   transport. The extra unit in the separating bound is included in
   the numerical contradiction in `Tree.obstruction`.
3. It proves the needed Gaussian packing estimate by translating a
   small-width event at successive scales. The density, second moment
   and translation inequality are proved explicitly.

[Betti/FlatTorus.lean](Betti/FlatTorus.lean) proves the geometric hypotheses of the intrinsic version on the flat torus in every dimension and applies the bound to that family.

The metric cover of a ball of radius $8r$ uses costs capped at $16r$.
Only distances below the cap enter the local isometry and shortest
segment arguments. Compactness is proved on the subballs where it is
used. The open-cover argument works with ordered tuples of indices and
proves the degree-two filtration using subdivision and chain contractions.
