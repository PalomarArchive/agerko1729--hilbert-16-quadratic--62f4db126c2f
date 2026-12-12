# H(2) = 4 for the quadratic case of Hilbert’s sixteenth problem

The second part of Hilbert’s sixteenth problem asks for a bound on the number
of limit cycles of a planar polynomial vector field in terms of its degree,
and for their possible relative positions. This Lean project gives the sharp
bound for degree at most two and the arrangement at equality.

## Read the statement

[Challenge.lean](Challenge.lean) imports only Mathlib. Its three theorems in
`QuadraticODE.Palomar` correspond to Theorem 1.1 and Corollary 1.2 of
*Four Limit Cycles for Planar Quadratic Vector Fields*.

| Theorem | Claim |
| --- | --- |
| `bound` | At most three limit cycles enclose any one equilibrium. At most four occur in the plane. If there are four, exactly two equilibria have nonempty nests, which partition the cycles into groups of three and one. Some field attains four. |
| `hilbert_number_eq_four` | The supremum of the cycle count over all pairs of real polynomials of total degree at most two is four. |
| `corollary_1_2` | Write the field as $Q(z)+Lz+b$, with $Q$ homogeneous quadratic. If $\det DQ(z)\le 0$ at some $z\ne 0$, the whole plane contains at most three limit cycles. |

A limit cycle is the image of a nonconstant periodic solution. It must have an open
neighbourhood that meets no other such image. For quadratic fields,
[CycleIsolation.lean](FourCycles/CycleIsolation.lean) proves equivalence with
the existence of a neighbourhood containing no other **entire** periodic
image. A cycle belongs to the nest of an equilibrium if the equilibrium lies
in a bounded connected component of the complement of that cycle.

Each image counts once, regardless of parametrization or multiplicity.
`Set.encard` counts an infinite family as infinity. The bounds cover
degenerate fields and nonhyperbolic cycles. The corollary uses six real
coefficients per component in the order $x^2,xy,y^2,x,y,1$.
[PolynomialField.lean](FourCycles/PolynomialField.lean) relates this
representation to the polynomial one. The statements do not address higher
degrees or the first part of Hilbert’s sixteenth problem.

## Proof and context

[Main.lean](FourCycles/Main.lean) assembles the upper bound from four steps.

1. [Reduction](FourCycles/SignedReduction.lean) takes a putative set of four
   cycles in one nest to a normalized family.
2. [Selection](FourCycles/SelectionProof.lean) varies the field within that
   family. It gives a periodic orbit at which the forward return displacement
   and its first two derivatives vanish and its third derivative is nonpositive.
3. [Single-orbit comparison](FourCycles/PhysicalFlights.lean) forces the
   third derivative at that same orbit to be strictly positive.
4. With four cycles in one nest excluded, the
   [distribution law](FourCycles/DistributionProof.lean) and the bound of two
   occupied nests give the global bound and the configuration at equality.

[Conclusion.lean](FourCycles/Conclusion.lean) translates the results to the
definitions used in the Challenge.

Chen and Wang (1979) and Shi (1980) constructed four-cycle examples. Bamón proved finiteness
for each quadratic field. Huang and Reyn recorded the conjecture of a uniform
bound of four with distribution (3,1). Zegeling treated the two-nest law.
Gaiko and Pedregal also proposed global bounds. The Lean proof assumes none of
these results. [The metadata](formalization.yaml) gives the references, the
earlier Lean version, AI assistance and review status.

The printed proof invokes Galias and Tucker for attainment. The rational
witness in [Shi.lean](FourCycles/Shi.lean) changes the coefficients and adds
$-\nu y(y-1)$ to the equation for $y$. Lean proves isolation of three cycles
in nested annuli and of a fourth in a disjoint region about the second
equilibrium. See [FourLower.lean](FourCycles/FourLower.lean). For compactness, Lean bounds
diameter and period in the plane, while the manuscript works on the Poincaré
hemisphere. Section 16.4 describes further differences. The manuscript’s
Python calculations are separate from the Lean proof. The Lean terms include
polynomial sign checks and rational interval bounds. They do not import
results of those Python calculations.

## Check the proof

With Git and elan installed, run these commands from the project root.
Lean 4.35.0 and the exact Mathlib revision are pinned in the project files.

```sh
lake exe cache get
lake build +Challenge +Solution
lake env leanchecker --fresh Solution
```

The three `sorry` placeholders in the Challenge mark the statements to
compare. [Solution.lean](Solution.lean) supplies their proofs independently.
[Comparator](comparator.json) permits only `propext`, `Quot.sound` and
`Classical.choice`. For Palomar’s full mechanical check, run the
[manual preflight workflow](.github/workflows/palomar-preflight.yml) on the
public commit to be reviewed and inspect the report. The workflow does not
register a result.

The optional [coefficient formulation](Coefficients.lean) gives both
bounds and attainment using twelve real coefficients. Check it separately
with `lake env lean Coefficients.lean`.

Alex Gerko maintains this repository under the [0BSD licence](LICENSE).
