# Analysis

1. [Metric](Metric.lean) makes the tripod into a complete metric space and
   studies real exponential charts obtained by folding.
2. [Series](Series.lean) works directly on the tripod. Ordered partial sums
   converge whenever the real sum of radii converges.
   [Unit exponential](UnitExponential.lean) computes the two nonidentity
   unit values exactly and proves the numerical bounds.
3. [Functions](Functions.lean) proves continuity estimates and studies homogeneous maps.
   [Additive maps](Additive.lean) proves that every additive self-map is a
   scalar multiplication, possibly composed with conjugation. Additivity
   alone implies continuity.
4. [Junction](Junction.lean) treats **real** amplitudes carried by the branches,
   including a Kirchhoff condition and an energy-preserving scattering map.
5. [Chambers](Chambers.lean) defines the derivative within a closed orthant.
   Theorems on shared faces and extrema keep track of the junctions.
6. [Gradients](Gradients.lean) computes the gradient and Hessian of squared
   distance, then proves the metric projection inequality.
7. [Jacobians](Jacobians.lean) identifies the signed real matrices on open
   regions of a two-coordinate matrix action. See `shear_cusp` for a
   failure of differentiability at the boundary of two regions.

## The zero set of the ordered exponential

- [Taylor tails](TaylorTails.lean) bounds the tail by half the last included term from degree two on the unit interval.
- [Itineraries](Itineraries.lean) turns each binary sequence into a strictly increasing real function with a unique solution of `codeValue c t = 1`.
- [Zero set](ZeroSet.lean) realizes every admissible sequence as a zero. A zero bit means the incoming ray wins. A one means the current ray is retained.
- [Decoding](Decode.lean) recovers a unique sequence from each zero on the open unit segment. The admissible sequences start with zero and have no consecutive ones.
- [Prefix estimates](PrefixWidth.lean) bound the change in a root by `12 / (k+2)!` for two codes with the same first `k` bits.
- [Cantor set](CantorZeros.lean) constructs a homeomorphism from the middle-thirds Cantor set to the zero radii. Each binary digit encodes one block, either `0` or `01`.
- [Hausdorff dimension](ZeroDimension.lean) uses the same prefix bound to prove that the zero set has vanishing Hausdorff measure in every positive dimension, including ordinary length.
- [Order](ZeroOrder.lean) identifies the extreme zero radii by the first differing Taylor sign. Their codes are repetitions of `001` and `010`.
- [Equations](ZeroEquations.lean) expresses the two endpoints using the same cubic root of unity as the unit evaluation. The itinerary consisting entirely of switches leads to `2t + exp(-t) = 2`.
- [An exact zero](PiOverFour.lean) sums the signed terms for the alternating code `0101…` to obtain `1 − cos t + sin t`. This gives the radius π/4 on both nonidentity rays.
- [Bounds](ZeroBounds.lean) certifies the three numerical enclosures using rational arithmetic and a Taylor remainder.
- [Extremal words](ExtremalWords.lean) constructs the left and right endpoints for any admissible prefix. [Zero gaps](ZeroGaps.lean) proves the bounds behind the three magnifications in the paper.

## Level sets on the whole tripod

[Signed series](SignedSeries.lean) permits every choice of signs for the
real exponential series. Differentiation shifts the signs. [Signed
levels](SignedLevels.lean) shows that even the union of all real solutions
at a fixed level, over all choices of signs, has Hausdorff dimension zero.

[Exponential fibres](ExpFibres.lean) chooses one real sequence of signs that
recovers all prefix radii by absolute value. As a result every set of
inputs with a given output radius is nowhere dense, has length zero and
has Hausdorff dimension zero. This applies at every input radius. The
Cantor description above concerns the open unit segment.
