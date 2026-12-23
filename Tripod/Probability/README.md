# Probability on the tripod

A tripod-valued random variable has three real folds. Each fold records the radius
with a positive sign on one ray and a negative sign on the other two. At most
one expected fold can be positive. The Fréchet mean lies that far along the
corresponding ray, or at the origin if every expectation is nonpositive.

| Module | Results |
| --- | --- |
| [Folds](Folds.lean) | Barycenter of a feasible triple, Lipschitz bound and quadratic loss |
| [Expectation](Expectation.lean) | First and second moments, uniqueness, contraction, variance and Chebyshev's inequality |
| [UnitLaw](UnitLaw.lean) | Finite atomic laws on the three unit points and the threshold of one half, with pairwise variance |
| [Samples](Samples.lean) | Empirical minimization, continuity and a deterministic perturbation bound |
| [StrongLaw](StrongLaw.lean) | Almost sure convergence under pairwise independence, including the sticky and partly sticky cases |
| [Comparison](Comparison.lean) | Planar directions that preserve radial energy and control sample error |
| [FiniteSample](FiniteSample.lean) | Sharp variance bound for the sample mean, equality on two rays and a tail bound |

The first moment suffices for `centeredRisk`. The difference of squared losses
is integrated as a single real variable. Statements about the uncentered risk
and variance assume a finite second moment. See the [examples](../../checks/Examples.lean)
for the uniform law and a law placing three quarters of its mass on the third ray.
