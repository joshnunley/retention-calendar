# From the paper to the Lean declarations

[Main](Retention/Main.lean) states the numbered results. `three_visits` is Theorem 1.1, `two_answers` is Theorem 1.2, `lemma_matching` and `lemma_increments` are Lemmas 2.1 and 2.2, and `slopes` in [Slopes](Retention/Slopes.lean) is Lemma 4.1. The first part of this guide covers the experiment and the statistical results. The second part covers the inequality (1.4) for one person's curve.

## The experiment

* **People.** A `Person` is a floor a ∈ [0,1] together with a Borel probability measure F on [0,1]. `success p h` is (1.1) at every real delay h ≥ 0, `fails p h` is y(h) at whole delays, and `rho L p` is the distance ρ(y) to the fitted curves on the menu. A population is any probability measure on `Person`, whose measurable sets come from the Borel sets and the usual structure on probability measures. [Person](Retention/Person.lean) and [Losses](Retention/Losses.lean) prove that the curve and ρ are measurable.
* **Answers.** `Counts L` assigns a number of answers to each date in D. Given the curve, `answers` makes all answers of a person independent with the stated success probabilities. `recordLaw` averages over the population and `dataLaw` makes the people independent.
* **Schedules and tests.** A `Plan` fixes the counts of every person and the set of data that leads to rejection. A `Design` draws a plan with a seed that is independent of the people. The seed carries the random coins of the schedule and of the test. The index set ι caps the number of people, and a person with zero counts is not used. All resource bounds hold for every seed.
* **Hypotheses.** `Null` and `Far` are H₀ and H₁ in (1.3), and `Design.Valid` says that both worst-case error probabilities are at most 1/3.

[Samples](Retention/Samples.lean) checks that both hypotheses have members and exclude each other, and that rules that always or never reject are not valid.

## Map of the statistical results

| Paper location | Lean argument |
| --- | --- |
| (1.4) | [Losses](Retention/Losses.lean) transfers the inequality for one curve, explained below, to every `Person` in `three_visit_bound`. `worst_le` is the easy reverse direction. |
| Lemma 2.1 | [Matching](Retention/Matching.lean) proves `matching` for any two whole delays 0 < h < g by Jensen's inequality for the power g/h and the intermediate value theorem. |
| Lemma 2.2 | [Increments](Retention/Increments.lean) proves the variance identity (2.2) in `det_variance`, the equality case in `det_zero_iff` and the bound (2.1) in `det_witness`. |
| Theorem 1.2, first claim | [Identify](Retention/Identify.lean) proves (2.3) in `mean_det` and concludes in `pairs_identify`. |
| Theorem 1.2, second claim | [SameDelay](Retention/SameDelay.lean) constructs the two populations of Section 3.1 with the same laws of two answers at every real delay h > 0. `apart_pairs` is the remark that every pair of different delays separates them. |
| §3.2 | [Divergence](Retention/Divergence.lean) compares a null and an alternative through second moments, 1+χ², which multiply over independent people. This replaces the relative entropy of the paper. `Design.comparison` treats designs with random coins. |
| §3.3 and (1.6) | [PairBound](Retention/PairBound.lean) builds the populations with one factor and with two factors per person. `cell_change` is the telescoping bound (3.1) and `two_answers_bound` has the constant γ⁴/36 of the paper. |
| §4, Lemma 4.1 | [Slopes](Retention/Slopes.lean) defines the maps (4.1) as functions of z, computes their derivatives, one-sided at the endpoints, and proves (4.2) to (4.4). |
| §5.1 | [CohortTest](Retention/CohortTest.lean) defines the schedule. `cohort_mass` is (5.1). The bound corresponding to (5.3) is in `false_accept`. |
| §5.2, errors | [Tail](Retention/Tail.lean) proves the concentration bound with Hoeffding's lemma from Mathlib. `false_reject` and `false_accept` hold for every residual statistic between ρ_A − ζ and ρ_A + 3ζ. [Costs](Retention/Costs.lean) fixes the parameters of Section 5.1 and (5.2) and proves (1.5) with explicit constants. The test with the exact minimum ρ_A is `three_visit_test`. |
| §5.2, grid | [Grid](Retention/Grid.lean) defines the grid for b and for w = 1 − v with the bands of the paper. `scale_near` and `grid_near` give a computed grid curve within 3ζ of every fitted curve at all delays up to T. |
| §5.3 | [Squaring](Retention/Squaring.lean) computes powers by repeated squaring on integers and rounds every product down. `power_error` bounds the accumulated error by h/2^P and `products_le` bounds the number of products by 2(log₂h+1). [FiniteTest](Retention/FiniteTest.lean) defines the rule (5.5) as the function `accepts` on integers, with all parameters explicit in L and in the exponent of the given power of two, and proves both error bounds. [Digits](Retention/Digits.lean) bounds every integer in the rule by 2^`width`. [Operations](Retention/Operations.lean) bounds the number of operations times `width`² by a constant times (L/ε)⁸. |
| §6.1 | [Contamination](Retention/Contamination.lean) proves (6.1) for χ² in `blend_energy`. |
| §6.2, Theorem 1.1, item 1 | [TwoDates](Retention/TwoDates.lean) matches the contaminant at each of the three pairs of dates. `outlier_distance` is d₀ ≥ 1/224. |
| §6.3, Theorem 1.1, item 2 | [Slow](Retention/Slow.lean) constructs the curves (6.2) and proves ρ ≥ 1/200 for L ≥ 16. [LocalTriples](Retention/LocalTriples.lean) proves (6.3) by a change of variables in the constant failure probability. |

### Where the formal proof takes another route

* The lower bounds use χ² for whole records in place of relative entropy and Pinsker's inequality. The constants in Theorem 1.2 are those of the paper.
* In Section 5 the probabilities of a missed cohort and of an estimation error are combined for each person, which gives exp(−5/2) in place of 1/6 + exp(−3) for the second error.
* The grid values of w are exact multiples of 2^(−P), so only the products are rounded.

## The inequality for one curve

### What the theorems take as input

The three endpoints in [CalendarLoss](Retention/CalendarLoss.lean) and [Model](Retention/Model.lean) are deterministic. Each takes a positive integer L and a Borel probability measure μ on the subtype [0,1] of the reals. For an individual with floor a and rate law F, use the paper's μ = aδ₁ + (1−a)F. Any mass in F at one is allowed. Lean starts at μ. For a `Person` this measure is `mix p`, and `fails_eq` and `three_visit_bound` carry out the conversion.

`failure μ h` is one minus the integral of u^h. The equality with the integral of 1−u^h is `failure_integral`. In [Calendar](Retention/Calendar.lean), `Fit` carries b,v ∈ [0,1] and `Fit.val` gives b(1−v^h). The success floor is 1−b. Every delay in the calendar is positive. The Lean arguments also use the usual natural power convention at zero.

For L ≥ 1, `day i` is 2^i for 0 ≤ i < L and `terminal L` is T = 3·2^(L−1). The finite set `dates L` contains each t, 2t and 3t. The elements of `cohorts L` are sets {t,2t,T} and, only for 3t < T, {t,3t,T}. The proofs `mem_dates` and `mem_cohorts` connect these sets to the predicates used by the induction. The condition `localFits` has the quantifier order “for each scheduled A there exists a fit”. The same function y supplies every measurement including T.

### Proof map

| Paper location | Lean argument |
| --- | --- |
| §2, matching t and T | [Model](Retention/Model.lean) applies Jensen to the integer power m = T/t, giving (1−y(t))^m ≤ 1−y(T). [Anchor](Retention/Anchor.lean) obtains v₀ with v₀^t = 1−y(t) and uses continuity of y(t) Sₘ(v^t) on [0,v₀] to match the terminal value. The amplitude lies in [0,1]. Zero initial failure is handled separately. `model_matches` proves all required instances of `Matches`. The general two-date lemma is in [Matching](Retention/Matching.lean). |
| §4, normalized coordinates | [Graph](Retention/Graph.lean) represents the map by `Point m c x w`. A witness q ∈ [0,1] satisfies x Sₘ(q) = 1 and w = x S_c(q). `terminal_mul`, `Fit.point` and `Point.domain` connect this to actual dates and show x ∈ [1/m,1]. |
| §4, uniform estimates | [Sums](Retention/Sums.lean) and [Secants](Retention/Secants.lean) prove the needed inequalities directly between two graph points. `Point.lip` gives the c-Lipschitz bound. `Point.regions` proves expansion by at least 3/2 below 1/8 and contraction by at most 1/2 above 4/5 for doubling. `Point.rise` bounds the output between 1−(1−x)² and 2x. These use finite sums in place of differentiation, and [Slopes](Retention/Slopes.lean) adds the derivatives. |
| §4, local errors | [Normalize](Retention/Normalize.lean) derives `normalized_step` from the actual refits. With B = y(T) > δ, each fitted terminal value is positive. Dividing by the two separate terminal values costs at most 2δ/B per coordinate. The graph error is at most 2(1+c)δ/B. The omitted triple with 3t = T needs only a two-date match. |
| §4, choosing one fit | [Steps](Retention/Steps.lean) finds the first crossing of 1/16. Earlier errors decrease under backward comparison, with bound 12η for η = δ/B. The rise and upper bounds exclude a jump beyond 1/8. [Propagation](Retention/Propagation.lean) handles up to six doublings with bound 378η. The fitted value reaches at least 49/50 after six steps, so later errors remain bounded by contraction. The argument covers short chains, the final doubling through 2^L and the 3t dates with bound 1142η. |
| Theorem 1.1, first display | [Uniform](Retention/Uniform.lean) uses the zero fit if B ≤ 10000δ. Otherwise it uses the exact two-point anchor, derives the two recurrences and restores units. The intermediate `uniform_witness` takes explicit boundedness and matching hypotheses. `calendar_witness` discharges them for μ. |
| §1 loss and §5 witness | [Minima](Retention/Minima.lean) proves attainment by continuity on the compact square. `Optimal` requires both a fit and a lower bound against every candidate. Its loss convention for an empty set is unused. [CalendarLoss](Retention/CalendarLoss.lean) takes δ to be the attained maximum of the separately attained minima. `calendar_bound` and `bad_triple` follow with both thresholds closed. |

### How the secant argument works

For 0 ≤ q ≤ r ≤ 1, the proof compares the sums Sₘ at q and r. The cross-product inequality in `S_cross` orders their normalized outputs. For k ≤ m, `S_diff_lower` bounds Sₘ(r)−Sₘ(q) below by (r−q)(k Sₘ(q)−k(k+1)/2). At a small input one may use k = 4. The upper bound `S_diff_upper` multiplies the difference by 1−r and bounds the result by (r−q) Sₘ(q). Together these control the doubling secants. There is no analytic slope premise in the endpoint theorems.

### Reading the conclusion

Use `bad_triple` on a single underlying curve with the paper's e. Its hypothesis is e/2 ≤ ρ and its conclusion is the existence of A in the fixed family with e/20000 ≤ ρ_A. This is the event inclusion immediately before the union bound in §5. It holds for every real e, in particular the prescribed positive dyadic choice. The mathematical implication is about a hypothetical complete individual curve. A participant is observed on just the assigned triple.

**Written scope.** Lean counts the operations of the finite test on integers and the digits of these integers. The step from there to bit operations on a machine is argued only in the paper. So are the comparison with earlier work, the discussion of the table of designs and all practical statements. No enumeration or numerical experiment is needed for any formal statement.
