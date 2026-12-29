# From individual curves to a triple with large error

## What the theorems take as input

The three endpoints in [CalendarLoss](Retention/CalendarLoss.lean) and [Model](Retention/Model.lean) are deterministic. Each takes a positive integer L and a Borel probability measure μ on the subtype [0,1] of the reals. For an individual with floor a and rate law F, use the paper's μ = aδ₁ + (1−a)F. Any mass in F at one is allowed. Lean starts at μ. This change of parameter is the only conversion from the original success-curve representation needed by the caller.

`failure μ h` is one minus the integral of u^h. The equality with the integral of 1−u^h is `failure_integral`. In [Calendar](Retention/Calendar.lean), `Fit` carries b,v ∈ [0,1] and `Fit.val` gives b(1−v^h). The success floor is 1−b. Every delay in the calendar is positive. The Lean arguments also use the usual natural power convention at zero.

For L ≥ 1, `day i` is 2^i for 0 ≤ i < L and `terminal L` is T = 3·2^(L−1). The finite set `dates L` contains each t, 2t and 3t. The elements of `cohorts L` are sets {t,2t,T} and, only for 3t < T, {t,3t,T}. The proofs `mem_dates` and `mem_cohorts` connect these sets to the predicates used by the induction. The condition `localFits` has the quantifier order “for each scheduled A there exists a fit”. The same function y supplies every measurement including T.

## Proof map

| Paper location | Lean argument |
| --- | --- |
| §2, matching t and T | [Model](Retention/Model.lean) applies Jensen to the integer power m = T/t, giving (1−y(t))^m ≤ 1−y(T). [Anchor](Retention/Anchor.lean) obtains v₀ with v₀^t = 1−y(t) and uses continuity of y(t) Sₘ(v^t) on [0,v₀] to match the terminal value. The amplitude lies in [0,1]. Zero initial failure is handled separately. `model_matches` proves all required instances of `Matches`. The general two-date lemma at unrelated delays is outside this proof. |
| §4, normalized coordinates | [Graph](Retention/Graph.lean) represents the map by `Point m c x w`. A witness q ∈ [0,1] satisfies x Sₘ(q) = 1 and w = x S_c(q). `terminal_mul`, `Fit.point` and `Point.domain` connect this to actual dates and show x ∈ [1/m,1]. |
| §4, uniform estimates | [Sums](Retention/Sums.lean) and [Secants](Retention/Secants.lean) prove the needed inequalities directly between two graph points. `Point.lip` gives the c-Lipschitz bound. `Point.regions` proves expansion by at least 3/2 below 1/8 and contraction by at most 1/2 above 4/5 for doubling. `Point.rise` bounds the output between 1−(1−x)² and 2x. These use finite sums in place of differentiation. |
| §4, local errors | [Normalize](Retention/Normalize.lean) derives `normalized_step` from the actual refits. With B = y(T) > δ, each fitted terminal value is positive. Dividing by the two separate terminal values costs at most 2δ/B per coordinate. The graph error is at most 2(1+c)δ/B. The omitted triple with 3t = T needs only a two-date match. |
| §4, choosing one fit | [Steps](Retention/Steps.lean) finds the first crossing of 1/16. Earlier errors decrease under backward comparison, with bound 12η for η = δ/B. The rise and upper bounds exclude a jump beyond 1/8. [Propagation](Retention/Propagation.lean) handles up to six doublings with bound 378η. The fitted value reaches at least 49/50 after six steps, so later errors remain bounded by contraction. The argument covers short chains, the final doubling through 2^L and the 3t dates with bound 1142η. |
| Theorem 1.1, first display | [Uniform](Retention/Uniform.lean) uses the zero fit if B ≤ 10000δ. Otherwise it uses the exact two-point anchor, derives the two recurrences and restores units. The intermediate `uniform_witness` takes explicit boundedness and matching hypotheses. `calendar_witness` discharges them for μ. |
| §1 loss and §5 witness | [Minima](Retention/Minima.lean) proves attainment by continuity on the compact square. `Optimal` requires both a fit and a lower bound against every candidate. Its loss convention for an empty set is unused. [CalendarLoss](Retention/CalendarLoss.lean) takes δ to be the attained maximum of the separately attained minima. `calendar_bound` and `bad_triple` follow with both thresholds closed. |

### How the secant argument works

For 0 ≤ q ≤ r ≤ 1, the proof compares the sums Sₘ at q and r. The cross-product inequality in `S_cross` orders their normalized outputs. For k ≤ m, `S_diff_lower` bounds Sₘ(r)−Sₘ(q) below by (r−q)(k Sₘ(q)−k(k+1)/2). At a small input one may use k = 4. The upper bound `S_diff_upper` multiplies the difference by 1−r and bounds the result by (r−q) Sₘ(q). Together these control the doubling secants. There is no analytic slope premise in the endpoint theorems.

## Reading the conclusion

Use `bad_triple` on a single underlying curve with the paper's e. Its hypothesis is e/2 ≤ ρ and its conclusion is the existence of A in the fixed family with e/20000 ≤ ρ_A. This is the event inclusion immediately before the union bound in §5. It holds for every real e, in particular the prescribed positive dyadic choice. The mathematical implication is about a hypothetical complete individual curve. A participant is observed on just the assigned triple.

**Written scope.** The population law of individuals, independence and stability of answers, the probability and recruitment calculations, concentration, the finite grid and rounding, the rejection rule and computational cost are outside these Lean theorems. So are both attendance restrictions, the determinant, identification and two-answer comparisons, and all historical and practical statements. No enumeration or numerical experiment is needed for the checked implication.
