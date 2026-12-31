import Retention

/-! Check allowed axioms and the project dependencies of the displayed endpoints. -/
open Lean Retention
run_cmd do
  let env ← getEnv
  let targets : List (Name × List Name) := [
    (``Retention.three_visits, [``three_visit_bound, ``calendar_bound, ``finite_test, ``finite_errors,
      ``three_visit_bound, ``cohort_mass, ``triple_tail, ``grid_accurate, ``power_error, ``size_work,
      ``size_width, ``two_dates_insufficient, ``local_triples_insufficient, ``Design.comparison]),
    (``Retention.two_answers, [``pairs_identify, ``mean_det, ``det_zero_iff, ``same_pairs,
      ``far_sameAlt, ``two_answers_bound, ``pair_energy, ``Design.comparison, ``det_witness]),
    (``Retention.lemma_matching, [``power_moment_real, ``two_dates]),
    (``Retention.lemma_increments, [``det_variance, ``single_of_det, ``det_change, ``loss_spec]),
    (``Retention.slopes, [``hasDerivWithinAt_normal, ``slope_lower, ``slope_upper, ``Point.lip,
      ``Point.rise, ``S_cross]),
    (``Retention.normal_value, [``factor_spec, ``S_gap_abs]),
    (``Retention.three_visit_test, [``cohort_errors, ``exact_accurate, ``people_cost,
      ``repeats_cost]),
    (``Retention.width_spec, [``power_le, ``candidates, ``width]),
    (``Retention.two_dates_insufficient, [``matching, ``matched_dominates, ``blend_energy,
      ``rho_mixed]),
    (``Retention.local_triples_insufficient, [``averaged_energy, ``drift_local, ``rho_slow,
      ``fails_slow, ``blend_energy, ``exists_large]),
    (``Retention.outlier_distance, [``det_fit]),
    (``Retention.apart_pairs, [``scaleLaw, ``sameNull, ``sameAlt, ``success]),
    (``Retention.null_iff_pairs, [``mean_det, ``det_zero_iff]),
    (``Retention.Controls.populations, [``outlier_distance, ``rho_single]),
    (``Retention.Controls.constant_rules, [``far_outlier]),
    (``Retention.Controls.rounding, [``power, ``products]),
    (``Retention.bad_triple, [``calendar_bound, ``worst_attained, ``minimum_exists,
      ``normalized_step, ``Point.regions, ``model_matches, ``Approx.propagate]),
    (``Retention.calendar_bound, [``calendar_witness, ``worst_fits, ``loss_spec, ``worst_attained,
      ``mem_dates, ``mem_cohorts, ``dates, ``cohorts]),
    (``Retention.calendar_witness, [``model_matches, ``failure_mono, ``uniform_witness]),
    (``Retention.model_matches, [``exact_anchor, ``power_moment, ``terminal_mul]),
    (``Retention.failure_integral, [``moment_integrable]),
    (``Retention.uniform_witness, [``small_decline, ``normalized_step, ``Approx.crossing,
      ``Approx.propagate, ``Fit.point]),
    (``Retention.normalized_step, [``coordinate, ``Point.lip, ``Matches.graph, ``localFits.all,
      ``Fit.factor, ``terminal_mul]),
    (``Retention.Approx.propagate, [``Approx.early, ``Approx.before, ``Approx.late,
      ``Exact.growth, ``Exact.six, ``Approx.short, ``Approx.after, ``Approx.triple,
      ``Point.rise, ``Point.lip, ``Point.regions]),
    (``Retention.Point.regions, [``S_cross, ``S_diff_lower, ``S_diff_upper]),
    (``Retention.Point.lip, [``S_mono, ``S_cross]),
    (``Retention.loss_spec, [``Optimal, ``minimum_exists]),
    (``Retention.Controls.one_scale, [``cohorts, ``dates]),
    (``Retention.Controls.no_decline, [``Controls.point_curve, ``loss_nonneg]),
    (``Retention.Controls.closed_threshold, [``Controls.no_decline]),
    (``Retention.Controls.long_chain, [``Exact.six, ``calendar_bound]),
    (``Retention.Controls.separate_witnesses, [``closeOn, ``Controls.flat_at]),
    (``Retention.Controls.incompatible_terminal, [``closeOn, ``terminal]),
    (``Retention.Controls.missed_last, [``Controls.shortened, ``dates]),
    (``Retention.Controls.deletion_breaks_witness, [``Controls.missed_last, ``Fit.mono])]
  for (root, requirements) in targets do
    let axioms ← collectAxioms root
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected assumption {ax}"
    let mut todo := [root]
    let mut seen : NameSet := {}
    let mut count : Nat := 0
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail!
      if seen.contains n then continue
      seen := seen.insert n
      let some idx := env.getModuleIdxFor? n | continue
      let mod := env.header.moduleNames[idx]!
      unless (`Retention).isPrefixOf mod do continue
      count := count + 1
      if [``Retention.bad_triple, ``three_visits, ``two_answers].contains root &&
          (`Retention.Controls).isPrefixOf n then
        throwError "unexpected dependency on a control {n}"
      let c ← getConstInfo n
      for dep in c.getUsedConstantsAsSet do
        todo := dep :: todo
    for n in requirements do
      unless seen.contains n do throwError "{root} missing expected dependency {n}"
    logInfo s!"checked {count} project constants for {root}, axioms {axioms.toList}"
