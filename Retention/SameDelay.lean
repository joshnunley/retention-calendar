import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Retention.Identify

/-! Theorem 1.2, second assertion. Two populations in opposing hypotheses with the same law of
two answers at any common positive delay (Section 3.1). -/
noncomputable section
namespace Retention
open Set MeasureTheory
open scoped NNReal

/-- The factor W = (1/2)^(2^j). -/
def wave (j : ℕ) : Rate := ⟨(1 / 2) ^ 2 ^ j, by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩

/-- The law of J, with probability 2^(-j-1) at j. -/
def scaleLaw : Measure ℕ := Measure.sum fun j => ENNReal.ofReal ((1 / 2) ^ (j + 1)) • Measure.dirac j

private lemma hasSum_half : HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1)) 1 := by
  have := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_right
    (1 / 2)
  rw [show ((1:ℝ) - 1 / 2)⁻¹ * (1 / 2) = 1 by norm_num] at this
  exact this.congr_fun fun j => pow_succ _ _

instance : IsProbabilityMeasure scaleLaw := ⟨by
  rw [scaleLaw, Measure.sum_apply _ .univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hasSum_half.summable,
    hasSum_half.tsum_eq, ENNReal.ofReal_one]⟩

lemma integrable_scale {f : ℕ → ℝ} (hf : ∀ j, |f j| ≤ 1) : Integrable f scaleLaw :=
  Integrable.of_bound (Measurable.of_discrete (f := f)).aestronglyMeasurable 1
    (Filter.Eventually.of_forall hf)

lemma hasSum_scale {f : ℕ → ℝ} (hf : ∀ j, |f j| ≤ 1) :
    HasSum (fun j => (1 / 2 : ℝ) ^ (j + 1) * f j) (∫ j, f j ∂scaleLaw) :=
  (hasSum_integral_measure (integrable_scale hf)).congr_fun fun j => by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

/-- Conditioning on J = 0 or J ≥ 1. -/
lemma scale_step {f : ℕ → ℝ} (hf : ∀ j, |f j| ≤ 1) :
    2 * ∫ j, f j ∂scaleLaw = f 0 + ∫ j, f (j + 1) ∂scaleLaw := by
  have h1 := ((hasSum_scale fun j => hf (j + 1)).mul_left (1 / 2)).congr_fun
    (g := fun j => (1 / 2 : ℝ) ^ (j + 1 + 1) * f (j + 1)) fun j => by ring
  have h2 := (HasSum.zero_add (f := fun j => (1 / 2 : ℝ) ^ (j + 1) * f j) h1).unique
    (hasSum_scale hf)
  simp only [zero_add, pow_one] at h2
  linarith

lemma wave_pow_mem (h : ℝ≥0) (j : ℕ) : |(wave j : ℝ) ^ (h : ℝ)| ≤ 1 := by
  rw [abs_of_nonneg (rate_pow_mem _ h).1]; exact (rate_pow_mem _ h).2

/-- G(h) = E W^h. -/
def G (h : ℝ≥0) : ℝ := ∫ j, (wave j : ℝ) ^ (h : ℝ) ∂scaleLaw

lemma wave_succ (j : ℕ) (h : ℝ≥0) : (wave (j + 1) : ℝ) ^ (h : ℝ) = (wave j : ℝ) ^ (2 * (h : ℝ)) := by
  rw [Real.rpow_mul (wave j).2.1]
  congr 1
  rw [Real.rpow_two]
  simp only [wave]
  rw [pow_succ, pow_mul]

lemma G_step (h : ℝ≥0) : 2 * G h = (1 / 2 : ℝ) ^ (h : ℝ) + G (2 * h) := by
  rw [G, scale_step (wave_pow_mem h), G]
  congr 1
  · simp [wave]
  · simp_rw [wave_succ]; simp

/-- Mean success and mean product of two success probabilities. -/
def mean (P : Measure Person) (h : ℝ≥0) : ℝ := ∫ p, (success p h : ℝ) ∂P
def joint (P : Measure Person) (h g : ℝ≥0) : ℝ := ∫ p, (success p h : ℝ) * success p g ∂P

lemma measurable_successR (h : ℝ≥0) : Measurable fun p => (success p h : ℝ) :=
  measurable_subtype_coe.comp (measurable_success h)

lemma integrable_successR (P : Measure Person) [IsFiniteMeasure P] (h : ℝ≥0) :
    Integrable (fun p => (success p h : ℝ)) P :=
  integrable_bounded (measurable_successR h) (C := 1) (fun p => by
    rw [abs_of_nonneg (success p h).2.1]; exact (success p h).2.2) P

lemma measurable_product (h g : ℝ≥0) :
    Measurable fun p => (success p h : ℝ) * success p g :=
  (measurable_successR h).mul (measurable_successR g)

lemma integrable_product (P : Measure Person) [IsFiniteMeasure P] (h g : ℝ≥0) :
    Integrable (fun p => (success p h : ℝ) * success p g) P :=
  integrable_bounded (measurable_product h g) (C := 1) (fun p => by
    rw [abs_of_nonneg (mul_nonneg (success p h).2.1 (success p g).2.1)]
    exact mul_unit (success p h).2.2 (success p g).2.1 (success p g).2.2) P

/-- All four probabilities of a pair follow from the two means and the mean product. -/
lemma pairLaw_table (P : Measure Person) [IsProbabilityMeasure P] (h g : ℝ≥0) :
    (pairLaw P h g).real {(true, true)} = joint P h g ∧
    (pairLaw P h g).real {(true, false)} = mean P h - joint P h g ∧
    (pairLaw P h g).real {(false, true)} = mean P g - joint P h g ∧
    (pairLaw P h g).real {(false, false)} = 1 - mean P h - mean P g + joint P h g := by
  have ih := integrable_successR P h
  have ig := integrable_successR P g
  have ij := integrable_product P h g
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [pairLaw_real] <;> simp only [lik, joint, mean, ite_true,
    Bool.false_eq_true, ite_false]
  · rw [← integral_sub ih ij]; congr 1; ext p; ring
  · rw [← integral_sub ig ij]; congr 1; ext p; ring
  · have e : ∀ p, (1 - (success p h : ℝ)) * (1 - success p g) =
        1 - success p h - success p g + success p h * success p g := fun p => by ring
    simp_rw [e]
    have i1 : Integrable (fun p => 1 - (success p h : ℝ)) P := (integrable_const _).sub ih
    have i2 : Integrable (fun p => 1 - (success p h : ℝ) - success p g) P := i1.sub ig
    rw [integral_add i2 ij, integral_sub i1 ig, integral_sub (integrable_const _) ih]
    simp

instance (P : Measure Person) [IsProbabilityMeasure P] (h g : ℝ≥0) :
    IsProbabilityMeasure (pairLaw P h g) :=
  ⟨by rw [pairLaw, Measure.bind_apply .univ (measurable_answerPair h g).aemeasurable]; simp⟩

lemma pairLaw_ext {P Q : Measure Person} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {h g : ℝ≥0} (h1 : mean P h = mean Q h) (h2 : mean P g = mean Q g)
    (h3 : joint P h g = joint Q h g) : pairLaw P h g = pairLaw Q h g := by
  obtain ⟨a, b, c, d⟩ := pairLaw_table P h g
  obtain ⟨a', b', c', d'⟩ := pairLaw_table Q h g
  refine Measure.ext_of_singleton fun x => ?_
  have key : (pairLaw P h g).real {x} = (pairLaw Q h g).real {x} := by
    rcases x with ⟨_ | _, _ | _⟩
    · rw [d, d', h1, h2, h3]
    · rw [c, c', h2, h3]
    · rw [b, b', h1, h3]
    · rw [a, a', h3]
  exact (measureReal_eq_measureReal_iff).mp key

/-- The null population of the table. -/
def sameNull : Measure Person :=
  blend halfRate (scaleLaw.map fun j => single 1 (wave j)) (Measure.dirac (single halfRate 0))

/-- The alternative population of the table. -/
def sameAlt : Measure Person :=
  blend halfRate (Measure.dirac (double 1 0 halfRate))
    (scaleLaw.map fun j => single halfRate (wave (j + 1)))

instance (f : ℕ → Person) : IsProbabilityMeasure (scaleLaw.map f) :=
  ⟨by rw [Measure.map_apply (Measurable.of_discrete (f := f)) .univ]; simp⟩

instance : IsProbabilityMeasure sameNull := by unfold sameNull; infer_instance
instance : IsProbabilityMeasure sameAlt := by unfold sameAlt; infer_instance

lemma integral_scale_map (f : ℕ → Person) {F : Person → ℝ} (hF : Measurable F) :
    ∫ p, F p ∂(scaleLaw.map f) = ∫ j, F (f j) ∂scaleLaw :=
  integral_map (Measurable.of_discrete (f := f)).aemeasurable hF.aestronglyMeasurable

lemma null_sameNull (L : ℕ) (hL : 1 ≤ L) : Null L sameNull := by
  refine Null.blend _ ?_ (null_dirac (rho_single L hL _ _))
  unfold Null
  rw [ae_map_iff (Measurable.of_discrete (f := fun j => single 1 (wave j))).aemeasurable
    (measurableSet_null L)]
  exact Filter.Eventually.of_forall fun j => rho_single L hL _ _

section values
variable {h g : ℝ≥0}

private lemma one_curve (j : ℕ) : (success (single 1 (wave j)) h : ℝ) = (wave j : ℝ) ^ (h : ℝ) := by
  rw [success_single]; simp

private lemma raised_curve (j : ℕ) : (success (single halfRate (wave (j + 1))) h : ℝ) =
    (1 + (wave j : ℝ) ^ (2 * (h : ℝ))) / 2 := by
  rw [success_single, wave_succ]; simp only [halfRate]; ring

private lemma first_curve (hh : 0 < h) :
    (success (double 1 0 halfRate) h : ℝ) = (1 / 2 : ℝ) ^ (h : ℝ) / 2 := by
  rw [success_double]
  have : ((0 : Rate) : ℝ) ^ (h : ℝ) = 0 := Real.zero_rpow (by exact_mod_cast hh.ne')
  rw [this]; simp [halfRate]

private lemma flat_curve (hh : 0 < h) : (success (single halfRate 0) h : ℝ) = 1 / 2 := by
  rw [success_flat _ hh]; norm_num [halfRate]

private lemma half_val : (halfRate : ℝ) = 1 / 2 := rfl

private lemma wave_mul (j : ℕ) (a b : ℝ) :
    (wave j : ℝ) ^ a * (wave j : ℝ) ^ b = (wave j : ℝ) ^ (a + b) :=
  (Real.rpow_add (by simp only [wave]; positivity) _ _).symm

lemma mean_sameNull (hh : 0 < h) : mean sameNull h = G h / 2 + 1 / 4 := by
  rw [mean, sameNull, integral_blend _ (integrable_successR _ h) (integrable_successR _ h),
    integral_scale_map _ (measurable_successR h), integral_dirac' _ _
    (measurable_successR h).stronglyMeasurable, flat_curve hh, half_val]
  simp_rw [one_curve]
  rw [← G]; ring

lemma mean_sameAlt (hh : 0 < h) :
    mean sameAlt h = ((1 / 2 : ℝ) ^ (h : ℝ) + 1 + G (2 * h)) / 4 := by
  rw [mean, sameAlt, integral_blend _ (integrable_successR _ h) (integrable_successR _ h),
    integral_scale_map _ (measurable_successR h), integral_dirac' _ _
    (measurable_successR h).stronglyMeasurable, first_curve hh, half_val]
  simp_rw [raised_curve]
  have hi : Integrable (fun j => (wave j : ℝ) ^ (2 * (h : ℝ))) scaleLaw := by
    simpa using integrable_scale (wave_pow_mem (2 * h))
  rw [integral_div, integral_add (integrable_const _) hi, G]
  simp only [integral_const, probReal_univ, smul_eq_mul, NNReal.coe_mul, NNReal.coe_ofNat]
  ring

lemma joint_sameNull (hh : 0 < h) (hg : 0 < g) : joint sameNull h g = G (h + g) / 2 + 1 / 8 := by
  rw [joint, sameNull, integral_blend _ (integrable_product _ h g) (integrable_product _ h g),
    integral_scale_map _ (measurable_product h g), integral_dirac' _ _
    (measurable_product h g).stronglyMeasurable, flat_curve hh, flat_curve hg, half_val]
  simp_rw [one_curve, wave_mul]
  rw [G, NNReal.coe_add]; ring

lemma joint_sameAlt (hh : 0 < h) (hg : 0 < g) : joint sameAlt h g =
    ((1 / 2 : ℝ) ^ ((h + g : ℝ≥0) : ℝ) + 1 + G (2 * h) + G (2 * g) + G (2 * (h + g))) / 8 := by
  rw [joint, sameAlt, integral_blend _ (integrable_product _ h g) (integrable_product _ h g),
    integral_scale_map _ (measurable_product h g), integral_dirac' _ _
    (measurable_product h g).stronglyMeasurable, first_curve hh, first_curve hg, half_val]
  simp_rw [raised_curve]
  have hi : ∀ z : ℝ≥0, Integrable (fun j => (wave j : ℝ) ^ (z : ℝ)) scaleLaw := fun z =>
    integrable_scale (wave_pow_mem z)
  have e : ∀ j, (1 + (wave j : ℝ) ^ (2 * (h : ℝ))) / 2 * ((1 + (wave j : ℝ) ^ (2 * (g : ℝ))) / 2) =
      (1 + (wave j : ℝ) ^ ((2 * h : ℝ≥0) : ℝ) + (wave j : ℝ) ^ ((2 * g : ℝ≥0) : ℝ)
        + (wave j : ℝ) ^ ((2 * (h + g) : ℝ≥0) : ℝ)) / 4 := fun j => by
    have := wave_mul j (2 * h) (2 * g)
    push_cast
    rw [mul_add, ← this]; ring
  simp_rw [e]
  have i1 : Integrable (fun j => 1 + (wave j : ℝ) ^ ((2 * h : ℝ≥0) : ℝ)) scaleLaw :=
    (integrable_const _).add (hi _)
  have i2 : Integrable (fun j => 1 + (wave j : ℝ) ^ ((2 * h : ℝ≥0) : ℝ)
      + (wave j : ℝ) ^ ((2 * g : ℝ≥0) : ℝ)) scaleLaw := i1.add (hi _)
  rw [integral_div, integral_add i2 (hi _), integral_add i1 (hi _),
    integral_add (integrable_const _) (hi _), G, G, G, NNReal.coe_add,
    Real.rpow_add (by norm_num : (0:ℝ) < 1 / 2)]
  simp only [integral_const, probReal_univ, smul_eq_mul]
  ring

end values

/-- Same-delay pairs have identical laws at every positive real delay. -/
theorem same_pairs {h : ℝ≥0} (hh : 0 < h) : pairLaw sameNull h h = pairLaw sameAlt h h := by
  have s1 := G_step h
  have s2 := G_step (2 * h)
  have m : mean sameNull h = mean sameAlt h := by
    rw [mean_sameNull hh, mean_sameAlt hh]; linarith
  refine pairLaw_ext m m ?_
  rw [joint_sameNull hh hh, joint_sameAlt hh hh, ← two_mul]
  linarith

/-- For different positive delays the probability of two successes is larger under the
alternative. This is the displayed difference at the end of Section 3.1. -/
theorem apart_pairs {h g : ℝ≥0} (hh : 0 < h) (hg : 0 < g) (hne : h ≠ g) :
    joint sameNull h g < joint sameAlt h g ∧ joint sameAlt h g - joint sameNull h g =
      1 / 8 * ∫ j, ((wave j : ℝ) ^ (h : ℝ) - (wave j : ℝ) ^ (g : ℝ)) ^ 2 ∂scaleLaw := by
  have hi : ∀ z : ℝ≥0, Integrable (fun j => (wave j : ℝ) ^ (z : ℝ)) scaleLaw := fun z =>
    integrable_scale (wave_pow_mem z)
  have e : ∀ j, ((wave j : ℝ) ^ (h : ℝ) - (wave j : ℝ) ^ (g : ℝ)) ^ 2 =
      (wave j : ℝ) ^ ((2 * h : ℝ≥0) : ℝ) + (wave j : ℝ) ^ ((2 * g : ℝ≥0) : ℝ)
        - 2 * (wave j : ℝ) ^ ((h + g : ℝ≥0) : ℝ) := fun j => by
    have h1 := wave_mul j h h
    have h2 := wave_mul j g g
    have h3 := wave_mul j h g
    push_cast
    rw [two_mul (h : ℝ), two_mul (g : ℝ), ← h1, ← h2, ← h3]; ring
  have i1 : Integrable (fun j => (wave j : ℝ) ^ ((2 * h : ℝ≥0) : ℝ)
      + (wave j : ℝ) ^ ((2 * g : ℝ≥0) : ℝ)) scaleLaw := (hi _).add (hi _)
  have i2 := (hi (h + g)).const_mul 2
  have val : ∫ j, ((wave j : ℝ) ^ (h : ℝ) - (wave j : ℝ) ^ (g : ℝ)) ^ 2 ∂scaleLaw =
      G (2 * h) + G (2 * g) - 2 * G (h + g) := by
    simp_rw [e]
    rw [integral_sub i1 i2, integral_add (hi _) (hi _), integral_const_mul]; rfl
  have diff : joint sameAlt h g - joint sameNull h g =
      1 / 8 * ∫ j, ((wave j : ℝ) ^ (h : ℝ) - (wave j : ℝ) ^ (g : ℝ)) ^ 2 ∂scaleLaw := by
    rw [val, joint_sameNull hh hg, joint_sameAlt hh hg]
    linarith [G_step (h + g)]
  refine ⟨?_, diff⟩
  have hpos : 0 < ∫ j, ((wave j : ℝ) ^ (h : ℝ) - (wave j : ℝ) ^ (g : ℝ)) ^ 2 ∂scaleLaw := by
    have hint : Integrable (fun j => ((wave j : ℝ) ^ (h : ℝ) - (wave j : ℝ) ^ (g : ℝ)) ^ 2)
        scaleLaw := by
      simp_rw [e]; exact i1.sub i2
    refine lt_of_le_of_ne (integral_nonneg fun j => sq_nonneg _) fun h0 => ?_
    have := (integral_eq_zero_iff_of_nonneg (fun j => sq_nonneg _) hint).mp h0.symm
    have hat : ∀ j, scaleLaw {j} ≠ 0 := fun j => by
      rw [scaleLaw, Measure.sum_apply _ (measurableSet_singleton _)]
      refine (ENNReal.tsum_eq_zero.not.mpr ?_)
      push Not
      exact ⟨j, by simp⟩
    have h1 := (ae_iff.mp this)
    have h2 : ((wave 0 : ℝ) ^ (h : ℝ) - (wave 0 : ℝ) ^ (g : ℝ)) ^ 2 = 0 := by
      by_contra hc
      exact hat 0 (measure_mono_null (by rintro _ rfl; exact hc) h1)
    have h3 : (wave 0 : ℝ) ^ (h : ℝ) = (wave 0 : ℝ) ^ (g : ℝ) := by
      have := pow_eq_zero_iff (two_ne_zero) |>.mp h2; linarith
    rw [show (wave 0 : ℝ) = 1 / 2 by simp [wave]] at h3
    have h4 := congrArg Real.log h3
    rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at h4
    exact hne (NNReal.coe_injective (mul_right_cancel₀
      (Real.log_neg (by norm_num) (by norm_num)).ne h4))
  linarith

/-- The mixed curve with failure probabilities 3/4, 7/8, 15/16 is far from every fit. -/
lemma rho_mixed {L : ℕ} (hL : 1 ≤ L) : gam ≤ rho L (double 1 0 halfRate) := by
  have v : ∀ c : ℕ, 0 < c → fails (double 1 0 halfRate) c = 1 - (1 / 2) ^ c / 2 := fun c hc => by
    rw [fails, first_curve (by exact_mod_cast hc)]; simp
  have := det_witness (L := L) (i := 0) hL (double 1 0 halfRate) one_pos
    (fun c _ => (fails_bounds _ _).2) (by
      simp only [det, day, pow_zero, mul_one]
      rw [v 1 (by norm_num), v 2 (by norm_num), v 3 (by norm_num)]; norm_num)
  simpa using this

lemma far_sameAlt {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (h0 : 0 < ε) (hε : ε ≤ gam / 2) :
    Far L ε sameAlt := by
  have hg : 0 < gam := by norm_num [gam]
  have hr := rho_mixed hL
  rw [Far, sameAlt, integral_blend _ (integrable_rho_sq hL _) (integrable_rho_sq hL _),
    integral_dirac' _ _ ((measurable_rho L).pow_const 2).stronglyMeasurable, half_val]
  have h2 : 0 ≤ ∫ p, rho L p ^ 2 ∂(scaleLaw.map fun j => single halfRate (wave (j + 1))) :=
    integral_nonneg fun p => sq_nonneg _
  nlinarith [mul_self_le_mul_self h0.le hε, mul_self_le_mul_self hg.le hr]

/-- Theorem 1.2, second assertion. -/
theorem same_delay_indistinguishable {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (h0 : 0 < ε)
    (hε : ε ≤ 3 / 10240) : ∃ P Q : Measure Person, IsProbabilityMeasure P ∧
      IsProbabilityMeasure Q ∧ Null L P ∧ Far L ε Q ∧
      ∀ h : ℝ≥0, 0 < h → pairLaw P h h = pairLaw Q h h :=
  ⟨sameNull, sameAlt, inferInstance, inferInstance, null_sameNull L hL,
    far_sameAlt hL h0 (hε.trans (by norm_num [gam])), fun _ hh => same_pairs hh⟩

end Retention
