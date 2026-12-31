import Retention.Increments
import Retention.Populations

/-! Theorem 1.2, first assertion. Exact pair laws on the menu determine the null. -/
noncomputable section
namespace Retention
open Set MeasureTheory
open scoped NNReal

/-- Two distinct answers of one person at delays h and g. The delays may be equal. -/
def answerPair (h g : ℝ≥0) (p : Person) : Measure (Bool × Bool) :=
  (answer (success p h)).prod (answer (success p g))

def pairLaw (P : Measure Person) (h g : ℝ≥0) : Measure (Bool × Bool) := P.bind (answerPair h g)

lemma answerPair_real (h g : ℝ≥0) (p : Person) (b c : Bool) :
    (answerPair h g p).real {(b, c)} = lik (success p h) b * lik (success p g) c := by
  rw [answerPair, ← singleton_prod_singleton, measureReal_prod_prod, answer_real, answer_real]

instance (h g : ℝ≥0) (p : Person) : IsProbabilityMeasure (answerPair h g p) := by
  unfold answerPair; infer_instance

lemma measurable_lik_success (h : ℝ≥0) (b : Bool) : Measurable fun p => lik (success p h) b :=
  (measurable_lik _).comp (measurable_subtype_coe.comp (measurable_success h))

lemma measurable_answerPair (h g : ℝ≥0) : Measurable (answerPair h g) := by
  refine Measure.measurable_of_measurable_coe _ fun s _ => ?_
  have : ∀ p, answerPair h g p s = ∑ r ∈ s.toFinite.toFinset,
      ENNReal.ofReal (lik (success p h) r.1 * lik (success p g) r.2) := fun p => by
    calc _ = ∑ r ∈ s.toFinite.toFinset, answerPair h g p {r} := by
          rw [sum_measure_singleton, Finite.coe_toFinset]
      _ = _ := Finset.sum_congr rfl fun r _ => by rw [← answerPair_real, ofReal_measureReal]
  simp_rw [this]
  exact Finset.measurable_sum _ fun r _ =>
    ((measurable_lik_success h _).mul (measurable_lik_success g _)).ennreal_ofReal

/-- Conditional independence, as in the text before (2.3). -/
lemma pairLaw_real (P : Measure Person) [IsProbabilityMeasure P] (h g : ℝ≥0) (b c : Bool) :
    (pairLaw P h g).real {(b, c)} = ∫ p, lik (success p h) b * lik (success p g) c ∂P := by
  rw [measureReal_def, pairLaw, Measure.bind_apply (measurableSet_singleton _)
    (measurable_answerPair h g).aemeasurable, ← integral_toReal]
  · exact integral_congr_ae (Filter.Eventually.of_forall fun p => answerPair_real h g p b c)
  · exact ((Measure.measurable_coe (measurableSet_singleton _)).comp
      (measurable_answerPair h g)).aemeasurable
  · exact Filter.Eventually.of_forall fun p => measure_lt_top _ _

/-- p_{hg}, the probability of two failures. -/
def twoFailures (P : Measure Person) (h g : ℕ) : ℝ := (pairLaw P h g).real {(false, false)}

lemma twoFailures_eq (P : Measure Person) [IsProbabilityMeasure P] (h g : ℕ) :
    twoFailures P h g = ∫ p, fails p h * fails p g ∂P := by
  rw [twoFailures, pairLaw_real]; rfl

lemma integrable_fails_mul (P : Measure Person) [IsProbabilityMeasure P] (h g : ℕ) :
    Integrable (fun p => fails p h * fails p g) P := by
  have m : ∀ h : ℕ, Measurable fun p => fails p h := fun h =>
    (measurable_pi_apply h).comp measurable_fails
  refine integrable_bounded ((m h).mul (m g)) (C := 1) (fun p => ?_) P
  have h1 := fails_bounds p h
  have h2 := fails_bounds p g
  change |fails p h * fails p g| ≤ 1
  rw [abs_of_nonneg (mul_nonneg h1.1 h2.1)]
  exact mul_unit h1.2 h2.1 h2.2

private lemma integral_four {f g h k : Person → ℝ} {P : Measure Person} (hf : Integrable f P)
    (hg : Integrable g P) (hh : Integrable h P) (hk : Integrable k P) :
    Integrable (fun p => f p + g p - h p - k p) P ∧ ∫ p, (f p + g p - h p - k p) ∂P =
      ∫ p, f p ∂P + ∫ p, g p ∂P - ∫ p, h p ∂P - ∫ p, k p ∂P := by
  have i1 : Integrable (fun p => f p + g p) P := hf.add hg
  have i2 : Integrable (fun p => f p + g p - h p) P := i1.sub hh
  exact ⟨i2.sub hk, by rw [integral_sub i2 hk, integral_sub i1 hh, integral_add hf hg]⟩

lemma det_products (p : Person) : det (fails p) 1 = fails p 1 * fails p 3 + fails p 1 * fails p 2
    - fails p 2 * fails p 2 - fails p 1 * fails p 1 := by
  simp only [det, mul_one]; ring

lemma integrable_det (P : Measure Person) [IsProbabilityMeasure P] :
    Integrable (fun p => det (fails p) 1) P := by
  have i := integrable_fails_mul P
  simp_rw [det_products]
  exact (integral_four (i 1 3) (i 1 2) (i 2 2) (i 1 1)).1

/-- Equation (2.3). -/
theorem mean_det (P : Measure Person) [IsProbabilityMeasure P] :
    ∫ p, det (fails p) 1 ∂P =
      twoFailures P 1 3 + twoFailures P 1 2 - twoFailures P 2 2 - twoFailures P 1 1 := by
  have i := integrable_fails_mul P
  simp_rw [twoFailures_eq, det_products]
  exact (integral_four (i 1 3) (i 1 2) (i 2 2) (i 1 1)).2

/-- The null holds exactly when four exact pair probabilities balance. -/
theorem null_iff_pairs {L : ℕ} (hL : 1 ≤ L) (P : Measure Person) [IsProbabilityMeasure P] :
    Null L P ↔
      twoFailures P 1 3 + twoFailures P 1 2 - twoFailures P 2 2 - twoFailures P 1 1 = 0 := by
  rw [← mean_det, integral_eq_zero_iff_of_nonneg (fun p => det_nonneg_person p 1)
    (integrable_det P)]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun p => (det_zero_iff hL p).symm)

/-- Theorem 1.2, first assertion. -/
theorem pairs_identify {L : ℕ} (hL : 1 ≤ L) (P Q : Measure Person) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q]
    (h : ∀ a ∈ dates L, ∀ b ∈ dates L, pairLaw P a b = pairLaw Q a b) :
    Null L P ↔ Null L Q := by
  have m : ∀ c, c = 1 ∨ c = 2 ∨ c = 3 → c ∈ dates L := fun c hc => one_mem_dates hL hc
  have e : ∀ a b, a ∈ dates L → b ∈ dates L → twoFailures P a b = twoFailures Q a b :=
    fun a b ha hb => by rw [twoFailures, twoFailures, h a ha b hb]
  rw [null_iff_pairs hL P, null_iff_pairs hL Q, e 1 3 (m 1 (by simp)) (m 3 (by simp)),
    e 1 2 (m 1 (by simp)) (m 2 (by simp)), e 2 2 (m 2 (by simp)) (m 2 (by simp)),
    e 1 1 (m 1 (by simp)) (m 1 (by simp))]

end Retention
