import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.MeasurableIntegral
import Retention.CalendarLoss

/-! One person's floor and law of rates, and the success curve (1.1) at every delay h ≥ 0. -/
noncomputable section
namespace Retention
open Set MeasureTheory
open scoped NNReal

/-- The floor a and the law F of the retention factor. The measurable structure is the product
of the Borel sets with the usual one on probability measures. -/
abbrev Person := Rate × ProbabilityMeasure Rate

lemma rate_pow_mem (u : Rate) (h : ℝ≥0) : (u : ℝ) ^ (h : ℝ) ∈ Icc (0:ℝ) 1 :=
  ⟨Real.rpow_nonneg u.2.1 _, Real.rpow_le_one u.2.1 u.2.2 h.2⟩

lemma measurable_rate_pow (h : ℝ≥0) : Measurable fun u : Rate => (u : ℝ) ^ (h : ℝ) :=
  measurable_subtype_coe.pow_const _

lemma integrable_rate_pow (μ : Measure Rate) [IsFiniteMeasure μ] (h : ℝ≥0) :
    Integrable (fun u : Rate => (u : ℝ) ^ (h : ℝ)) μ :=
  Integrable.of_bound (measurable_rate_pow h).aestronglyMeasurable 1 <|
    Filter.Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (rate_pow_mem u h).1]
      exact (rate_pow_mem u h).2

lemma integral_rate_pow_mem (F : ProbabilityMeasure Rate) (h : ℝ≥0) :
    ∫ u, (u : ℝ) ^ (h : ℝ) ∂(F : Measure Rate) ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg fun u => (rate_pow_mem u h).1, ?_⟩
  calc _ ≤ ∫ _ : Rate, (1:ℝ) ∂(F : Measure Rate) :=
        integral_mono (integrable_rate_pow _ h) (integrable_const _) fun u => (rate_pow_mem u h).2
    _ = 1 := by simp

/-- Equation (1.1), x(h) = a + (1-a) ∫ u^h dF(u). -/
def success (p : Person) (h : ℝ≥0) : Rate :=
  ⟨p.1 + (1 - p.1) * ∫ u, (u : ℝ) ^ (h : ℝ) ∂(p.2 : Measure Rate), by
    have ha := p.1.2
    have hi := integral_rate_pow_mem p.2 h
    constructor
    · exact add_nonneg ha.1 (mul_nonneg (sub_nonneg.mpr ha.2) hi.1)
    · nlinarith [mul_le_mul_of_nonneg_left hi.2 (sub_nonneg.mpr ha.2)]⟩

lemma success_eq (p : Person) (h : ℝ≥0) : (success p h : ℝ) =
    p.1 + (1 - p.1) * ∫ u, (u : ℝ) ^ (h : ℝ) ∂(p.2 : Measure Rate) := rfl

/-- The known baseline. -/
lemma success_zero (p : Person) : success p 0 = 1 := by
  apply Subtype.ext
  simp [success_eq]

/-- Failure probabilities at whole delays, in the form used for the individual comparison. -/
def fails (p : Person) (h : ℕ) : ℝ := 1 - success p h

/-- Permanent retention is moved into the law, μ = aδ₁ + (1-a)F. -/
def mix (p : Person) : Measure Rate :=
  ENNReal.ofReal p.1 • Measure.dirac 1 + ENNReal.ofReal (1 - p.1) • (p.2 : Measure Rate)

instance (p : Person) : IsProbabilityMeasure (mix p) := ⟨by
  simp only [mix, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add p.1.2.1 (sub_nonneg.mpr p.1.2.2)]
  simp⟩

lemma integral_mix (p : Person) {f : Rate → ℝ} (hf : Integrable f (p.2 : Measure Rate)) :
    ∫ u, f u ∂(mix p) = p.1 * f 1 + (1 - p.1) * ∫ u, f u ∂(p.2 : Measure Rate) := by
  have h1 : Integrable f (Measure.dirac (1 : Rate)) := integrable_dirac (by simp)
  rw [mix, integral_add_measure (h1.smul_measure ENNReal.ofReal_ne_top)
      (hf.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal p.1.2.1, ENNReal.toReal_ofReal (sub_nonneg.mpr p.1.2.2)]
  simp

lemma success_mix (p : Person) (h : ℝ≥0) :
    (success p h : ℝ) = ∫ u, (u : ℝ) ^ (h : ℝ) ∂(mix p) := by
  rw [integral_mix p (integrable_rate_pow _ h), success_eq]
  simp

/-- y(h) = ∫ (1-u^h) dμ(u), at whole delays. -/
lemma fails_eq (p : Person) : fails p = failure (mix p) := by
  funext h
  simp [fails, failure, success_mix]

lemma fails_bounds (p : Person) (h : ℕ) : 0 ≤ fails p h ∧ fails p h ≤ 1 := by
  rw [fails_eq]; exact failure_bounds _ h

lemma fails_mono (p : Person) : Monotone (fails p) := by
  rw [fails_eq]; exact failure_mono _

lemma measurable_success (h : ℝ≥0) : Measurable fun p : Person => success p h := by
  apply Measurable.subtype_mk
  let κ : ProbabilityTheory.Kernel (ProbabilityMeasure Rate) Rate := ⟨fun F => F, measurable_subtype_coe⟩
  have hk : Measurable fun F : ProbabilityMeasure Rate =>
      ∫ u, (u : ℝ) ^ (h : ℝ) ∂(F : Measure Rate) :=
    (StronglyMeasurable.integral_kernel (κ := κ) (measurable_rate_pow h).stronglyMeasurable).measurable
  have ha : Measurable fun p : Person => (p.1 : ℝ) := measurable_subtype_coe.comp measurable_fst
  exact ha.add ((measurable_const.sub ha).mul (hk.comp measurable_snd))

lemma measurable_fails : Measurable fails :=
  .of_eval fun h => measurable_const.sub (measurable_subtype_coe.comp (measurable_success (h : ℕ)))

/-- A person whose curve is one exponential above a floor, x(h) = 1-b+b v^h. -/
def single (b v : Rate) : Person := (⟨1 - b, by
  have := b.2; constructor <;> linarith [this.1, this.2]⟩, ⟨Measure.dirac v, inferInstance⟩)

lemma success_single (b v : Rate) (h : ℝ≥0) :
    (success (single b v) h : ℝ) = 1 - b + b * (v : ℝ) ^ (h : ℝ) := by
  simp [success_eq, single]

lemma fails_single (b v : Rate) (h : ℕ) :
    fails (single b v) h = b * (1 - (v : ℝ) ^ h) := by
  simp [fails, success_single]; ring

end Retention
