import Retention.Experiment

/-! Mixtures of populations used in the comparisons. -/
noncomputable section
namespace Retention
open Set MeasureTheory

lemma mul_unit {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb ha).trans hb'

/-- Replace a draw from P by a draw from Q with probability w. -/
def blend (w : Rate) (P Q : Measure Person) : Measure Person :=
  ENNReal.ofReal (1 - w) • P + ENNReal.ofReal w • Q

instance (w : Rate) (P Q : Measure Person) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (blend w P Q) := ⟨by
  simp only [blend, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr w.2.2) w.2.1]
  simp⟩

lemma integral_blend (w : Rate) {P Q : Measure Person} {f : Person → ℝ} (hP : Integrable f P)
    (hQ : Integrable f Q) :
    ∫ p, f p ∂(blend w P Q) = (1 - w) * ∫ p, f p ∂P + w * ∫ p, f p ∂Q := by
  rw [blend, integral_add_measure (hP.smul_measure ENNReal.ofReal_ne_top)
      (hQ.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr w.2.2), ENNReal.toReal_ofReal w.2.1]
  rfl

lemma Null.blend {L : ℕ} (w : Rate) {P Q : Measure Person} (hP : Null L P) (hQ : Null L Q) :
    Null L (blend w P Q) := by
  unfold Null Retention.blend
  rw [ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure hP _, Measure.ae_smul_measure hQ _⟩

lemma integrable_bounded {f : Person → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ p, |f p| ≤ C)
    (P : Measure Person) [IsFiniteMeasure P] : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hb)

lemma integrable_rho_sq {L : ℕ} (hL : 1 ≤ L) (P : Measure Person) [IsFiniteMeasure P] :
    Integrable (fun p => rho L p ^ 2) P :=
  integrable_bounded ((measurable_rho L).pow_const 2) (C := 1) (fun p => by
    have := rho_mem hL p
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ this.1 this.2) P

lemma Null.integral {L : ℕ} {P : Measure Person} (h : Null L P) : ∫ p, rho L p ^ 2 ∂P = 0 :=
  integral_eq_zero_of_ae (by filter_upwards [h] with p hp; simp [hp])

lemma measurableSet_null (L : ℕ) : MeasurableSet {p : Person | rho L p = 0} :=
  measurable_rho L (measurableSet_singleton 0)

/-- Everyone has the same curve. -/
lemma null_dirac {L : ℕ} {p : Person} (h : rho L p = 0) : Null L (Measure.dirac p) :=
  (ae_dirac_iff (measurableSet_null L)).mpr h

/-- The equally weighted population of finitely many curves. -/
def evenly {J : Type} [Fintype J] (f : J → Person) : Measure Person :=
  ∑ j, ENNReal.ofReal (1 / Fintype.card J) • Measure.dirac (f j)

instance {J : Type} [Fintype J] [Nonempty J] (f : J → Person) :
    IsProbabilityMeasure (evenly f) := ⟨by
  have hc : (0:ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  simp only [evenly, Measure.finsetSum_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul hc.le, mul_one_div_cancel hc.ne', ENNReal.ofReal_one]⟩

lemma integral_evenly {J : Type} [Fintype J] (f : J → Person) {F : Person → ℝ}
    (hF : Measurable F) : ∫ p, F p ∂(evenly f) = (∑ j, F (f j)) / Fintype.card J := by
  have hi : ∀ j, Integrable F (ENNReal.ofReal (1 / Fintype.card J) • Measure.dirac (f j)) :=
    fun j => (integrable_dirac' hF.stronglyMeasurable (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [evenly, integral_finsetSum_measure fun j _ => hi j, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_smul_measure, integral_dirac' _ _ hF.stronglyMeasurable,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  ring

lemma null_evenly {L : ℕ} {J : Type} [Fintype J] {f : J → Person} (h : ∀ j, rho L (f j) = 0) :
    Null L (evenly f) := by
  unfold Null evenly
  rw [ae_finsetSum_measure_iff]
  exact fun j _ => Measure.ae_smul_measure (null_dirac (h j)) _

/-- A person mixing two factors equally, with amplitude b, x(h) = 1-b+b(v^h+w^h)/2. -/
def double (b v w : Rate) : Person := (⟨1 - b, by
    have := b.2; constructor <;> linarith [this.1, this.2]⟩,
  ⟨ENNReal.ofReal (1 / 2) • Measure.dirac v + ENNReal.ofReal (1 / 2) • Measure.dirac w, ⟨by
    simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩⟩)

lemma success_double (b v w : Rate) (h : NNReal) : (success (double b v w) h : ℝ) =
    1 - b + b * (((v : ℝ) ^ (h : ℝ) + (w : ℝ) ^ (h : ℝ)) / 2) := by
  have hi : ∀ z : Rate, Integrable (fun u : Rate => (u : ℝ) ^ (h : ℝ)) (Measure.dirac z) :=
    fun z => integrable_rate_pow _ h
  rw [success_eq]
  simp only [double, ProbabilityMeasure.coe_mk]
  rw [integral_add_measure ((hi v).smul_measure ENNReal.ofReal_ne_top)
      ((hi w).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by norm_num)]
  simp only [smul_eq_mul]
  ring

/-- The constant success probability 1/2 at positive delays. -/
def halfRate : Rate := ⟨1 / 2, by norm_num, by norm_num⟩

lemma success_flat (b : Rate) {h : NNReal} (hh : 0 < h) :
    (success (single b 0) h : ℝ) = 1 - b := by
  rw [success_single]
  have : ((0 : Rate) : ℝ) ^ (h : ℝ) = 0 := Real.zero_rpow (by exact_mod_cast hh.ne')
  rw [this]; ring

end Retention
