import Retention.PairBound

/-! The slowly rising curves (6.2) and their distance from every single-rate curve. -/
noncomputable section
namespace Retention
open Set MeasureTheory

/-- The common part of (6.2), (1/4L) ∑_{j<L} (1-r_j^h) with r_j = 2^(-1/2^j). -/
def drift (L h : ℕ) : ℝ := (∑ j ∈ Finset.range L, (1 - (root (j + 1) : ℝ) ^ h)) / (4 * L)

section curve
variable (L : ℕ) [NeZero L]

lemma size_pos : (0:ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)

omit [NeZero L] in
lemma drift_mono : Monotone (drift L) := fun h g hg => by
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => ?_) (by positivity)
  linarith [pow_le_pow_of_le_one (root (j + 1)).2.1 (root (j + 1)).2.2 hg]

lemma drift_mem (h : ℕ) : 0 ≤ drift L h ∧ drift L h ≤ 1 / 4 := by
  have hL := size_pos L
  constructor
  · refine div_nonneg (Finset.sum_nonneg fun j _ => ?_) (by positivity)
    linarith [pow_le_one₀ (n := h) (root (j + 1)).2.1 (root (j + 1)).2.2]
  · rw [drift, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : ∑ j ∈ Finset.range L, (1 - (root (j + 1) : ℝ) ^ h) ≤ ∑ _j ∈ Finset.range L, (1:ℝ) :=
      Finset.sum_le_sum fun j _ => by linarith [pow_nonneg (root (j + 1)).2.1 h]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
    linarith

/-- Doubling the delay raises the curve by at most 1/(4L). -/
lemma drift_double (h : ℕ) : drift L (2 * h) ≤ drift L h + 1 / (4 * L) := by
  have hL := size_pos L
  have h1 : ∑ j ∈ Finset.range L, (1 - (root (j + 1) : ℝ) ^ (2 * h)) =
      ∑ j ∈ Finset.range L, (1 - (root (j + 1) : ℝ) ^ h) +
        ((root L : ℝ) ^ h - (root 0 : ℝ) ^ h) := by
    rw [← Finset.sum_range_sub (fun j => (root j : ℝ) ^ h) L, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_mul, root_sq]; ring
  have h2 : (root L : ℝ) ^ h - (root 0 : ℝ) ^ h ≤ 1 := by
    linarith [pow_le_one₀ (n := h) (root L).2.1 (root L).2.2, pow_nonneg (root 0).2.1 h]
  rw [drift, drift, ← add_div, h1]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- On a local triple the curve moves by at most 1/(2L). -/
lemma drift_local {t h : ℕ} (hh : h = t ∨ h = 2 * t ∨ h = 3 * t) :
    |drift L h - drift L t| ≤ 1 / (2 * L) := by
  have hL := size_pos L
  have h1 := drift_double L t
  have h2 := drift_double L (2 * t)
  have h3 : drift L t ≤ drift L h := drift_mono L (by omega)
  have h4 : drift L h ≤ drift L (2 * (2 * t)) := drift_mono L (by omega)
  have h5 : 1 / (2 * (L:ℝ)) = 1 / (4 * L) + 1 / (4 * L) := by field_simp; norm_num
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- The geometric sum behind ∑(1-r_j) ≤ 2. -/
lemma sum_first (n : ℕ) :
    ∑ j ∈ Finset.range n, (1 - (root (j + 1) : ℝ) ^ 1) ≤ 3 / 2 - 3 * (1 - (root (n + 1) : ℝ)) := by
  have half : ∀ j, 1 / 2 ≤ (root (j + 1) : ℝ) := fun j => by
    calc (1 / 2 : ℝ) = (root (0 + 1) : ℝ) ^ day 0 := (root_day 0).symm
      _ = root (0 + 1) := by simp [day]
      _ ≤ _ := root_mono (by omega)
  induction n with
  | zero =>
    have := root_day 0
    simp only [day, pow_zero, pow_one] at this
    rw [Finset.sum_range_zero, this]; norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_one]
    have h1 := root_sq (n + 1)
    have h2 := half (n + 1)
    have h3 := (root (n + 1 + 1)).2.2
    nlinarith

lemma drift_one : drift L 1 ≤ 3 / (8 * L) := by
  have hL := size_pos L
  have h1 := sum_first L
  have h2 := (root (L + 1)).2.2
  rw [drift, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma drift_terminal : 7 / 32 ≤ drift L (terminal L) := by
  have hL := size_pos L
  rw [drift, div_le_div_iff₀ (by norm_num) (by positivity)]
  have : ∑ _j ∈ Finset.range L, (7 / 8 : ℝ) ≤
      ∑ j ∈ Finset.range L, (1 - (root (j + 1) : ℝ) ^ terminal L) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have h1 : day j * 3 ≤ terminal L := by
      rw [mul_comm]; exact triple_le (Finset.mem_range.mp hj) le_rfl
    have h2 := pow_le_pow_of_le_one (root (j + 1)).2.1 (root (j + 1)).2.2 h1
    rw [pow_mul, root_day] at h2
    linarith
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  linarith

/-- The mass at zero, A = 1/4+v/8. -/
def level (v : Rate) : ℝ := 1 / 4 + v / 8

lemma level_mem (v : Rate) : 1 / 4 ≤ level v ∧ level v ≤ 3 / 8 := by
  have := v.2; unfold level; constructor <;> linarith [this.1, this.2]

/-- Mass A at zero, mass 1/(4L) at each r_j, and the remainder at one. -/
def slowLaw (v : Rate) : Measure Rate :=
  ENNReal.ofReal (level v) • Measure.dirac 0 +
    (ENNReal.ofReal (3 / 4 - level v) • Measure.dirac 1 +
      ∑ j ∈ Finset.range L, ENNReal.ofReal (1 / (4 * L)) • Measure.dirac (root (j + 1)))

lemma integral_slowLaw (v : Rate) {f : Rate → ℝ} (hf : Measurable f) :
    ∫ u, f u ∂(slowLaw L v) = level v * f 0 + ((3 / 4 - level v) * f 1 +
      (∑ j ∈ Finset.range L, f (root (j + 1))) / (4 * L)) := by
  have hL := size_pos L
  have hA := level_mem v
  have hi : ∀ (a : ℝ) (u : Rate), Integrable f (ENNReal.ofReal a • Measure.dirac u) := fun a u =>
    (integrable_dirac' hf.stronglyMeasurable (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hv : ∀ (a : ℝ) (u : Rate), 0 ≤ a → ∫ x, f x ∂(ENNReal.ofReal a • Measure.dirac u) = a * f u :=
    fun a u ha => by
      rw [integral_smul_measure, integral_dirac' _ _ hf.stronglyMeasurable,
        ENNReal.toReal_ofReal ha, smul_eq_mul]
  rw [slowLaw, integral_add_measure (hi _ _) ((hi _ _).add_measure
      (integrable_finsetSum_measure.mpr fun j _ => hi _ _)),
    integral_add_measure (hi _ _) (integrable_finsetSum_measure.mpr fun j _ => hi _ _),
    integral_finsetSum_measure fun j _ => hi _ _, hv _ _ (by linarith), hv _ _ (by linarith),
    Finset.sum_congr rfl fun j _ => hv _ (root (j + 1)) (by positivity), ← Finset.mul_sum]
  ring

instance (v : Rate) : IsProbabilityMeasure (slowLaw L v) := ⟨by
  have hL := size_pos L
  have hA := level_mem v
  simp only [slowLaw, Measure.add_apply, Measure.finsetSum_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hL.le, ← ENNReal.ofReal_add (by linarith)
    (by positivity), ← ENNReal.ofReal_add (by linarith) (by
      have : 0 ≤ (L:ℝ) * (1 / (4 * L)) := by positivity
      linarith), ← ENNReal.ofReal_one]
  congr 1
  field_simp; ring⟩

/-- A person with the curve (6.2). -/
def slowPerson (v : Rate) : Person := (0, ⟨slowLaw L v, inferInstance⟩)

lemma measurable_slowPerson : Measurable (slowPerson L) := by
  refine measurable_const.prodMk (Measurable.subtype_mk
    (Measure.measurable_of_measurable_coe _ fun s _ => ?_))
  have hl : Measurable level := by unfold level; fun_prop
  simp only [slowLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  exact (hl.ennreal_ofReal.mul_const _).add
    (((measurable_const.sub hl).ennreal_ofReal.mul_const _).add measurable_const)

/-- Equation (6.2). -/
lemma fails_slow (v : Rate) {h : ℕ} (hh : 0 < h) :
    fails (slowPerson L v) h = level v + drift L h := by
  have hL := size_pos L
  rw [fails, success_eq]
  simp only [slowPerson, ProbabilityMeasure.coe_mk]
  rw [integral_slowLaw L v (measurable_rate_pow _)]
  have h0 : (0 : ℝ) ^ (((h : ℕ) : NNReal) : ℝ) = 0 :=
    Real.zero_rpow (by simpa using hh.ne')
  have h1 : ((1 : Rate) : ℝ) ^ (((h : ℕ) : NNReal) : ℝ) = 1 := Real.one_rpow _
  have h2 : ∀ j, (root (j + 1) : ℝ) ^ (((h : ℕ) : NNReal) : ℝ) = (root (j + 1) : ℝ) ^ h :=
    fun j => by rw [NNReal.coe_natCast, Real.rpow_natCast]
  simp only [h0, h1, h2, drift, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Icc.coe_zero]
  field_simp; ring

/-- Every curve (6.2) is at distance at least 1/200 from the class when L ≥ 16. -/
theorem rho_slow (hL : 16 ≤ L) (v : Rate) : 1 / 200 ≤ rho L (slowPerson L v) := by
  have hLr : (16:ℝ) ≤ L := by exact_mod_cast hL
  have hT : 0 < terminal L := by have := day_pos (L - 1); unfold terminal; omega
  have hTm : terminal L ∈ dates L := mem_dates.mpr ⟨L - 1, by omega, .inr (.inr rfl)⟩
  refine le_loss (dates_nonempty (by omega)) fun f => ?_
  by_contra hc
  push Not at hc
  have h1 := abs_lt.mp (hc 1 (one_mem_dates (by omega) (.inl rfl)))
  have h2 := abs_lt.mp (hc 2 (one_mem_dates (by omega) (.inr (.inl rfl))))
  have h3 := abs_lt.mp (hc _ hTm)
  rw [fails_slow L v (by norm_num)] at h1 h2
  rw [fails_slow L v hT] at h3
  have hA := level_mem v
  have d1 := (drift_mem L 1).1
  have d2 := drift_double L 1
  have d3 := drift_one L
  have d4 := drift_terminal L
  have e1 : 1 / (4 * (L:ℝ)) ≤ 1 / 64 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith
  have e2 : 3 / (8 * (L:ℝ)) ≤ 3 / 128 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); linarith
  rw [mul_one] at d2
  simp only [Fit.val, pow_one] at h1 h2 h3
  -- the first two dates force a small factor
  have hv : f.v ≤ 11 / 100 := by
    have : f.b * (1 - f.v ^ 2) - f.b * (1 - f.v) = f.v * (f.b * (1 - f.v)) := by ring
    by_contra hv
    push Not at hv
    nlinarith [mul_le_mul hv.le (by linarith : (49 / 200 : ℝ) ≤ f.b * (1 - f.v)) (by norm_num)
      f.v₀]
  -- a small factor leaves no room for a late rise
  have hr : f.b * (1 - f.v ^ terminal L) - f.b * (1 - f.v) ≤ f.v := by
    have h5 := pow_nonneg f.v₀ (terminal L)
    nlinarith [mul_nonneg f.b₀ h5, mul_le_mul_of_nonneg_right f.b₁ f.v₀]
  linarith

end curve
end Retention
