import Mathlib.MeasureTheory.Integral.Prod
import Retention.Losses

/-! Lemma 2.2. The determinant of successive failure increments. -/
noncomputable section
namespace Retention
open Set MeasureTheory

/-- D_t(y) = y₁(y₃-y₂)-(y₂-y₁)² with y_i = y(it). -/
def det (y : ℕ → ℝ) (t : ℕ) : ℝ :=
  y t * (y (3 * t) - y (2 * t)) - (y (2 * t) - y t) ^ 2

variable (μ : Measure Rate) [IsProbabilityMeasure μ]

private lemma bounded_integrable {f : Rate → ℝ} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun u => hC u trivial)

omit [IsProbabilityMeasure μ] in
private lemma integral_combo {f g h : Rate → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hh : Integrable h μ) (a b c : ℝ) : ∫ u, (a * f u - b * g u + c * h u) ∂μ =
      a * ∫ u, f u ∂μ - b * ∫ u, g u ∂μ + c * ∫ u, h u ∂μ := by
  have h1 : Integrable (fun u => a * f u - b * g u) μ := (hf.const_mul a).sub (hg.const_mul b)
  rw [integral_add h1 (hh.const_mul c), integral_sub (hf.const_mul a) (hg.const_mul b),
    integral_const_mul, integral_const_mul, integral_const_mul]

/-- The moments of orders 0, 1, 2 of the weighted law. -/
lemma increment_moments (t : ℕ) :
    failure μ t = ∫ u : Rate, (1 - (u : ℝ) ^ t) ∂μ ∧
    failure μ (2 * t) - failure μ t = ∫ u : Rate, (1 - (u : ℝ) ^ t) * (u : ℝ) ^ t ∂μ ∧
    failure μ (3 * t) - failure μ (2 * t) =
      ∫ u : Rate, (1 - (u : ℝ) ^ t) * ((u : ℝ) ^ t) ^ 2 ∂μ := by
  refine ⟨failure_integral μ t, ?_, ?_⟩
  · rw [failure, failure, sub_sub_sub_cancel_left,
      ← integral_sub (moment_integrable μ _) (moment_integrable μ _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [two_mul, pow_add]; ring
  · rw [failure, failure, sub_sub_sub_cancel_left,
      ← integral_sub (moment_integrable μ _) (moment_integrable μ _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    have h2 : (u : ℝ) ^ (2 * t) = ((u : ℝ) ^ t) ^ 2 := by rw [← pow_mul, mul_comm]
    have h3 : (u : ℝ) ^ (3 * t) = ((u : ℝ) ^ t) ^ 3 := by rw [← pow_mul, mul_comm]
    simp only [h2, h3]; ring

/-- Equation (2.2). -/
theorem det_variance (t : ℕ) : det (failure μ) t = 1 / 2 * ∫ u : Rate, ∫ w : Rate,
    (1 - (u : ℝ) ^ t) * (1 - (w : ℝ) ^ t) * ((u : ℝ) ^ t - (w : ℝ) ^ t) ^ 2 ∂μ ∂μ := by
  obtain ⟨h0, h1, h2⟩ := increment_moments μ t
  set m0 := ∫ u : Rate, (1 - (u : ℝ) ^ t) ∂μ
  set m1 := ∫ u : Rate, (1 - (u : ℝ) ^ t) * (u : ℝ) ^ t ∂μ
  set m2 := ∫ u : Rate, (1 - (u : ℝ) ^ t) * ((u : ℝ) ^ t) ^ 2 ∂μ
  have i0 : Integrable (fun u : Rate => 1 - (u : ℝ) ^ t) μ := bounded_integrable μ (by fun_prop)
  have i1 : Integrable (fun u : Rate => (1 - (u : ℝ) ^ t) * (u : ℝ) ^ t) μ :=
    bounded_integrable μ (by fun_prop)
  have i2 : Integrable (fun u : Rate => (1 - (u : ℝ) ^ t) * ((u : ℝ) ^ t) ^ 2) μ :=
    bounded_integrable μ (by fun_prop)
  have inner : ∀ u : Rate, ∫ w : Rate,
      (1 - (u : ℝ) ^ t) * (1 - (w : ℝ) ^ t) * ((u : ℝ) ^ t - (w : ℝ) ^ t) ^ 2 ∂μ =
      m0 * ((1 - (u : ℝ) ^ t) * ((u : ℝ) ^ t) ^ 2) - 2 * m1 * ((1 - (u : ℝ) ^ t) * (u : ℝ) ^ t)
        + m2 * (1 - (u : ℝ) ^ t) := fun u => by
    have := integral_combo μ i0 i1 i2 ((1 - (u : ℝ) ^ t) * ((u : ℝ) ^ t) ^ 2)
      (2 * ((1 - (u : ℝ) ^ t) * (u : ℝ) ^ t)) (1 - (u : ℝ) ^ t)
    calc _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun w => by ring)
      _ = _ := this
      _ = _ := by ring
  simp_rw [inner]
  rw [integral_combo μ i2 i1 i0, det, h1, h2, h0]
  ring

theorem det_nonneg (t : ℕ) : 0 ≤ det (failure μ) t := by
  rw [det_variance]
  refine mul_nonneg (by norm_num) (integral_nonneg fun u => integral_nonneg fun w => ?_)
  have hu : 0 ≤ 1 - (u : ℝ) ^ t := sub_nonneg.mpr (pow_le_one₀ u.2.1 u.2.2)
  have hw : 0 ≤ 1 - (w : ℝ) ^ t := sub_nonneg.mpr (pow_le_one₀ w.2.1 w.2.2)
  positivity

/-- A zero determinant at t = 1 leaves one moving factor, besides permanent retention. -/
theorem single_of_det (h : det (failure μ) 1 = 0) : ∃ f : Fit, ∀ i, failure μ i = f.val i := by
  obtain ⟨h0, h1, h2⟩ := increment_moments μ 1
  simp only [mul_one, pow_one] at h0 h1 h2
  set m0 := ∫ u : Rate, (1 - (u : ℝ)) ∂μ
  set m1 := ∫ u : Rate, (1 - (u : ℝ)) * (u : ℝ) ∂μ
  set m2 := ∫ u : Rate, (1 - (u : ℝ)) * (u : ℝ) ^ 2 ∂μ
  have i0 : Integrable (fun u : Rate => 1 - (u : ℝ)) μ := bounded_integrable μ (by fun_prop)
  have i1 : Integrable (fun u : Rate => (1 - (u : ℝ)) * (u : ℝ)) μ :=
    bounded_integrable μ (by fun_prop)
  have i2 : Integrable (fun u : Rate => (1 - (u : ℝ)) * (u : ℝ) ^ 2) μ :=
    bounded_integrable μ (by fun_prop)
  have hdet : m0 * m2 = m1 ^ 2 := by
    simp only [det, mul_one, h2, h1] at h
    rw [h0] at h; linarith
  have hu : ∀ u : Rate, 0 ≤ 1 - (u : ℝ) := fun u => sub_nonneg.mpr u.2.2
  have hm0 : 0 ≤ m0 := integral_nonneg hu
  rcases hm0.eq_or_lt with hz | hpos
  · -- everything is permanent
    have hae := (integral_eq_zero_iff_of_nonneg (μ := μ) hu i0).mp hz.symm
    refine ⟨quiet, fun i => ?_⟩
    rw [failure_integral, show quiet.val i = 0 by simp [Fit.val, quiet]]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae] with u hu
    have hu' : 1 - (u : ℝ) = 0 := hu
    have : (u : ℝ) = 1 := by linarith
    simp [this]
  set c := m1 / m0
  have hc : m1 = c * m0 := (div_mul_cancel₀ _ hpos.ne').symm
  have hsq : ∫ u : Rate, (1 - (u : ℝ)) * ((u : ℝ) - c) ^ 2 ∂μ = 0 := by
    have hh := integral_combo μ i2 i1 i0 1 (2 * c) (c ^ 2)
    rw [one_mul] at hh
    refine (integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)).trans (hh.trans ?_)
    · ring
    change m2 - 2 * c * m1 + c ^ 2 * m0 = 0
    have : m0 * (m2 - 2 * c * m1 + c ^ 2 * m0) = 0 := by
      rw [mul_add, mul_sub, hdet, hc]; ring
    exact (mul_eq_zero.mp this).resolve_left hpos.ne'
  have hae := (integral_eq_zero_iff_of_nonneg (μ := μ)
    (fun u : Rate => mul_nonneg (hu u) (sq_nonneg ((u : ℝ) - c))) (bounded_integrable μ (by
      have h1 : Continuous fun u : Rate => (u : ℝ) - c := continuous_subtype_val.sub continuous_const
      have h2 : Continuous fun u : Rate => 1 - (u : ℝ) := continuous_const.sub continuous_subtype_val
      exact h2.mul (h1.pow 2)))).mp hsq
  have hcase : ∀ᵐ u : Rate ∂μ, (u : ℝ) = 1 ∨ (u : ℝ) = c := by
    filter_upwards [hae] with u hu
    rcases mul_eq_zero.mp hu with h | h
    · left; linarith
    · right; linarith [pow_eq_zero_iff (two_ne_zero) |>.mp h]
  have hc0 : 0 ≤ c := div_nonneg (integral_nonneg fun u => mul_nonneg (hu u) u.2.1) hm0
  have hc1 : c ≤ 1 := by
    rw [div_le_one hpos]
    exact integral_mono i1 i0 fun u => mul_le_of_le_one_right (hu u) u.2.2
  have hclt : c < 1 := by
    refine lt_of_le_of_ne hc1 fun he => hpos.ne' (integral_eq_zero_of_ae ?_)
    filter_upwards [hcase] with u hu
    rcases hu with h | h <;> simp [h, he]
  have hle : m0 ≤ 1 - c := by
    calc m0 ≤ ∫ _ : Rate, (1 - c) ∂μ := integral_mono_ae i0 (integrable_const _) (by
          filter_upwards [hcase] with u hu
          rcases hu with h | h <;> simp [h, hc1])
      _ = 1 - c := by simp
  have hd : 0 < 1 - c := by linarith
  refine ⟨⟨m0 / (1 - c), c, div_nonneg hm0 hd.le, (div_le_one hd).mpr hle, hc0, hc1⟩, fun i => ?_⟩
  have key : failure μ i * (1 - c) = m0 * (1 - c ^ i) := by
    rw [failure_integral, ← integral_mul_const, ← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [hcase] with u hu
    rcases hu with h | h
    · simp [h]
    · simp only [h]; ring
  rw [Fit.val, div_mul_eq_mul_div, eq_div_iff hd.ne', key]

lemma det_fit (f : Fit) (t : ℕ) : det f.val t = 0 := by
  have h2 : f.v ^ (2 * t) = (f.v ^ t) ^ 2 := by rw [← pow_mul, mul_comm]
  have h3 : f.v ^ (3 * t) = (f.v ^ t) ^ 3 := by rw [← pow_mul, mul_comm]
  simp only [det, Fit.val, h2, h3]; ring

lemma one_mem_dates {L : ℕ} (hL : 1 ≤ L) {c : ℕ} (hc : c = 1 ∨ c = 2 ∨ c = 3) : c ∈ dates L :=
  mem_dates.mpr ⟨0, hL, by rcases hc with rfl | rfl | rfl <;> simp [day]⟩

/-- Lemma 2.2, first part. -/
theorem det_nonneg_person (p : Person) (t : ℕ) : 0 ≤ det (fails p) t := by
  rw [fails_eq]; exact det_nonneg _ t

theorem det_zero_iff {L : ℕ} (hL : 1 ≤ L) (p : Person) : det (fails p) 1 = 0 ↔ rho L p = 0 := by
  rw [rho, loss_eq_zero (dates_nonempty hL)]
  constructor
  · intro h
    rw [fails_eq] at h ⊢
    obtain ⟨f, hf⟩ := single_of_det _ h
    exact ⟨f, fun i _ => hf i⟩
  · rintro ⟨f, hf⟩
    rw [← det_fit f 1]
    simp only [det, mul_one]
    rw [hf 1 (one_mem_dates hL (by simp)), hf 2 (one_mem_dates hL (by simp)),
      hf 3 (one_mem_dates hL (by simp))]

/-- The constant γ of Theorem 1.2. -/
def gam : ℝ := 3 / 5120

/-- Changing two nondecreasing triples by at most d moves the determinant by at most 10b₀d. -/
lemma det_change {a1 a2 a3 z1 z2 z3 b d : ℝ} (ha0 : 0 ≤ a1) (ha1 : a1 ≤ a2) (ha2 : a2 ≤ a3)
    (hab : a3 ≤ b) (hz0 : 0 ≤ z1) (hz1 : z1 ≤ z2) (hz2 : z2 ≤ z3) (hdb : d ≤ b)
    (h1 : |a1 - z1| ≤ d) (h2 : |a2 - z2| ≤ d) (h3 : |a3 - z3| ≤ d)
    (hz : z1 * (z3 - z2) - (z2 - z1) ^ 2 = 0) :
    a1 * (a3 - a2) - (a2 - a1) ^ 2 ≤ 10 * b * d := by
  rw [abs_le] at h1 h2 h3
  have hd : 0 ≤ d := by linarith
  have hb : 0 ≤ b := by linarith
  have e1 : a1 * ((a3 - a2) - (z3 - z2)) ≤ b * (2 * d) := by
    calc _ ≤ a1 * (2 * d) := mul_le_mul_of_nonneg_left (by linarith) ha0
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have e2 : (a1 - z1) * (z3 - z2) ≤ d * (2 * b) := by
    calc _ ≤ d * (z3 - z2) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hd
  have e3 : ((z2 - z1) - (a2 - a1)) * ((z2 - z1) + (a2 - a1)) ≤ 2 * d * (3 * b) := by
    calc _ ≤ 2 * d * ((z2 - z1) + (a2 - a1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith [e1, e2, e3, hz]

/-- Equation (2.1). -/
theorem det_witness {L i : ℕ} (hi : i < L) (p : Person) {b : ℝ} (hb : 0 < b)
    (hy : ∀ c, c = 1 ∨ c = 2 ∨ c = 3 → fails p (c * day i) ≤ b)
    (hd : 3 * b ^ 2 / 512 ≤ det (fails p) (day i)) : gam * b ≤ rho L p := by
  by_contra hc
  push Not at hc
  have hL : 1 ≤ L := by omega
  obtain ⟨f, hf⟩ := (loss_spec (fails p) (dates_nonempty hL)).1
  have m1 : day i ∈ dates L := mem_dates.mpr ⟨i, hi, Or.inl rfl⟩
  have m2 : 2 * day i ∈ dates L := mem_dates.mpr ⟨i, hi, Or.inr (Or.inl rfl)⟩
  have m3 : 3 * day i ∈ dates L := mem_dates.mpr ⟨i, hi, Or.inr (Or.inr rfl)⟩
  have hdb : rho L p ≤ b := by unfold gam at hc; linarith
  have := det_change (b := b) (d := rho L p) (fails_bounds p (day i)).1
    (fails_mono p (by omega : day i ≤ 2 * day i)) (fails_mono p (by omega : 2 * day i ≤ 3 * day i))
    (hy 3 (by simp)) (f.nonneg _) (f.mono (by omega : day i ≤ 2 * day i))
    (f.mono (by omega : 2 * day i ≤ 3 * day i)) hdb (hf _ m1) (hf _ m2) (hf _ m3) (det_fit f _)
  have h4 : 10 * b * rho L p < 10 * b * (gam * b) := mul_lt_mul_of_pos_left hc (by linarith)
  have h5 : 10 * b * (gam * b) = 3 * b ^ 2 / 512 := by unfold gam; ring
  unfold det at hd
  linarith

end Retention
