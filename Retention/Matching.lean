import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Retention.Losses

/-! Lemma 2.1. Any two positive dates have an exact admissible fit. -/
noncomputable section
namespace Retention
open Set MeasureTheory

/-- Jensen's inequality for the power g/h, giving 1-y(h) ≤ (1-y(g))^(h/g). -/
lemma power_moment_real (μ : Measure Rate) [IsProbabilityMeasure μ] {h g : ℕ} (hh : 0 < h)
    (hg : h < g) : (1 - failure μ h) ^ ((g : ℝ) / h) ≤ 1 - failure μ g := by
  have hp : (0:ℝ) < h := by exact_mod_cast hh
  have hr : 1 ≤ (g : ℝ) / h := (one_le_div hp).mpr (by exact_mod_cast hg.le)
  have he : ∀ u : Rate, ((u : ℝ) ^ h) ^ ((g : ℝ) / h) = (u : ℝ) ^ g := fun u => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul u.2.1, mul_div_cancel₀ _ hp.ne', Real.rpow_natCast]
  have h2 : Integrable ((fun x : ℝ => x ^ ((g : ℝ) / h)) ∘ fun u : Rate => (u : ℝ) ^ h) μ := by
    simpa only [Function.comp_def, he] using moment_integrable μ g
  have := (convexOn_rpow hr).map_integral_le
    (Real.continuous_rpow_const (by linarith)).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall fun u : Rate => pow_nonneg u.2.1 h) (moment_integrable μ h) h2
  simpa only [failure, sub_sub_cancel, he] using this

/-- Lemma 2.1 in terms of the individual law. -/
theorem two_dates (μ : Measure Rate) [IsProbabilityMeasure μ] {h g : ℕ} (hh : 0 < h)
    (hg : h < g) : ∃ f : Fit, f.val h = failure μ h ∧ f.val g = failure μ g := by
  have hmono := failure_mono μ hg.le
  have hh0 := failure_bounds μ h
  have hg0 := failure_bounds μ g
  rcases hg0.1.eq_or_lt with h0 | hY
  · refine ⟨quiet, ?_, ?_⟩ <;> simp only [Fit.val, quiet, zero_mul] <;> linarith
  have hgp : 0 < g := by omega
  have hgr : (0:ℝ) < g := by exact_mod_cast hgp
  have hhr : (0:ℝ) < h := by exact_mod_cast hh
  -- v₀ is the terminal root
  obtain ⟨v₀, hv0, hv1, hvg⟩ : ∃ v₀ : ℝ, 0 ≤ v₀ ∧ v₀ < 1 ∧ v₀ ^ g = 1 - failure μ g := by
    refine ⟨(1 - failure μ g) ^ ((g : ℝ)⁻¹), Real.rpow_nonneg (by linarith) _, ?_, ?_⟩
    · exact Real.rpow_lt_one (by linarith) (by linarith) (inv_pos.mpr hgr)
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), inv_mul_cancel₀ hgr.ne',
        Real.rpow_one]
  have hvh : 1 - v₀ ^ h ≤ failure μ h := by
    by_contra hc
    have hlt : v₀ ^ h < 1 - failure μ h := by linarith
    have := Real.rpow_lt_rpow (pow_nonneg hv0 h) hlt (div_pos hgr hhr)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv0, mul_div_cancel₀ _ hhr.ne', Real.rpow_natCast,
      hvg] at this
    linarith [power_moment_real μ hh hg]
  have hden : ∀ v ∈ Icc 0 v₀, 0 < 1 - v ^ g := fun v hv => by
    linarith [pow_lt_one₀ hv.1 (hv.2.trans_lt hv1) hgp.ne']
  have hc : ContinuousOn (fun v : ℝ => (1 - v ^ h) / (1 - v ^ g)) (Icc 0 v₀) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun v hv => (hden v hv).ne'
  have hmem : failure μ h / failure μ g ∈
      Icc ((1 - v₀ ^ h) / (1 - v₀ ^ g)) ((1 - (0:ℝ) ^ h) / (1 - (0:ℝ) ^ g)) := by
    rw [zero_pow hh.ne', zero_pow hgp.ne', hvg, sub_sub_cancel, sub_zero, div_one]
    exact ⟨div_le_div_of_nonneg_right hvh hY.le, (div_le_one hY).mpr hmono⟩
  obtain ⟨v, hv, hve⟩ := intermediate_value_Icc' hv0 hc hmem
  have hd := hden v hv
  have hle : failure μ g ≤ 1 - v ^ g := by
    linarith [pow_le_pow_left₀ hv.1 hv.2 g]
  refine ⟨⟨failure μ g / (1 - v ^ g), v, div_nonneg hY.le hd.le, (div_le_one hd).mpr hle, hv.1,
    hv.2.trans hv1.le⟩, ?_, ?_⟩
  · change (1 - v ^ h) / (1 - v ^ g) = _ at hve
    rw [Fit.val, div_mul_eq_mul_div, mul_div_assoc, hve, mul_div_cancel₀ _ hY.ne']
  · exact div_mul_cancel₀ _ hd.ne'

/-- Lemma 2.1 for the curves in (1.1). Only positivity and the order of the dates matter. -/
theorem matching (p : Person) {h g : ℕ} (hh : 0 < h) (hg : h < g) :
    ∃ b v : Rate, fails p h = b * (1 - (v : ℝ) ^ h) ∧ fails p g = b * (1 - (v : ℝ) ^ g) := by
  obtain ⟨f, h1, h2⟩ := two_dates (mix p) hh hg
  rw [fails_eq]
  exact ⟨⟨f.b, f.b₀, f.b₁⟩, ⟨f.v, f.v₀, f.v₁⟩, h1.symm, h2.symm⟩

end Retention
