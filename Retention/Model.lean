import Retention.Anchor
import Retention.Uniform
import Mathlib.Analysis.Convex.Integral

/-! The individual retention measure, including any permanent mass at one. -/
noncomputable section
namespace Retention
open Set MeasureTheory

abbrev Rate := Icc (0 : ℝ) 1

def failure (μ : Measure Rate) (h : ℕ) : ℝ :=
  1 - ∫ u : Rate, (u : ℝ)^h ∂μ

variable (μ : Measure Rate) [IsProbabilityMeasure μ]

lemma moment_integrable (h : ℕ) : Integrable (fun u : Rate => (u : ℝ)^h) μ := by
  have hc : Continuous (fun u : Rate => (u : ℝ)^h) := by fun_prop
  apply Integrable.of_bound hc.aestronglyMeasurable 1
  exact Filter.Eventually.of_forall fun u => by
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg u.property.1 h)]
    exact pow_le_one₀ u.property.1 u.property.2

lemma failure_integral (h : ℕ) :
    failure μ h = ∫ u : Rate, 1 - (u : ℝ)^h ∂μ := by
  rw [integral_sub (integrable_const (1:ℝ)) (moment_integrable μ h)]
  simp [failure]

lemma failure_bounds (h : ℕ) : 0 ≤ failure μ h ∧ failure μ h ≤ 1 := by
  constructor
  · rw [failure_integral]
    exact integral_nonneg fun u => sub_nonneg.mpr (pow_le_one₀ u.property.1 u.property.2)
  · exact sub_le_self _ (integral_nonneg fun u => pow_nonneg u.property.1 h)

lemma failure_mono : Monotone (failure μ) := by
  intro a b hab
  exact sub_le_sub_left (integral_mono (moment_integrable μ b) (moment_integrable μ a)
    (fun u => pow_le_pow_of_le_one u.property.1 u.property.2 hab)) _

lemma power_moment (t m : ℕ) :
    (1-failure μ t)^m ≤ 1-failure μ (m*t) := by
  let f := fun u : Rate => (u : ℝ)^t
  have h₁ : ∀ᵐ u ∂μ, f u ∈ Ici 0 :=
    Filter.Eventually.of_forall fun u => pow_nonneg u.property.1 t
  have h₂ : Integrable ((fun x : ℝ => x^m) ∘ f) μ := by
    simpa only [f, Function.comp_def, ← pow_mul] using moment_integrable μ (t*m)
  have hp := (convexOn_pow (𝕜 := ℝ) m).map_integral_le (by fun_prop) isClosed_Ici h₁
    (moment_integrable μ t) h₂
  simpa only [failure,sub_sub_cancel,Nat.mul_comm m t,f,← pow_mul] using hp

lemma model_matches (L : ℕ) : Matches L (failure μ) := by
  intro i hi
  have hp := power_moment μ (day i) (ratio L i)
  rw [terminal_mul hi] at hp
  obtain ⟨f,ha,hb⟩ := exact_anchor (day_pos i)
    (lt_of_lt_of_le (by decide) (ratio_ge L i)) (failure_bounds μ _).1
    (failure_mono μ (day_lt hi).le) (failure_bounds μ _).2 hp
  rw [terminal_mul hi] at hb
  exact ⟨f,ha,hb⟩

lemma menu_le_terminal {h L : ℕ} (hh : menu L h) : h ≤ terminal L := by
  obtain ⟨i,hi,rfl|rfl|rfl⟩ := hh
  · exact (day_lt hi).le
  · exact triple_le hi (by decide)
  · exact triple_le hi (by decide)

theorem calendar_witness {L : ℕ} {δ : ℝ} (hL : 1 ≤ L) (hd : 0 ≤ δ)
    (hs : localFits L (failure μ) δ) : globalFit L (failure μ) (10000*δ) :=
  uniform_witness hL
    (fun h hh => ⟨(failure_bounds μ h).1, failure_mono μ (menu_le_terminal hh)⟩)
    (model_matches μ L) hd hs

end Retention
