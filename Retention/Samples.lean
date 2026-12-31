import Retention.Main

/-! Small checks of the definitions of the experiment. They are not used by the theorems. -/
noncomputable section
namespace Retention
open Set MeasureTheory

lemma far_outlier {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 224) :
    Far L ε (Measure.dirac outlier) := by
  rw [Far, integral_dirac' _ _ ((measurable_rho L).pow_const 2).stronglyMeasurable]
  exact pow_le_pow_left₀ h0.le (h1.trans (outlier_distance hL)) 2

/-- Both hypotheses have members, and they exclude each other. -/
theorem Controls.populations {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 224) :
    (∃ P : Measure Person, IsProbabilityMeasure P ∧ Null L P) ∧
    (∃ Q : Measure Person, IsProbabilityMeasure Q ∧ Far L ε Q) ∧
    ∀ P : Measure Person, Null L P → ¬ Far L ε P := by
  refine ⟨⟨Measure.dirac (single 1 0), inferInstance, null_dirac (rho_single L hL _ _)⟩,
    ⟨Measure.dirac outlier, inferInstance, far_outlier hL h0 h1⟩, fun P hP hf => ?_⟩
  rw [Far, hP.integral] at hf
  linarith [pow_pos h0 2]

/-- A rule that never rejects and a rule that always rejects both fail, whatever the schedule. -/
theorem Controls.constant_rules {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 224)
    {ι : Type} [Fintype ι] (c : ι → Counts L) :
    ¬ (Plan.design ⟨c, ∅⟩).Valid ε ∧ ¬ (Plan.design ⟨c, univ⟩).Valid ε := by
  constructor
  · intro h
    have h2 := h.2 (Measure.dirac outlier) inferInstance (far_outlier hL h0 h1)
    rw [Plan.design_power] at h2
    simp only [Plan.power, measureReal_empty] at h2
    norm_num at h2
  · intro h
    have h2 := h.1 (Measure.dirac (single 1 0)) inferInstance (null_dirac (rho_single L hL _ _))
    rw [Plan.design_power] at h2
    simp only [Plan.power, probReal_univ] at h2
    norm_num at h2

/-- With three binary digits, (7/8)² = 49/64 is rounded down to 6/8 and (7/8)³ to 5/8. -/
theorem Controls.rounding : power 3 7 2 = 6 ∧ power 3 7 3 = 5 ∧ products 3 = 4 := by
  simp [power, products]

end Retention
