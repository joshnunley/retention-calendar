import Mathlib.Analysis.Complex.ExponentialBounds
import Retention.Divergence
import Retention.Populations

/-! A small fraction of exceptional participants (Section 6.1). -/
noncomputable section
namespace Retention
open Set MeasureTheory

/-- The dates at which the schedule asks at least one item. -/
def attended {L : ℕ} (k : Counts L) : Finset (dates L) := Finset.univ.filter fun h => k h ≠ 0

section blend
variable {L : ℕ} {k : Counts L} (w : Rate) (P Q : Measure Person) [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q]

lemma record_blend (r : Record k) : (recordLaw (blend w P Q) k).real {r} =
    (1 - w) * (recordLaw P k).real {r} + w * (recordLaw Q k).real {r} := by
  rw [recordLaw_real, recordLaw_real, recordLaw_real,
    integral_blend w (integrable_score P r) (integrable_score Q r)]

variable {P Q}

lemma Covers.blend (h : Covers P Q k) : Covers P (blend w P Q) k := fun r hr => by
  rw [record_blend, hr, h r hr]; ring

/-- Equation (6.1) for the χ² divergence, χ²(P_π‖P) = π²χ²(Q‖P). -/
lemma blend_energy (h : Covers P Q k) :
    recordEnergy P (Retention.blend w P Q) k = 1 + (w : ℝ) ^ 2 * (recordEnergy P Q k - 1) := by
  have point : ∀ r : Record k, (recordLaw (Retention.blend w P Q) k).real {r} ^ 2 /
      (recordLaw P k).real {r} = (1 - w) ^ 2 * (recordLaw P k).real {r} +
        2 * (1 - w) * w * (recordLaw Q k).real {r} +
        w ^ 2 * ((recordLaw Q k).real {r} ^ 2 / (recordLaw P k).real {r}) := fun r => by
    rw [record_blend]
    by_cases h0 : (recordLaw P k).real {r} = 0
    · simp [h0, h r h0]
    · field_simp; ring
  unfold recordEnergy energy
  rw [Finset.sum_congr rfl fun r _ => point r, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, sum_real_univ, sum_real_univ]
  ring

omit [IsProbabilityMeasure P] in
/-- If the null law dominates a third of the contaminating law, the second moment is at most 3. -/
lemma dominated_energy (h : ∀ r : Record k, (recordLaw Q k).real {r} ≤
    3 * (recordLaw P k).real {r}) : Covers P Q k ∧ recordEnergy P Q k ≤ 3 := by
  constructor
  · intro r hr
    have := h r
    rw [hr, mul_zero] at this
    exact le_antisymm this measureReal_nonneg
  · calc recordEnergy P Q k ≤ ∑ r : Record k, 3 * (recordLaw Q k).real {r} := by
          refine Finset.sum_le_sum fun r _ => ?_
          have hq : 0 ≤ (recordLaw Q k).real {r} := measureReal_nonneg
          refine div_le_of_le_mul₀ measureReal_nonneg (by positivity) ?_
          nlinarith [mul_le_mul_of_nonneg_left (h r) hq]
      _ = 3 := by rw [← Finset.mul_sum, sum_real_univ, mul_one]

end blend

/-- The comparison of a null population with a slightly contaminated one. -/
theorem contaminated_bound {L : ℕ} (hL : 1 ≤ L) {ι : Type} [Fintype ι] (d : Design L ι) {ε E : ℝ}
    (hv : d.Valid ε) (w : Rate) (P Q : Measure Person) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : Null L P) (hQ : ε ^ 2 ≤ w * ∫ p, rho L p ^ 2 ∂Q)
    (h : ∀ s i, Covers P Q ((d.plan s).counts i) ∧ recordEnergy P Q ((d.plan s).counts i) ≤ E) :
    13 / 9 ≤ Real.exp (Fintype.card ι * ((w : ℝ) ^ 2 * E)) := by
  refine d.comparison hv P (blend w P Q) hP ?_ (fun s i => (h s i).1.blend w) fun s i => ?_
  · rw [Far, integral_blend w (integrable_rho_sq hL P) (integrable_rho_sq hL Q), hP.integral]
    linarith
  · rw [blend_energy w (h s i).1]
    nlinarith [mul_le_mul_of_nonneg_left (h s i).2 (sq_nonneg (w : ℝ)), sq_nonneg (w : ℝ)]

lemma exp_quarter {x : ℝ} (hx : x ≤ 1 / 4) : Real.exp x < 13 / 9 := by
  refine (Real.exp_le_exp.mpr hx).trans_lt ?_
  have h4 : Real.exp (1 / 4) ^ 4 < (13 / 9) ^ 4 := by
    rw [← Real.exp_nat_mul]
    have : ((4:ℕ):ℝ) * (1 / 4) = 1 := by norm_num
    rw [this]
    exact Real.exp_one_lt_d9.trans (by norm_num)
  exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) h4

end Retention
