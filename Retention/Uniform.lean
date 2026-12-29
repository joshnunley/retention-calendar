import Retention.Propagation

/-! Deterministic core of the three-visit theorem. -/
noncomputable section
namespace Retention

def boundedByLast (L : ℕ) (y : ℕ → ℝ) : Prop :=
  ∀ h, menu L h → 0 ≤ y h ∧ y h ≤ y (terminal L)

def quiet : Fit := ⟨0,0,le_rfl,zero_le_one,le_rfl,zero_le_one⟩

def globalFit (L : ℕ) (y : ℕ → ℝ) (δ : ℝ) : Prop :=
  ∃ f : Fit, ∀ h, menu L h → |y h - f.val h| ≤ δ

lemma small_decline {L : ℕ} {y : ℕ → ℝ} {d : ℝ}
    (hy : boundedByLast L y) (hB : y (terminal L) ≤ d) : globalFit L y d := by
  refine ⟨quiet, fun h hh => ?_⟩
  obtain ⟨hn,hl⟩ := hy h hh
  simpa [Fit.val, quiet, abs_of_nonneg hn] using hl.trans hB

/-- Each scheduled triple has its own fitted parameters. Only the chosen
two-point match is used to construct the single witness for the conclusion. -/
theorem uniform_witness {L : ℕ} {y : ℕ → ℝ} {δ : ℝ}
    (hL : 1 ≤ L) (hy : boundedByLast L y) (hm : Matches L y)
    (hd : 0 ≤ δ) (hs : localFits L y δ) : globalFit L y (10000*δ) := by
  rcases le_or_gt (y (terminal L)) (10000*δ) with small|big
  · exact small_decline hy small
  have hB : 0 < y (terminal L) := by linarith
  have hη : δ / y (terminal L) < 1/10000 := (div_lt_iff₀ hB).mpr (by linarith)
  have hz : Approx L (normAt L y) (δ / y (terminal L)) :=
    fun _ hi _ hc => normalized_step hm hs hd (by linarith) hi hc
  obtain ⟨a, ha, high, first⟩ := hz.crossing hL
  obtain ⟨f, ht, hT⟩ := hm a ha
  let s := fun j => f.val j / y (terminal L)
  have hs' : Exact L s := fun _ hi c => f.point hi c hT hB
  have hit : normAt L y (day a) = s (day a) := by simp [normAt, s, ht]
  refine ⟨f, fun h hh => ?_⟩
  have r := hz.propagate hs' ha hη (div_nonneg hd hB.le) first hit high h hh
  unfold normAt s at r
  rw [← sub_div, abs_div, abs_of_pos hB, ← mul_div_assoc, div_le_div_iff_of_pos_right hB] at r
  exact r.trans (by linarith)

end Retention
