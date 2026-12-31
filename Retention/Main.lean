import Retention.Digits
import Retention.Identify
import Retention.LocalTriples
import Retention.Operations
import Retention.PairBound
import Retention.SameDelay
import Retention.Slopes
import Retention.TwoDates

/-! The numbered statements of the paper. Lemma 4.1 is `slopes`. -/
noncomputable section
namespace Retention
open Set MeasureTheory
open scoped NNReal

/-- Lemma 2.1. -/
theorem lemma_matching (p : Person) {h g : ℕ} (hh : 0 < h) (hg : h < g) :
    ∃ b v : Rate, ∀ x, x = h ∨ x = g → fails p x = b * (1 - (v : ℝ) ^ x) := by
  obtain ⟨b, v, h1, h2⟩ := matching p hh hg
  exact ⟨b, v, by rintro x (rfl | rfl) <;> assumption⟩

/-- Lemma 2.2. The scales are t = 2^i with i < L. -/
theorem lemma_increments {L : ℕ} (hL : 1 ≤ L) (p : Person) :
    (∀ i < L, 0 ≤ det (fails p) (day i)) ∧ (det (fails p) 1 = 0 ↔ rho L p = 0) ∧
    ∀ i < L, ∀ b : ℝ, 0 < b → b ≤ 1 →
      (∀ c, c = 1 ∨ c = 2 ∨ c = 3 → fails p (c * day i) ≤ b) →
        3 * b ^ 2 / 512 ≤ det (fails p) (day i) → gam * b ≤ rho L p :=
  ⟨fun i _ => det_nonneg_person p (day i), det_zero_iff hL p,
    fun _ hi _ hb _ hy hd => det_witness hi p hb hy hd⟩

/-- The total number of answers, 3NR. -/
lemma total_answers (L a : ℕ) : ∑ i, ∑ h, (finitePlan L a).counts i h =
    3 * Fintype.card (Cohort L × Fin (groupSize a)) * answersEach L a := by
  have : ∀ i : Cohort L × Fin (groupSize a), ∑ h, (finitePlan L a).counts i h =
      3 * answersEach L a := fun i => visits_total i.1.2
  rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

/-- The total number of visits, 3N. -/
lemma total_visits {L : ℕ} (hL : 1 ≤ L) (a : ℕ) :
    ∑ i, (attended ((finitePlan L a).counts i)).card =
      3 * Fintype.card (Cohort L × Fin (groupSize a)) := by
  have : ∀ i : Cohort L × Fin (groupSize a), (attended ((finitePlan L a).counts i)).card = 3 := by
    intro i
    rw [← triple_card i.1.2, ← Finset.card_map (Function.Embedding.subtype _)]
    congr 1
    ext x
    simp only [attended, finitePlan, visits, Finset.mem_map, Function.Embedding.coe_subtype,
      Subtype.exists, exists_and_right, exists_eq_right]
    constructor
    · rintro ⟨_, h⟩
      by_contra hc
      simp [hc] at h
    · intro h
      exact ⟨cohort_subset i.1.2 h, by simpa [h] using (answersEach_pos hL a).ne'⟩
  rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

/-- Theorem 1.1. The four parts are the inequality (1.4), the test with the costs (1.5), and the
two restrictions on attendance. In the second part the input is a reciprocal power of two 2^(-a) in
(ε/2,ε], which always exists. The plan `finitePlan L a` is the schedule of the 2L-1 cohorts with an
explicit integer rule. The last bound charges `width`² for each of the `work` operations on
integers with at most `width` digits. -/
theorem three_visits :
    (∀ L : ℕ, ∀ hL : 1 ≤ L, ∀ p : Person, rho L p ≤ 10000 * worst hL (fails p)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
      (∃ a : ℕ, ε / 2 < 1 / 2 ^ a ∧ 1 / 2 ^ a ≤ ε) ∧
      ∀ a : ℕ, ε / 2 < 1 / 2 ^ a → 1 / 2 ^ a ≤ ε → ∃ N R : ℕ,
        N = Fintype.card (Cohort L × Fin (groupSize a)) ∧
        (∀ i h, (finitePlan L a).counts i h = if (h : ℕ) ∈ (i.1 : Finset ℕ) then R else 0) ∧
        (N : ℝ) ≤ C * (L / ε ^ 2) ∧
        (R : ℝ) ≤ C * (Real.log (2 * L / ε) / ε ^ 2) ∧
        ∑ i, (attended ((finitePlan L a).counts i)).card = 3 * N ∧
        ∑ i, ∑ h, (finitePlan L a).counts i h = 3 * N * R ∧
        ((3 * N * R : ℕ) : ℝ) ≤ C * (L * Real.log (2 * L / ε) / ε ^ 4) ∧
        (∀ P : Measure Person, IsProbabilityMeasure P →
          (Null L P → (finitePlan L a).power P < 1 / 3) ∧
          (Far L ε P → 1 - (finitePlan L a).power P < 1 / 3)) ∧
        (finitePlan L a).design.Valid ε ∧
        (work L a : ℝ) * (width L a : ℝ) ^ 2 ≤ C * (L / ε) ^ 8) ∧
    (∀ C₁ : ℝ, 0 < C₁ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ (ι : Type) [Fintype ι] (d : Design 1 ι),
        (∀ s i, (attended ((d.plan s).counts i)).card ≤ 2) → d.Valid ε →
          C₁ * ((1 : ℕ) / ε ^ 2) < Fintype.card ι) ∧
    (∀ C₁ C₂ : ℝ, 0 < C₁ → 0 < C₂ → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∀ ε : ℝ, ε = (L : ℝ) ^ (-(2 / 3) : ℝ) → ∀ (ι : Type) [Fintype ι] (d : Design L ι),
        (∀ s i, ∃ j < L, ∀ h : dates L, (d.plan s).counts i h ≠ 0 →
          (h : ℕ) = day j ∨ (h : ℕ) = 2 * day j ∨ (h : ℕ) = 3 * day j) →
        (Fintype.card ι : ℝ) ≤ C₁ * (L / ε ^ 2) →
        (∀ s i h, ((d.plan s).counts i h : ℝ) ≤ C₂ * (Real.log (2 * L / ε) / ε ^ 2)) →
        ¬ d.Valid ε) := by
  refine ⟨fun L hL p => three_visit_bound hL p, ?_, fun C hC => two_dates_insufficient hC,
    fun C₁ C₂ h1 h2 => local_triples_insufficient h1 h2⟩
  obtain ⟨C, hC, hall⟩ := finite_test
  refine ⟨C + 3 * C ^ 2, by positivity, fun L hL ε h0 h1 => ⟨exists_dyadic h0 (by linarith),
    fun a ha1 ha2 => ?_⟩⟩
  obtain ⟨_, hN, hR, herr, hwork⟩ := hall L hL ε h0 h1 a ha1 ha2
  have hLr : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hlog : 0 ≤ Real.log (2 * L / ε) :=
    Real.log_nonneg ((one_le_div h0).mpr (by linarith))
  have hle : ∀ x : ℝ, 0 ≤ x → C * x ≤ (C + 3 * C ^ 2) * x := fun x hx =>
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg C]) hx
  refine ⟨_, answersEach L a, rfl, fun _ _ => rfl, hN.trans (hle _ (by positivity)),
    hR.trans (hle _ (by positivity)), total_visits hL a, total_answers L a, ?_, herr, ⟨?_, ?_⟩,
    hwork.trans (hle _ (by positivity))⟩
  · push_cast
    have h2 := mul_le_mul hN hR (Nat.cast_nonneg _) (by positivity)
    have hx : 0 ≤ (L : ℝ) * Real.log (2 * L / ε) / ε ^ 4 := by positivity
    calc _ = 3 * ((Fintype.card (Cohort L × Fin (groupSize a)) : ℝ) * answersEach L a) := by ring
      _ ≤ 3 * (C * (L / ε ^ 2) * (C * (Real.log (2 * L / ε) / ε ^ 2))) := by linarith
      _ = 3 * C ^ 2 * (L * Real.log (2 * L / ε) / ε ^ 4) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hx
  · intro P _ hP
    rw [Plan.design_power]; exact ((herr P inferInstance).1 hP).le
  · intro P _ hP
    rw [Plan.design_power]; exact ((herr P inferInstance).2 hP).le

/-- Theorem 1.2. Exact pair laws on the menu determine whether H₀ holds, same-delay pairs do not,
and any prescheduled test with at most two answers per person needs γ⁴L²/(36ε⁴) people. -/
theorem two_answers {L : ℕ} (hL : 1 ≤ L) :
    (∀ P Q : Measure Person, IsProbabilityMeasure P → IsProbabilityMeasure Q →
      (∀ h ∈ dates L, ∀ g ∈ dates L, pairLaw P h g = pairLaw Q h g) → (Null L P ↔ Null L Q)) ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 3 / 10240 →
      (∃ P Q : Measure Person, IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ Null L P ∧
        Far L ε Q ∧ ∀ h : ℝ≥0, 0 < h → pairLaw P h h = pairLaw Q h h) ∧
      ∀ (ι : Type) [Fintype ι] (d : Design L ι),
        (∀ s i, ∑ h, (d.plan s).counts i h ≤ 2) → d.Valid ε →
          (3 / 5120 : ℝ) ^ 4 / 36 * (L ^ 2 / ε ^ 4) ≤ Fintype.card ι :=
  ⟨fun P Q _ _ h => pairs_identify hL P Q h, fun _ h0 hε =>
    ⟨same_delay_indistinguishable hL h0 hε, fun _ _ d htwo hv => two_answers_bound hL h0 hε d htwo hv⟩⟩

end Retention
