import Retention.Person

/-! The loss as a function of the curve, and the distance ρ to the menu-wide null. -/
noncomputable section
namespace Retention
open Set MeasureTheory

lemma loss_le {y : ℕ → ℝ} {A : Finset ℕ} (ha : A.Nonempty) {f : Fit} {d : ℝ}
    (h : closeOn y f A d) : loss y A ≤ d := (loss_spec y ha).2 f d h

lemma le_loss {y : ℕ → ℝ} {A : Finset ℕ} (ha : A.Nonempty) {d : ℝ}
    (h : ∀ f : Fit, ∃ i ∈ A, d ≤ |y i - f.val i|) : d ≤ loss y A := by
  obtain ⟨f, hf⟩ := (loss_spec y ha).1
  obtain ⟨i, hi, hd⟩ := h f
  exact hd.trans (hf i hi)

lemma loss_subset (y : ℕ → ℝ) {A B : Finset ℕ} (ha : A.Nonempty) (hs : A ⊆ B) :
    loss y A ≤ loss y B := by
  obtain ⟨f, hf⟩ := (loss_spec y (ha.mono hs)).1
  exact loss_le ha fun i hi => hf i (hs hi)

lemma loss_near {y z : ℕ → ℝ} {A : Finset ℕ} (ha : A.Nonempty) {d : ℝ}
    (h : ∀ i ∈ A, |y i - z i| ≤ d) : loss y A ≤ loss z A + d := by
  obtain ⟨f, hf⟩ := (loss_spec z ha).1
  refine loss_le (f := f) ha fun i hi => ?_
  have := abs_sub_le (y i) (z i) (f.val i)
  linarith [h i hi, hf i hi]

/-- The loss vanishes exactly when one admissible curve passes through all the values. -/
lemma loss_eq_zero {y : ℕ → ℝ} {A : Finset ℕ} (ha : A.Nonempty) :
    loss y A = 0 ↔ ∃ f : Fit, ∀ i ∈ A, y i = f.val i := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := (loss_spec y ha).1
    refine ⟨f, fun i hi => ?_⟩
    have := hf i hi
    rw [h] at this
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm this (abs_nonneg _)))
  · rintro ⟨f, hf⟩
    refine le_antisymm (loss_le (f := f) ha fun i hi => ?_) (loss_nonneg y ha)
    simp [hf i hi]

lemma loss_le_one {y : ℕ → ℝ} {A : Finset ℕ} (ha : A.Nonempty)
    (h : ∀ i ∈ A, 0 ≤ y i ∧ y i ≤ 1) : loss y A ≤ 1 := by
  refine loss_le (f := quiet) ha fun i hi => ?_
  rw [show quiet.val i = 0 by simp [Fit.val, quiet], sub_zero, abs_of_nonneg (h i hi).1]
  exact (h i hi).2

lemma continuous_loss (A : Finset ℕ) : Continuous fun y : ℕ → ℝ => loss y A := by
  rcases A.eq_empty_or_nonempty with rfl | ha
  · simp only [loss, Finset.not_nonempty_empty, dite_false]
    exact continuous_const
  rw [continuous_iff_continuousAt]
  intro z
  have hs : Continuous fun y : ℕ → ℝ => ∑ i ∈ A, |y i - z i| := by fun_prop
  have h0 : Filter.Tendsto (fun y : ℕ → ℝ => ∑ i ∈ A, |y i - z i|) (nhds z) (nhds 0) := by
    simpa using hs.tendsto z
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun y => ?_) h0
  have hd : ∀ i ∈ A, |y i - z i| ≤ ∑ i ∈ A, |y i - z i| := fun i hi =>
    Finset.single_le_sum (f := fun i => |y i - z i|) (fun _ _ => abs_nonneg _) hi
  rw [Real.dist_eq, abs_le]
  constructor
  · linarith [loss_near ha fun i hi => (abs_sub_comm (z i) (y i)).trans_le (hd i hi)]
  · linarith [loss_near ha hd]

/-- The distance ρ(y) = ρ_D(y) of a person's curve from the single-rate curves on the menu. -/
def rho (L : ℕ) (p : Person) : ℝ := loss (fails p) (dates L)

lemma measurable_loss (A : Finset ℕ) : Measurable fun p : Person => loss (fails p) A :=
  (continuous_loss A).measurable.comp measurable_fails

lemma measurable_rho (L : ℕ) : Measurable (rho L) := measurable_loss _

lemma loss_mem (p : Person) {A : Finset ℕ} (ha : A.Nonempty) :
    0 ≤ loss (fails p) A ∧ loss (fails p) A ≤ 1 :=
  ⟨loss_nonneg _ ha, loss_le_one ha fun i _ => fails_bounds p i⟩

lemma rho_mem {L : ℕ} (hL : 1 ≤ L) (p : Person) : 0 ≤ rho L p ∧ rho L p ≤ 1 :=
  loss_mem p (dates_nonempty hL)

lemma rho_single (L : ℕ) (hL : 1 ≤ L) (b v : Rate) : rho L (single b v) = 0 :=
  (loss_eq_zero (dates_nonempty hL)).mpr
    ⟨⟨b, v, b.2.1, b.2.2, v.2.1, v.2.2⟩, fun i _ => fails_single b v i⟩

lemma cohort_subset {L : ℕ} {A : Finset ℕ} (h : A ∈ cohorts L) : A ⊆ dates L := by
  obtain ⟨i, hi, hA⟩ := mem_cohorts.mp h
  have ht : terminal L ∈ dates L :=
    mem_dates.mpr ⟨L - 1, by omega, Or.inr (Or.inr rfl)⟩
  have h1 : day i ∈ dates L := mem_dates.mpr ⟨i, hi, Or.inl rfl⟩
  have h2 : 2 * day i ∈ dates L := mem_dates.mpr ⟨i, hi, Or.inr (Or.inl rfl)⟩
  have h3 : 3 * day i ∈ dates L := mem_dates.mpr ⟨i, hi, Or.inr (Or.inr rfl)⟩
  rcases hA with rfl | ⟨_, rfl⟩ <;> intro x hx <;>
    simp only [triple, Finset.mem_insert, Finset.mem_singleton] at hx <;>
    rcases hx with rfl | rfl | rfl <;> assumption

/-- The easy direction noted after Theorem 1.1. -/
lemma worst_le {L : ℕ} (hL : 1 ≤ L) (y : ℕ → ℝ) : worst hL y ≤ loss y (dates L) :=
  Finset.sup'_le _ _ fun _ hA =>
    loss_subset y (mem_cohorts.mp hA).nonempty (cohort_subset hA)

/-- Equation (1.4) for the curves in (1.1). -/
theorem three_visit_bound {L : ℕ} (hL : 1 ≤ L) (p : Person) :
    rho L p ≤ 10000 * worst hL (fails p) := by
  rw [rho, fails_eq]
  exact calendar_bound (mix p) hL

end Retention
