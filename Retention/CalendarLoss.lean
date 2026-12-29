import Retention.Model
import Retention.Minima

/-! Actual finite collections and the implication used in the cohort argument. -/
noncomputable section
namespace Retention
open MeasureTheory

def dates (L : ℕ) : Finset ℕ :=
  (Finset.range L).biUnion fun i => {day i, 2*day i, 3*day i}

def cohorts (L : ℕ) : Finset (Finset ℕ) :=
  (Finset.range L).biUnion fun i =>
    insert (triple L i 2) (if 3*day i < terminal L then {triple L i 3} else ∅)

lemma mem_dates {h L : ℕ} : h ∈ dates L ↔ menu L h := by
  simp [dates, menu]

lemma mem_cohorts {A : Finset ℕ} {L : ℕ} : A ∈ cohorts L ↔ scheduled L A := by
  simp only [cohorts,scheduled,Finset.mem_biUnion,Finset.mem_range,Finset.mem_insert]
  apply exists_congr
  intro i
  by_cases hi : 3*day i < terminal L <;> simp [hi]

lemma dates_nonempty {L : ℕ} (hL : 1 ≤ L) : (dates L).Nonempty :=
  ⟨day 0, mem_dates.mpr ⟨0,hL,Or.inl rfl⟩⟩

lemma cohorts_nonempty {L : ℕ} (hL : 1 ≤ L) : (cohorts L).Nonempty :=
  ⟨triple L 0 2, mem_cohorts.mpr ⟨0,hL,Or.inl rfl⟩⟩

lemma scheduled.nonempty {A : Finset ℕ} {L : ℕ} (hh : scheduled L A) : A.Nonempty := by
  obtain ⟨i,_,rfl|⟨_,rfl⟩⟩ := hh <;> exact ⟨day i, by simp [triple]⟩

def worst {L : ℕ} (hL : 1 ≤ L) (y : ℕ → ℝ) : ℝ :=
  (cohorts L).sup' (cohorts_nonempty hL) (loss y)

lemma worst_attained {L : ℕ} (hL : 1 ≤ L) (y : ℕ → ℝ) :
    ∃ A ∈ cohorts L, worst hL y = loss y A :=
  Finset.exists_mem_eq_sup' (cohorts_nonempty hL) (loss y)

lemma worst_fits {L : ℕ} (hL : 1 ≤ L) (y : ℕ → ℝ) :
    localFits L y (worst hL y) := by
  intro A ha
  obtain ⟨f,hf⟩ := (loss_spec y ha.nonempty).1
  exact ⟨f,fun h hh => (hf h hh).trans (Finset.le_sup' (loss y) (mem_cohorts.mpr ha))⟩

variable (μ : Measure Rate) [IsProbabilityMeasure μ]

/-- The deterministic comparison in Theorem 1.1. -/
theorem calendar_bound {L : ℕ} (hL : 1 ≤ L) :
    loss (failure μ) (dates L) ≤ 10000 * worst hL (failure μ) := by
  obtain ⟨A, ha, hw⟩ := worst_attained hL (failure μ)
  have hn : 0 ≤ worst hL (failure μ) := by
    rw [hw]
    exact loss_nonneg _ (mem_cohorts.mp ha).nonempty
  obtain ⟨f,hf⟩ := calendar_witness μ hL hn (worst_fits hL (failure μ))
  exact (loss_spec _ (dates_nonempty hL)).2 f _ fun h hh => hf h (mem_dates.mp hh)

/-- Pointwise event inclusion in the proof of eq:sum. Both thresholds are closed. -/
theorem bad_triple {L : ℕ} (hL : 1 ≤ L) (e : ℝ)
    (hbad : e/2 ≤ loss (failure μ) (dates L)) :
    ∃ A ∈ cohorts L, e/20000 ≤ loss (failure μ) A := by
  obtain ⟨A,ha,hw⟩ := worst_attained hL (failure μ)
  refine ⟨A,ha,?_⟩
  linarith only [calendar_bound μ hL,hw,hbad]

end Retention
