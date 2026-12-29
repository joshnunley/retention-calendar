import Retention.CalendarLoss

/-! Positive controls and mathematical limits of the interface. -/
noncomputable section
namespace Retention.Controls
open MeasureTheory

theorem one_scale : cohorts 1 = {{1,2,3}} ∧ dates 1 = {1,2,3} := by decide

def oneRate : Rate := ⟨1,zero_le_one,le_rfl⟩
def half : Rate := ⟨1/2,by norm_num,by norm_num⟩

lemma point_curve (x : Rate) (h : ℕ) :
    failure (Measure.dirac x) h = 1 - (x : ℝ) ^ h := by
  simp [failure]

theorem no_decline {L : ℕ} (hL : 1 ≤ L) :
    loss (failure (Measure.dirac oneRate)) (dates L) = 0 := by
  have ha := dates_nonempty hL
  refine le_antisymm ((loss_spec _ ha).2 quiet 0 ?_) (loss_nonneg _ ha)
  intro h _
  simp [point_curve,oneRate,quiet,Fit.val]

/-- A strict version of the consequent of bad_triple fails at equality for e=0. -/
theorem closed_threshold :
    (0:ℝ)/2 ≤ loss (failure (Measure.dirac oneRate)) (dates 1) ∧
    ¬ ∃ A ∈ cohorts 1, (0:ℝ)/20000 < loss (failure (Measure.dirac oneRate)) A := by
  have e := no_decline (show 1 ≤ 1 by decide)
  rw [one_scale.2] at e
  rw [one_scale.1, one_scale.2]
  simp [e]

/-- Check a nonconstant curve with an exact legal fit and eight doublings. -/
theorem long_chain :
    let y := failure (Measure.dirac half)
    y 1 < y 2 ∧ loss y (dates 8) = 0 ∧
      49/50 ≤ normAt 8 y (day 8) ∧
      loss y (dates 8) ≤ 10000 * worst (show 1 ≤ 8 by decide) y := by
  intro y
  let f : Fit := ⟨1,1/2,zero_le_one,le_rfl,by norm_num,by norm_num⟩
  have e : ∀ h, f.val h = y h := by
    intro h
    simp [y, point_curve, half, f, Fit.val]
  have h1 : y 1 = 1/2 := by rw [← e]; norm_num [f,Fit.val]
  have h2 : y 2 = 3/4 := by rw [← e]; norm_num [f,Fit.val]
  have h3 : y 1 ≤ y (terminal 8) := failure_mono _ (day_lt (i := 0) (by decide)).le
  have hp : 0 < y (terminal 8) := by linarith
  have hx : Exact 8 (normAt 8 y) := by
    intro i hi c
    have p := f.point hi c (e _) hp
    rw [e, e] at p
    exact p
  have h0 : 1/16 ≤ normAt 8 y (day 0) := by
    change 1/16 ≤ y 1 / y (terminal 8)
    apply (le_div_iff₀ hp).mpr
    have ht : y (terminal 8) ≤ 1 := (failure_bounds _ _).2
    linarith
  refine ⟨by linarith, ?_, hx.six (a := 0) h0 (d := 8) (by decide) (by decide),
    calendar_bound _ _⟩
  have ha := dates_nonempty (show 1 ≤ 8 by decide)
  refine le_antisymm ((loss_spec _ ha).2 f 0 ?_) (loss_nonneg _ ha)
  intro h _
  simp [e]

def flat (b : ℝ) (hl : 0 ≤ b) (hu : b ≤ 1) : Fit := ⟨b,0,hl,hu,le_rfl,zero_le_one⟩
lemma flat_at {b : ℝ} {hl : 0 ≤ b} {hu : b ≤ 1} {h : ℕ} (hh : 0 < h) :
    (flat b hl hu).val h = b := by simp [Fit.val,flat,zero_pow hh.ne']

/-- A single curve can have different allowed fitted floors at a positive tolerance. -/
theorem separate_witnesses :
    ∃ y : ℕ → ℝ, ∃ f g : Fit, f.b ≠ g.b ∧
      closeOn y f (triple 2 0 2) (1/16) ∧ closeOn y g (triple 2 0 3) (1/16) := by
  refine ⟨fun _ => 1/2, flat (7/16) (by norm_num) (by norm_num),
    flat (9/16) (by norm_num) (by norm_num), by norm_num [flat], ?_, ?_⟩
  all_goals
    intro h hh
    have hpos : 0 < h := by
      norm_num [triple, day, terminal] at hh
      omega
    rw [flat_at hpos]
    norm_num

theorem incompatible_terminal :
    ¬ ∃ y : ℕ → ℝ, closeOn y quiet (triple 2 0 2) 0 ∧
      closeOn y (flat 1 zero_le_one le_rfl) (triple 2 0 3) 0 := by
  rintro ⟨y,h,g⟩
  have a := h (terminal 2) (by simp [triple])
  have b := g (terminal 2) (by simp [triple])
  rw [flat_at (by decide)] at b
  simp [Fit.val,quiet] at a
  rw [a] at b
  norm_num at b

end Retention.Controls
