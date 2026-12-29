import Retention.Controls

/-! Dropping the final doubling triple breaks coverage and the more general
bounded-data implication. The artificial record is not a mixture curve. -/
noncomputable section
namespace Retention.Controls

def shortened := (cohorts 3).erase (triple 3 2 2)

theorem missed_last : 8 ∈ dates 3 ∧ 8 ∈ triple 3 2 2 ∧
    triple 3 2 2 ∈ cohorts 3 ∧ ∀ A ∈ shortened, 8 ∉ A := by decide

def dent (h : ℕ) : ℝ := if h = 8 then 0 else 1

theorem deletion_breaks_witness :
    boundedByLast 3 dent ∧ Matches 3 dent ∧
    (∀ A ∈ shortened, ∃ f : Fit, closeOn dent f A 0) ∧
    ¬ globalFit 3 dent (10000*0) := by
  have hT : dent (terminal 3) = 1 := by norm_num [dent,terminal,day]
  let f := flat 1 zero_le_one le_rfl
  refine ⟨?_,?_,?_,?_⟩
  · intro h _
    rw [hT]
    unfold dent
    split <;> norm_num
  · intro i hi
    refine ⟨f,flat_at (day_pos i) |>.trans ?_, (flat_at (by decide)).trans hT.symm⟩
    have hd : day i < 8 := by
      exact pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) hi
    simp [dent,hd.ne]
  · intro A ha
    refine ⟨f, fun h hh => ?_⟩
    have hn : h ≠ 8 := fun he => missed_last.2.2.2 A ha (he ▸ hh)
    have ha' := mem_cohorts.mp (Finset.mem_erase.mp ha).2
    have hp : 0 < h := by
      obtain ⟨i,_,rfl|⟨_,rfl⟩⟩ := ha' <;>
        simp only [triple, Finset.mem_insert, Finset.mem_singleton] at hh <;>
        rcases hh with rfl|rfl|rfl <;> simp only [terminal,day] <;> positivity
    simp [dent,hn,f,flat_at hp]
  · rintro ⟨g,hg⟩
    have a := hg 1 (mem_dates.mp (by decide))
    have b := hg 8 (mem_dates.mp missed_last.1)
    norm_num [dent] at a b
    linarith [g.mono (show 1 ≤ 8 by decide)]

end Retention.Controls
