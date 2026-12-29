import Retention.Calendar

/-! The true minimax error over any nonempty finite set of dates. -/
noncomputable section
namespace Retention
open Set

def Optimal (y : ℕ → ℝ) (A : Finset ℕ) (d : ℝ) : Prop :=
  (∃ f : Fit, closeOn y f A d) ∧
  ∀ (f : Fit) (d' : ℝ), closeOn y f A d' → d ≤ d'

lemma minimum_exists (y : ℕ → ℝ) {A : Finset ℕ} (ha : A.Nonempty) :
    ∃ d, Optimal y A d := by
  let error := fun (h : ℕ) (p : ℝ × ℝ) => |y h - p.1 * (1 - p.2 ^ h)|
  let square := (Icc (0:ℝ) 1) ×ˢ (Icc (0:ℝ) 1)
  have hc : IsCompact square := isCompact_Icc.prod isCompact_Icc
  have hn : square.Nonempty := ⟨(0,0), ⟨le_rfl,zero_le_one⟩, ⟨le_rfl,zero_le_one⟩⟩
  have hcont : Continuous (A.sup' ha error) :=
    Continuous.finset_sup' ha fun i _ => by unfold error; fun_prop
  obtain ⟨p,hp,hmin⟩ := hc.exists_isMinOn hn hcont.continuousOn
  let f : Fit := ⟨p.1,p.2,hp.1.1,hp.1.2,hp.2.1,hp.2.2⟩
  refine ⟨(A.sup' ha error) p, ⟨f,?_⟩,?_⟩
  · intro h hh
    rw [Finset.sup'_apply]
    exact Finset.le_sup' (fun j => error j p) hh
  · intro g d h
    have hg : (g.b,g.v) ∈ square := ⟨⟨g.b₀,g.b₁⟩,⟨g.v₀,g.v₁⟩⟩
    refine (hmin hg).trans ?_
    rw [Finset.sup'_apply]
    exact Finset.sup'_le _ _ h

/-- The empty-set branch is unused on the calendar for L ≥ 1. -/
def loss (y : ℕ → ℝ) (A : Finset ℕ) : ℝ :=
  if ha : A.Nonempty then (minimum_exists y ha).choose else 0

theorem loss_spec (y : ℕ → ℝ) {A : Finset ℕ} (ha : A.Nonempty) :
    Optimal y A (loss y A) := by
  unfold loss
  split
  · exact (minimum_exists y ha).choose_spec
  · contradiction

lemma loss_nonneg (y : ℕ → ℝ) {A : Finset ℕ} (ha : A.Nonempty) : 0 ≤ loss y A := by
  obtain ⟨f,hf⟩ := (loss_spec y ha).1
  obtain ⟨i,hi⟩ := ha
  exact (abs_nonneg _).trans (hf i hi)

end Retention
