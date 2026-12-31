import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Constructions.Pi
import Retention.Losses

/-! Schedules fixed before any answer, the law of the answers, and tests of (1.3). -/
noncomputable section
namespace Retention
open Set MeasureTheory ProbabilityTheory

/-- One answer with success probability x. The value `true` records a success. -/
def answer (x : Rate) : Measure Bool := bernoulliMeasure true false x

instance (x : Rate) : IsProbabilityMeasure (answer x) := by unfold answer; infer_instance

/-- The numbers of answers requested of one person at the dates of the menu. -/
abbrev Counts (L : ℕ) := dates L → ℕ

/-- All answers of one person, indexed by the date and the replicate. -/
abbrev Record {L : ℕ} (k : Counts L) := (Σ h : dates L, Fin (k h)) → Bool

/-- Given the curve, the answers of a person are independent. -/
def answers {L : ℕ} (k : Counts L) (p : Person) : Measure (Record k) :=
  Measure.pi fun s => answer (success p (s.1 : ℕ))

instance {L : ℕ} (k : Counts L) (p : Person) : IsProbabilityMeasure (answers k p) := by
  unfold answers; infer_instance

/-- The law of one person's record when the curve is drawn from the population P. -/
def recordLaw {L : ℕ} (P : Measure Person) (k : Counts L) : Measure (Record k) :=
  P.bind (answers k)

/-- Different people are independent draws. -/
def dataLaw {L : ℕ} {ι : Type} [Fintype ι] (P : Measure Person) (c : ι → Counts L) :
    Measure (∀ i, Record (c i)) :=
  Measure.pi fun i => recordLaw P (c i)

/-- A complete schedule for the people in ι and the set of data that leads to rejection. -/
structure Plan (L : ℕ) (ι : Type) where
  counts : ι → Counts L
  reject : Set (∀ i, Record (counts i))

/-- There are countably many plans for finitely many people. Every set of plans is measurable. -/
instance (L : ℕ) (ι : Type) : MeasurableSpace (Plan L ι) := ⊤

/-- The probability that a fixed plan rejects under the population P. -/
def Plan.power {L : ℕ} {ι : Type} [Fintype ι] (d : Plan L ι) (P : Measure Person) : ℝ :=
  (dataLaw P d.counts).real d.reject

/-- A prescheduled experiment. The seed carries all random coins, those of the schedule and those
of the test, and is independent of the people. The set ι caps the number of people. People who are
not used receive no items. -/
structure Design (L : ℕ) (ι : Type) where
  Seed : Type
  [space : MeasurableSpace Seed]
  law : Measure Seed
  [prob : IsProbabilityMeasure law]
  plan : Seed → Plan L ι
  measurable_plan : Measurable plan

attribute [instance] Design.space Design.prob

def Design.power {L : ℕ} {ι : Type} [Fintype ι] (d : Design L ι) (P : Measure Person) : ℝ :=
  ∫ s, (d.plan s).power P ∂d.law

/-- H₀ in (1.3). -/
def Null (L : ℕ) (P : Measure Person) : Prop := ∀ᵐ p ∂P, rho L p = 0

/-- H₁ in (1.3). -/
def Far (L : ℕ) (ε : ℝ) (P : Measure Person) : Prop := ε ^ 2 ≤ ∫ p, rho L p ^ 2 ∂P

/-- Both worst-case error probabilities are at most 1/3. -/
def Design.Valid {L : ℕ} {ι : Type} [Fintype ι] (d : Design L ι) (ε : ℝ) : Prop :=
  (∀ P : Measure Person, IsProbabilityMeasure P → Null L P → d.power P ≤ 1 / 3) ∧
  (∀ P : Measure Person, IsProbabilityMeasure P → Far L ε P → 1 - d.power P ≤ 1 / 3)

/-- The probability of one answer. -/
def lik (x : ℝ) (b : Bool) : ℝ := if b then x else 1 - x

lemma answer_real (x : Rate) (b : Bool) : (answer x).real {b} = lik x b := by
  cases b <;> simp [answer, lik, measureReal_def]

lemma lik_nonneg (x : Rate) (b : Bool) : 0 ≤ lik x b := by
  cases b
  · simpa [lik] using x.2.2
  · simpa [lik] using x.2.1

lemma lik_le_one (x : Rate) (b : Bool) : lik x b ≤ 1 := by
  cases b
  · simpa [lik] using x.2.1
  · simpa [lik] using x.2.2

/-- The probability of a complete record given the curve. -/
def score {L : ℕ} {k : Counts L} (r : Record k) (p : Person) : ℝ :=
  ∏ s, lik (success p (s.1 : ℕ)) (r s)

lemma answers_real {L : ℕ} {k : Counts L} (p : Person) (r : Record k) :
    (answers k p).real {r} = score r p := by
  rw [measureReal_def, answers, Measure.pi_singleton, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun s _ => answer_real _ _

lemma score_mem {L : ℕ} {k : Counts L} (r : Record k) (p : Person) :
    0 ≤ score r p ∧ score r p ≤ 1 :=
  ⟨Finset.prod_nonneg fun _ _ => lik_nonneg _ _,
    Finset.prod_le_one₀ (fun _ _ => lik_nonneg _ _) fun _ _ => lik_le_one _ _⟩

lemma measurable_lik (b : Bool) : Measurable fun x : ℝ => lik x b := by
  cases b
  · exact measurable_const.sub measurable_id
  · exact measurable_id

lemma measurable_score {L : ℕ} {k : Counts L} (r : Record k) : Measurable (score r) :=
  Finset.measurable_prod _ fun _ _ =>
    (measurable_lik _).comp (measurable_subtype_coe.comp (measurable_success _))

lemma measurable_answers {L : ℕ} (k : Counts L) : Measurable (answers k) := by
  refine Measure.measurable_of_measurable_coe _ fun s _ => ?_
  have : ∀ p, answers k p s = ∑ r ∈ s.toFinite.toFinset, ENNReal.ofReal (score r p) := fun p => by
    calc _ = ∑ r ∈ s.toFinite.toFinset, answers k p {r} := by
          rw [sum_measure_singleton, Finite.coe_toFinset]
      _ = _ := Finset.sum_congr rfl fun r _ => by rw [← answers_real, ofReal_measureReal]
  simp_rw [this]
  exact Finset.measurable_sum _ fun r _ => (measurable_score r).ennreal_ofReal

instance {L : ℕ} (P : Measure Person) [IsProbabilityMeasure P] (k : Counts L) :
    IsProbabilityMeasure (recordLaw P k) :=
  ⟨by rw [recordLaw, Measure.bind_apply .univ (measurable_answers k).aemeasurable]; simp⟩

instance {L : ℕ} {ι : Type} [Fintype ι] (P : Measure Person) [IsProbabilityMeasure P]
    (c : ι → Counts L) : IsProbabilityMeasure (dataLaw P c) := by
  unfold dataLaw; infer_instance

lemma integrable_score {L : ℕ} {k : Counts L} (P : Measure Person) [IsFiniteMeasure P]
    (r : Record k) : Integrable (score r) P :=
  Integrable.of_bound (measurable_score r).aestronglyMeasurable 1 <|
    Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (score_mem r p).1]; exact (score_mem r p).2

/-- The probability of a set of records averages the conditional probability over the curves. -/
lemma recordLaw_set {L : ℕ} (P : Measure Person) [IsProbabilityMeasure P] (k : Counts L)
    (S : Set (Record k)) : (recordLaw P k).real S = ∫ p, (answers k p).real S ∂P := by
  rw [measureReal_def, recordLaw, Measure.bind_apply S.toFinite.measurableSet
    (measurable_answers k).aemeasurable]
  simp_rw [measureReal_def]
  rw [integral_toReal]
  · exact ((Measure.measurable_coe S.toFinite.measurableSet).comp
      (measurable_answers k)).aemeasurable
  · exact Filter.Eventually.of_forall fun p => measure_lt_top _ _

lemma recordLaw_real {L : ℕ} (P : Measure Person) [IsProbabilityMeasure P] {k : Counts L}
    (r : Record k) : (recordLaw P k).real {r} = ∫ p, score r p ∂P := by
  rw [recordLaw_set]
  exact integral_congr_ae (Filter.Eventually.of_forall fun p => answers_real p r)

lemma dataLaw_real {L : ℕ} {ι : Type} [Fintype ι] (P : Measure Person) [IsProbabilityMeasure P]
    (c : ι → Counts L) (x : ∀ i, Record (c i)) :
    (dataLaw P c).real {x} = ∏ i, (recordLaw P (c i)).real {x i} := by
  rw [measureReal_def, dataLaw, Measure.pi_singleton, ENNReal.toReal_prod]
  rfl

lemma Plan.power_mem {L : ℕ} {ι : Type} [Fintype ι] (d : Plan L ι) (P : Measure Person)
    [IsProbabilityMeasure P] : 0 ≤ d.power P ∧ d.power P ≤ 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

lemma Design.integrable_power {L : ℕ} {ι : Type} [Fintype ι] (d : Design L ι)
    (P : Measure Person) [IsProbabilityMeasure P] :
    Integrable (fun s => (d.plan s).power P) d.law :=
  Integrable.of_bound ((measurable_from_top (f := fun q : Plan L ι => q.power P)).comp
      d.measurable_plan).aestronglyMeasurable 1 <|
    Filter.Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg ((d.plan s).power_mem P).1]
      exact ((d.plan s).power_mem P).2

/-- A plan without random coins is a design. -/
def Plan.design {L : ℕ} {ι : Type} (d : Plan L ι) : Design L ι where
  Seed := Unit
  law := Measure.dirac ()
  plan := fun _ => d
  measurable_plan := measurable_const

lemma Plan.design_power {L : ℕ} {ι : Type} [Fintype ι] (d : Plan L ι) (P : Measure Person) :
    d.design.power P = d.power P := by
  exact integral_dirac (fun _ : Unit => d.power P) ()

end Retention
