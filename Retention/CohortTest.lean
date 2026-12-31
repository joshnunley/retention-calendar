import Mathlib.Analysis.SpecialFunctions.Log.Base
import Retention.Populations
import Retention.Tail

/-! The three-visit experiment of Section 5 and its two error probabilities. -/
noncomputable section
namespace Retention
open Set MeasureTheory

/-- The scheduled triples as a type. -/
abbrev Cohort (L : ℕ) := {A : Finset ℕ // A ∈ cohorts L}

/-- Every person of a cohort gives R answers at each date of its triple. -/
def visits {L : ℕ} (R : ℕ) (A : Finset ℕ) : Counts L := fun h => if (h : ℕ) ∈ A then R else 0

/-- Fresh cohorts of n people. The rule rejects if the residual of any one person exceeds θ. The
residual of a person on triple A is a function S of A and the observed frequencies. -/
def cohortPlan (L n R : ℕ) (S : Finset ℕ → (ℕ → ℝ) → ℝ) (θ : ℝ) : Plan L (Cohort L × Fin n) where
  counts := fun i => visits R i.1
  reject := {d | ∃ i, θ < S i.1 (freq (d i))}

lemma triple_card {L : ℕ} {A : Finset ℕ} (h : A ∈ cohorts L) : A.card = 3 := by
  obtain ⟨i, hi, hA⟩ := mem_cohorts.mp h
  have h0 := day_pos i
  have h2 : 2 * day i < terminal L := by have := triple_le hi (le_refl 3); omega
  have h3 := day_lt hi
  rcases hA with rfl | ⟨h3', rfl⟩ <;>
    exact Finset.card_eq_three.mpr ⟨_, _, _, by omega, by omega, by omega, rfl⟩

private lemma day_inj {i j : ℕ} (h : day i = day j) : i = j :=
  Nat.pow_right_injective (le_refl 2) h

private lemma triple_inj {L i j c d : ℕ} (hc : c = 2 ∨ c = 3) (hd : d = 2 ∨ d = 3)
    (hi : c * day i < terminal L) (hj : d * day j < terminal L)
    (h : triple L i c = triple L j d) : i = j ∧ c = d := by
  have hi0 := day_pos i
  have hj0 := day_pos j
  have a : day i ∈ triple L j d := h ▸ (by simp [triple])
  have b : day j ∈ triple L i c := h ▸ (by simp [triple])
  have a' : c * day i ∈ triple L j d := h ▸ (by simp [triple])
  simp only [triple, Finset.mem_insert, Finset.mem_singleton] at a b a'
  have hij : day i = day j := by
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> omega
  refine ⟨day_inj hij, ?_⟩
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> omega

/-- There are 2L-1 cohorts. -/
lemma cohorts_card {L : ℕ} (hL : 1 ≤ L) : (cohorts L).card = 2 * L - 1 := by
  have hsplit : cohorts L = (Finset.range L).image (fun i => triple L i 2) ∪
      (Finset.range (L - 1)).image fun i => triple L i 3 := by
    ext A
    rw [mem_cohorts]
    simp only [scheduled, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl | ⟨h3, rfl⟩⟩
      · exact Or.inl ⟨i, hi, rfl⟩
      · refine Or.inr ⟨i, ?_, rfl⟩
        by_contra hc
        have : i = L - 1 := by omega
        subst this
        exact absurd h3 (by simp [terminal])
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact ⟨i, hi, Or.inl rfl⟩
      · refine ⟨i, by omega, Or.inr ⟨?_, rfl⟩⟩
        have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) hi
        simp only [terminal, day]; omega
  have b2 : ∀ i < L, 2 * day i < terminal L := fun i hi => by
    have := triple_le hi (le_refl 3)
    have := day_pos i
    omega
  have b3 : ∀ i < L - 1, 3 * day i < terminal L := fun i hi => by
    have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) hi
    simp only [terminal, day]; omega
  rw [hsplit, Finset.card_union_of_disjoint, Finset.card_image_of_injOn,
    Finset.card_image_of_injOn, Finset.card_range, Finset.card_range]
  · omega
  · intro i hi j hj h
    simp only [Finset.coe_range, mem_Iio] at hi hj
    exact (triple_inj (Or.inr rfl) (Or.inr rfl) (b3 i hi) (b3 j hj) h).1
  · intro i hi j hj h
    simp only [Finset.coe_range, mem_Iio] at hi hj
    exact (triple_inj (Or.inl rfl) (Or.inl rfl) (b2 i hi) (b2 j hj) h).1
  · rw [Finset.disjoint_left]
    intro A h1 h2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j, hj, h⟩ := Finset.mem_image.mp h2
    have := (triple_inj (Or.inr rfl) (Or.inl rfl) (b3 j (Finset.mem_range.mp hj))
      (b2 i (Finset.mem_range.mp hi)) h).2
    omega

section one_person
variable {L R : ℕ} {S : Finset ℕ → (ℕ → ℝ) → ℝ} {τ ζ : ℝ} {A : Finset ℕ}

/-- The requirement on the computed residual. The exact minimum and the finite grid of Section 5.2
both satisfy it. -/
def Accurate (L : ℕ) (S : Finset ℕ → (ℕ → ℝ) → ℝ) (ζ : ℝ) : Prop :=
  ∀ A ∈ cohorts L, ∀ y : ℕ → ℝ, loss y A - ζ ≤ S A y ∧ S A y ≤ loss y A + 3 * ζ

lemma exact_accurate (L : ℕ) {ζ : ℝ} (hζ : 0 ≤ ζ) : Accurate L (fun A y => loss y A) ζ :=
  fun A _ y => ⟨by linarith, by linarith⟩

private lemma miss_bound (hA : A ∈ cohorts L) (hR : 0 < R) (hζ : 0 ≤ ζ) (p : Person) :
    (answers (visits (L := L) R A) p).real {r | ∃ h ∈ A, ζ < |freq r h - fails p h|} ≤
      6 * Real.exp (-2 * R * ζ ^ 2) :=
  triple_tail _ p (cohort_subset hA) (triple_card hA).le hR
    (fun h hh hm => by simp [visits, hm]) hζ

lemma person_null (hS : Accurate L S ζ) (hA : A ∈ cohorts L) (hR : 0 < R) (hζ : 0 ≤ ζ)
    (hτ : 8 * ζ ≤ τ) {p : Person} (hp : rho L p = 0) :
    (answers (visits (L := L) R A) p).real {r | τ / 2 < S A (freq r)} ≤
      6 * Real.exp (-2 * R * ζ ^ 2) := by
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (miss_bound hA hR hζ p)
  intro r hr
  by_contra hc
  simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at hc hr
  have hne := (mem_cohorts.mp hA).nonempty
  have h1 := loss_near hne hc
  have h2 : loss (fails p) A ≤ rho L p := loss_subset _ hne (cohort_subset hA)
  linarith [(hS A hA (freq r)).2]

lemma person_far (hS : Accurate L S ζ) (hA : A ∈ cohorts L) (hR : 0 < R) (hζ : 0 ≤ ζ)
    (hτ : 4 * ζ < τ) {p : Person} (hp : τ ≤ loss (fails p) A) :
    (answers (visits (L := L) R A) p).real {r | S A (freq r) ≤ τ / 2} ≤
      6 * Real.exp (-2 * R * ζ ^ 2) := by
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (miss_bound hA hR hζ p)
  intro r hr
  by_contra hc
  simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at hc hr
  have hne := (mem_cohorts.mp hA).nonempty
  have h1 := loss_near (y := fails p) (z := freq r) hne
    fun i hi => (abs_sub_comm _ _).trans_le (hc i hi)
  linarith [(hS A hA (freq r)).1]

end one_person

/-- The union bound (5.1) on one person's curve, integrated over the population. -/
lemma cohort_mass {L : ℕ} (hL : 1 ≤ L) (P : Measure Person) [IsProbabilityMeasure P] {ε e : ℝ}
    (he : 0 < e) (hle : e ≤ ε) (hP : Far L ε P) :
    3 * e ^ 2 / 4 ≤ ∑ A : Cohort L, P.real {p | e / 20000 ≤ loss (fails p) A} := by
  have hm : ∀ A : Cohort L, MeasurableSet {p | e / 20000 ≤ loss (fails p) A} := fun A =>
    measurableSet_le measurable_const (measurable_loss _)
  have hi : ∀ A : Cohort L, Integrable
      ({p | e / 20000 ≤ loss (fails p) A}.indicator fun _ => (1:ℝ)) P := fun A =>
    (integrable_const _).indicator (hm A)
  have hpt : ∀ p, rho L p ^ 2 ≤ e ^ 2 / 4 +
      ∑ A : Cohort L, {p | e / 20000 ≤ loss (fails p) A}.indicator (fun _ => (1:ℝ)) p := fun p => by
    have hr := rho_mem hL p
    have hnn : ∀ A : Cohort L,
        0 ≤ {p | e / 20000 ≤ loss (fails p) A}.indicator (fun _ => (1:ℝ)) p :=
      fun A => indicator_nonneg (fun _ _ => zero_le_one) _
    rcases lt_or_ge (rho L p) (e / 2) with h | h
    · have h1 : 0 ≤ ∑ A : Cohort L,
          {p | e / 20000 ≤ loss (fails p) A}.indicator (fun _ => (1:ℝ)) p :=
        Finset.sum_nonneg fun A _ => hnn A
      nlinarith
    · have h' : e / 2 ≤ loss (failure (mix p)) (dates L) := by rw [← fails_eq]; exact h
      obtain ⟨A, hA, hAe⟩ := bad_triple (mix p) hL e h'
      rw [← fails_eq] at hAe
      have h1 : (1:ℝ) ≤ ∑ A : Cohort L,
          {p | e / 20000 ≤ loss (fails p) A}.indicator (fun _ => (1:ℝ)) p := by
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun A _ => hnn A)
          (Finset.mem_univ (⟨A, hA⟩ : Cohort L)))
        rw [indicator_of_mem]; exact hAe
      nlinarith [sq_nonneg e]
  have hs : Integrable (fun p => e ^ 2 / 4 +
      ∑ A : Cohort L, {p | e / 20000 ≤ loss (fails p) A}.indicator (fun _ => (1:ℝ)) p) P :=
    (integrable_const (e ^ 2 / 4)).add (integrable_finsetSum Finset.univ fun A _ => hi A)
  have h1 := integral_mono (integrable_rho_sq hL P) hs hpt
  rw [integral_add (integrable_const _) (integrable_finsetSum Finset.univ fun A _ => hi A),
    integral_finsetSum _ fun A _ => hi A] at h1
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
  have h2 : ∀ A : Cohort L, ∫ p, {p | e / 20000 ≤ loss (fails p) A}.indicator (fun _ => (1:ℝ)) p ∂P =
      P.real {p | e / 20000 ≤ loss (fails p) A} := fun A => by
    rw [integral_indicator (hm A)]; simp
  simp_rw [h2] at h1
  have h3 : e ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ he.le hle 2
  unfold Far at hP
  linarith

section errors
variable {L n R : ℕ} {S : Finset ℕ → (ℕ → ℝ) → ℝ} {e ζ : ℝ}

/-- The probability that the whole experiment accepts is a product over the people. -/
lemma accept_product (P : Measure Person) [IsProbabilityMeasure P] (θ : ℝ) :
    1 - (cohortPlan L n R S θ).power P =
      ∏ A : Cohort L, (recordLaw P (visits (L := L) R A)).real {r | S A (freq r) ≤ θ} ^ n := by
  have hset : (cohortPlan L n R S θ).rejectᶜ =
      univ.pi fun i : Cohort L × Fin n => {r | S i.1 (freq r) ≤ θ} := by
    ext d
    exact ⟨fun h i _ => not_lt.mp fun hc => h ⟨i, hc⟩,
      fun h ⟨i, hi⟩ => absurd hi (not_lt.mpr (h i trivial))⟩
  rw [Plan.power, ← probReal_compl_eq_one_sub (toFinite _).measurableSet, hset, measureReal_def,
    dataLaw, Measure.pi_pi, ENNReal.toReal_prod, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun A _ => ?_
  change ∏ _x : Fin n, (recordLaw P (visits (L := L) R A)).real {r | S A (freq r) ≤ θ} = _
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- False rejection. -/
lemma false_reject (hS : Accurate L S ζ) (hR : 0 < R) (hζ : 0 ≤ ζ) {τ : ℝ} (hτ : 8 * ζ ≤ τ)
    (hκ : 6 * Real.exp (-2 * R * ζ ^ 2) ≤ 1) (P : Measure Person) [IsProbabilityMeasure P]
    (hP : Null L P) : (cohortPlan L n R S (τ / 2)).power P ≤
      ((cohorts L).card * n : ℕ) * (6 * Real.exp (-2 * R * ζ ^ 2)) := by
  set κ := 6 * Real.exp (-2 * R * ζ ^ 2)
  have hq : ∀ A : Cohort L,
      1 - κ ≤ (recordLaw P (visits (L := L) R A)).real {r | S A (freq r) ≤ τ / 2} := fun A => by
    have hc : {r : Record (visits (L := L) R A) | S A (freq r) ≤ τ / 2} =
        {r | τ / 2 < S A (freq r)}ᶜ := by ext r; simp
    rw [hc, probReal_compl_eq_one_sub (toFinite _).measurableSet, recordLaw_set]
    have : ∫ p, (answers (visits (L := L) R A) p).real {r | τ / 2 < S A (freq r)} ∂P ≤
        ∫ _p, κ ∂P := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => measureReal_nonneg)
        (integrable_const _) ?_
      filter_upwards [hP] with p hp
      exact person_null hS A.2 hR hζ hτ hp
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at this
    linarith
  have h1 : (1 - κ) ^ ((cohorts L).card * n) ≤ 1 - (cohortPlan L n R S (τ / 2)).power P := by
    rw [accept_product, pow_mul', ← Fintype.card_coe, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (by linarith) _)
      fun A _ => pow_le_pow_left₀ (by linarith) (hq A) n
  have h2 := one_add_mul_le_pow (a := -κ) (by linarith) ((cohorts L).card * n)
  rw [← sub_eq_add_neg] at h2
  linarith

/-- False acceptance. -/
lemma false_accept (hL : 1 ≤ L) (hS : Accurate L S ζ) (hR : 0 < R) (hζ : 0 ≤ ζ) {ε : ℝ}
    (he : 0 < e) (hle : e ≤ ε) (hζe : 4 * ζ < e / 20000)
    (hκ : 6 * Real.exp (-2 * R * ζ ^ 2) ≤ 1 / 6) (hn : 4 / e ^ 2 ≤ n)
    (P : Measure Person) [IsProbabilityMeasure P] (hP : Far L ε P) :
    1 - (cohortPlan L n R S (e / 20000 / 2)).power P ≤ Real.exp (-(5 / 2)) := by
  set κ := 6 * Real.exp (-2 * R * ζ ^ 2)
  have hκ0 : 0 ≤ κ := by positivity
  set q := fun A : Cohort L => P.real {p | e / 20000 ≤ loss (fails p) A}
  have hq : ∀ A : Cohort L, (recordLaw P (visits (L := L) R A)).real
      {r | S A (freq r) ≤ e / 20000 / 2} ≤ Real.exp (-(5 / 6 * q A)) := fun A => by
    have hm : MeasurableSet {p | e / 20000 ≤ loss (fails p) A} :=
      measurableSet_le measurable_const (measurable_loss _)
    rw [recordLaw_set]
    have : ∫ p, (answers (visits (L := L) R A) p).real {r | S A (freq r) ≤ e / 20000 / 2} ∂P ≤
        ∫ p, (1 - {p | e / 20000 ≤ loss (fails p) A}.indicator (fun _ => 1 - κ) p) ∂P := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => measureReal_nonneg)
        ((integrable_const _).sub ((integrable_const _).indicator hm))
        (Filter.Eventually.of_forall fun p => ?_)
      by_cases hp : e / 20000 ≤ loss (fails p) A
      · simp only [indicator_of_mem (show p ∈ {p | e / 20000 ≤ loss (fails p) A} from hp),
          sub_sub_cancel]
        exact person_far hS A.2 hR hζ hζe hp
      · simp only [indicator_of_notMem (show p ∉ {p | e / 20000 ≤ loss (fails p) A} from hp),
          sub_zero]
        exact measureReal_le_one
    rw [integral_sub (integrable_const _) ((integrable_const _).indicator hm),
      integral_indicator hm] at this
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, measureReal_restrict_apply_univ]
      at this
    have h0 : 0 ≤ q A := measureReal_nonneg
    have h1 := Real.add_one_le_exp (-(5 / 6 * q A))
    change _ ≤ 1 - q A * (1 - κ) at this
    nlinarith
  rw [accept_product]
  calc _ ≤ ∏ A : Cohort L, Real.exp (-(5 / 6 * q A)) ^ n :=
        Finset.prod_le_prod₀ (fun _ _ => pow_nonneg measureReal_nonneg _)
          fun A _ => pow_le_pow_left₀ measureReal_nonneg (hq A) n
    _ = Real.exp (-(5 / 6 * (n * ∑ A, q A))) := by
        rw [Finset.prod_pow, ← Real.exp_sum, ← Real.exp_nat_mul, Finset.sum_neg_distrib,
          ← Finset.mul_sum]
        congr 1; ring
    _ ≤ _ := by
        have h1 := cohort_mass hL P he hle hP
        have h2 : 3 ≤ n * ∑ A, q A := by
          calc (3:ℝ) = 4 / e ^ 2 * (3 * e ^ 2 / 4) := by field_simp
            _ ≤ _ := mul_le_mul hn h1 (by positivity) (Nat.cast_nonneg _)
        exact Real.exp_le_exp.mpr (by linarith)

end errors

end Retention
