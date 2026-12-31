import Mathlib.Analysis.Complex.ExponentialBounds
import Retention.CohortTest

/-! The parameters of Section 5.1 and (5.2), the costs (1.5), and the first part of Theorem 1.1. -/
noncomputable section
namespace Retention
open Set MeasureTheory

/-- People per cohort, n₀ = ⌈4/e²⌉. -/
def perCohort (e : ℝ) : ℕ := ⌈4 / e ^ 2⌉₊

/-- People overall, N = (2L-1)n₀. -/
def people (L : ℕ) (e : ℝ) : ℕ := (2 * L - 1) * perCohort e

/-- Answers per visit, R = ζ⁻²⌈log₂(36N)⌉ for ζ = 1/m. -/
def repeats (L m : ℕ) (e : ℝ) : ℕ := m ^ 2 * ⌈Real.logb 2 (36 * people L e)⌉₊

/-- A reciprocal power of two in (x/2, x]. -/
lemma exists_dyadic {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) :
    ∃ a : ℕ, x / 2 < 1 / 2 ^ a ∧ 1 / 2 ^ a ≤ x := by
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one h0 h1 (by norm_num : (0:ℝ) < 1 / 2)
    (by norm_num)
  rw [one_div_pow] at hn1 hn2
  rcases hn2.eq_or_lt with h | h
  · exact ⟨n, by rw [h]; linarith [h ▸ h0], h.ge⟩
  · refine ⟨n + 1, ?_, hn1.le⟩
    rw [pow_succ, one_div, mul_inv, ← one_div, ← one_div]
    linarith

section parameters
variable {L m : ℕ} {ε e : ℝ}

lemma perCohort_pos (he : 0 < e) : 0 < perCohort e := Nat.ceil_pos.mpr (by positivity)

lemma people_pos (hL : 1 ≤ L) (he : 0 < e) : 0 < people L e :=
  Nat.mul_pos (by omega) (perCohort_pos he)

lemma log_people (hL : 1 ≤ L) (he : 0 < e) :
    0 < Real.log (36 * people L e) ∧
      Real.log (36 * people L e) ≤ ⌈Real.logb 2 (36 * people L e)⌉₊ := by
  have hN : (1:ℝ) ≤ people L e := by exact_mod_cast people_pos hL he
  have hpos : 0 < Real.log (36 * people L e) := Real.log_pos (by linarith)
  refine ⟨hpos, le_trans ?_ (Nat.le_ceil _)⟩
  rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]
  nlinarith [Real.log_two_lt_d9]

lemma repeats_pos (hL : 1 ≤ L) (hm : 0 < m) (he : 0 < e) : 0 < repeats L m e := by
  have h := log_people hL he
  refine Nat.mul_pos (pow_pos hm 2) (Nat.pos_of_ne_zero fun h0 => ?_)
  rw [h0, Nat.cast_zero] at h
  linarith

/-- The failure probability (5.4) for one person, multiplied by all people. -/
lemma tail_small (hL : 1 ≤ L) (hm : 0 < m) (he : 0 < e) :
    6 * Real.exp (-2 * repeats L m e * (1 / m : ℝ) ^ 2) ≤ 1 / (216 * people L e) := by
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  have hN : (1:ℝ) ≤ people L e := by exact_mod_cast people_pos hL he
  obtain ⟨_, hlog⟩ := log_people hL he
  have h1 : -2 * (repeats L m e : ℝ) * (1 / m : ℝ) ^ 2 =
      -(2 * (⌈Real.logb 2 (36 * people L e)⌉₊ : ℝ)) := by
    rw [repeats]; push_cast; field_simp
  have h2 : Real.exp (-(2 * (⌈Real.logb 2 (36 * people L e)⌉₊ : ℝ))) ≤
      ((36 * people L e : ℝ) ^ 2)⁻¹ := by
    rw [Real.exp_neg]
    refine inv_anti₀ (by positivity) ?_
    rw [← Real.exp_log (by positivity : (0:ℝ) < (36 * people L e) ^ 2), Real.log_pow]
    exact Real.exp_le_exp.mpr (by push_cast; linarith)
  rw [h1]
  calc _ ≤ 6 * ((36 * people L e : ℝ) ^ 2)⁻¹ := by linarith
    _ = 1 / (216 * people L e) * (1 / people L e) := by field_simp; norm_num
    _ ≤ 1 / (216 * people L e) * 1 := mul_le_mul_of_nonneg_left
        ((div_le_one (by linarith)).mpr hN) (by positivity)
    _ = _ := mul_one _

/-- Both error probabilities of the three-visit test, for every accurate residual. -/
theorem cohort_errors (hL : 1 ≤ L) (he : 0 < e) (hle : e ≤ ε) (hm : 0 < m)
    (hζ : 1 / (m : ℝ) ≤ e / 20000 / 16) {S : Finset ℕ → (ℕ → ℝ) → ℝ} (hS : Accurate L S (1 / m))
    (P : Measure Person) [IsProbabilityMeasure P] :
    (Null L P →
      (cohortPlan L (perCohort e) (repeats L m e) S (e / 20000 / 2)).power P < 1 / 3) ∧
    (Far L ε P →
      1 - (cohortPlan L (perCohort e) (repeats L m e) S (e / 20000 / 2)).power P < 1 / 3) := by
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  have hz : 0 < 1 / (m : ℝ) := by positivity
  have hN : (1:ℝ) ≤ people L e := by exact_mod_cast people_pos hL he
  have hR := repeats_pos hL hm he
  have ht := tail_small hL hm he
  have hκ : 1 / (216 * (people L e : ℝ)) ≤ 1 / 216 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith
  constructor
  · intro hP
    have h := false_reject (n := perCohort e) (τ := e / 20000) hS hR hz.le (by linarith) (by linarith) P hP
    rw [cohorts_card hL] at h
    change _ ≤ (people L e : ℝ) * _ at h
    have h2 := mul_le_mul_of_nonneg_left ht (by linarith : (0:ℝ) ≤ people L e)
    have h3 : (people L e : ℝ) * (1 / (216 * people L e)) = 1 / 216 := by field_simp
    linarith
  · intro hP
    have h := false_accept (n := perCohort e) hL hS hR hz.le he hle (by linarith) (by linarith) (Nat.le_ceil _) P hP
    have h2 : Real.exp (-(5 / 2)) < 1 / 3 := by
      rw [Real.exp_neg, ← one_div]
      apply one_div_lt_one_div_of_lt (by norm_num)
      linarith [Real.add_one_le_exp (5 / 2 : ℝ)]
    linarith

lemma people_cost (hL : 1 ≤ L) (h0 : 0 < ε) (h1 : ε ≤ 1 / 4) (he : ε / 2 < e) :
    (people L e : ℝ) ≤ 34 * (L / ε ^ 2) := by
  have hLr : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hepos : 0 < e := by linarith
  have hc : (perCohort e : ℝ) ≤ 17 / ε ^ 2 := by
    have h2 : (perCohort e : ℝ) < 4 / e ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h3 : 4 / e ^ 2 ≤ 16 / ε ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h4 : 1 ≤ 1 / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have : 17 / ε ^ 2 = 16 / ε ^ 2 + 1 / ε ^ 2 := by ring
    linarith
  have hp : (people L e : ℝ) ≤ 2 * L * perCohort e := by
    rw [people]
    exact_mod_cast Nat.mul_le_mul_right _ (by omega : 2 * L - 1 ≤ 2 * L)
  calc _ ≤ 2 * L * (17 / ε ^ 2) := hp.trans (mul_le_mul_of_nonneg_left hc (by positivity))
    _ = _ := by ring

lemma repeats_cost (hL : 1 ≤ L) (hm : 0 < m) (h0 : 0 < ε) (h1 : ε ≤ 1 / 4) (he : ε / 2 < e)
    (hζ : e / 20000 / 32 < 1 / (m : ℝ)) :
    (repeats L m e : ℝ) ≤ 15000000000000 * (Real.log (2 * L / ε) / ε ^ 2) := by
  have hLr : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  have hepos : 0 < e := by linarith
  have hN : (1:ℝ) ≤ people L e := by exact_mod_cast people_pos hL hepos
  set X := 2 * L / ε with hX
  have hX8 : 8 ≤ X := by rw [hX, le_div_iff₀ h0]; linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hmm : (m : ℝ) ≤ 1280000 / ε := by
    rw [lt_div_iff₀ hmr] at hζ
    rw [le_div_iff₀ h0]
    nlinarith
  have hm2 : (m : ℝ) ^ 2 ≤ 1638400000000 / ε ^ 2 := by
    calc _ ≤ (1280000 / ε) ^ 2 := pow_le_pow_left₀ hmr.le hmm 2
      _ = _ := by rw [div_pow]; norm_num
  have hNX : 2 * (36 * (people L e : ℝ)) ≤ X ^ 6 := by
    have h2 := people_cost hL h0 h1 he
    have h3 : (L : ℝ) / ε ^ 2 ≤ X ^ 2 / 4 := by
      rw [hX, div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ L - 1) (by positivity : 0 ≤ (L:ℝ) * ε ^ 2)]
    have h4 : (8:ℝ) ^ 4 ≤ X ^ 4 := pow_le_pow_left₀ (by norm_num) hX8 4
    have h5 : X ^ 6 = X ^ 4 * X ^ 2 := by ring
    have h6 : (8:ℝ) ^ 4 * X ^ 2 ≤ X ^ 4 * X ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
    rw [h5]
    nlinarith [sq_nonneg X]
  have hc : (⌈Real.logb 2 (36 * people L e)⌉₊ : ℝ) ≤ 9 * Real.log X := by
    have h2 : (⌈Real.logb 2 (36 * people L e)⌉₊ : ℝ) < Real.logb 2 (36 * people L e) + 1 :=
      Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) (by linarith))
    have h3 : Real.logb 2 (36 * people L e) + 1 = Real.logb 2 (2 * (36 * people L e)) := by
      rw [Real.logb_mul (x := 2) (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]
      ring
    have h4 : Real.logb 2 (2 * (36 * people L e)) ≤ Real.logb 2 (X ^ 6) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hNX
    have h5 : Real.logb 2 (X ^ 6) ≤ 9 * Real.log X := by
      rw [Real.logb, Real.log_pow, div_le_iff₀ (Real.log_pos (by norm_num))]
      push_cast
      nlinarith [Real.log_two_gt_d9]
    linarith
  rw [repeats]
  push_cast
  calc _ ≤ 1638400000000 / ε ^ 2 * (9 * Real.log X) :=
        mul_le_mul hm2 hc (Nat.cast_nonneg _) (by positivity)
    _ = 14745600000000 * (Real.log X / ε ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end parameters

/-- The parameters e and ζ of Section 5.1 always exist. -/
lemma exists_parameters {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 4) : ∃ a b : ℕ,
    ε / 2 < 1 / 2 ^ a ∧ (1:ℝ) / 2 ^ a ≤ ε ∧
    (1 / 2 ^ a : ℝ) / 20000 / 32 < 1 / ((2 ^ b : ℕ) : ℝ) ∧
    1 / ((2 ^ b : ℕ) : ℝ) ≤ (1 / 2 ^ a : ℝ) / 20000 / 16 := by
  obtain ⟨a, ha1, ha2⟩ := exists_dyadic h0 (by linarith)
  have hp : (0:ℝ) < 1 / 2 ^ a := by positivity
  obtain ⟨b, hb1, hb2⟩ := exists_dyadic (x := (1 / 2 ^ a : ℝ) / 20000 / 16) (by positivity)
    (by linarith)
  refine ⟨a, b, ha1, ha2, ?_, ?_⟩ <;> push_cast <;> linarith

/-- Theorem 1.1, the test. With absolute constant C the schedule of 2L-1 fresh cohorts, R answers
at each of three visits per person, has both error probabilities below 1/3. -/
theorem three_visit_test : ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
    ∃ (n R : ℕ) (d : Plan L (Cohort L × Fin n)),
      (∀ i h, d.counts i h = if (h : ℕ) ∈ (i.1 : Finset ℕ) then R else 0) ∧
      Fintype.card (Cohort L × Fin n) = (2 * L - 1) * n ∧
      (Fintype.card (Cohort L × Fin n) : ℝ) ≤ C * (L / ε ^ 2) ∧
      (R : ℝ) ≤ C * (Real.log (2 * L / ε) / ε ^ 2) ∧
      ∀ P : Measure Person, IsProbabilityMeasure P →
        (Null L P → d.power P < 1 / 3) ∧ (Far L ε P → 1 - d.power P < 1 / 3) := by
  refine ⟨15000000000000, by norm_num, fun L hL ε h0 h1 => ?_⟩
  obtain ⟨a, b, ha1, ha2, hb1, hb2⟩ := exists_parameters h0 h1
  have hm : 0 < 2 ^ b := by positivity
  have hc : Fintype.card (Cohort L × Fin (perCohort (1 / 2 ^ a))) = people L (1 / 2 ^ a) := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, cohorts_card hL, people]
  refine ⟨perCohort (1 / 2 ^ a), repeats L (2 ^ b) (1 / 2 ^ a),
    cohortPlan L _ _ (fun A y => loss y A) (1 / 2 ^ a / 20000 / 2), fun _ _ => rfl, hc, ?_,
    repeats_cost hL hm h0 h1 ha1 hb1, fun P _ => cohort_errors hL (by positivity) ha2 hm hb2
      (exact_accurate L (by positivity)) P⟩
  rw [hc]
  refine (people_cost hL h0 h1 ha1).trans ?_
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- Each person makes exactly three visits and gives 3R answers. -/
lemma visits_total {L R : ℕ} {A : Finset ℕ} (hA : A ∈ cohorts L) :
    ∑ h, visits (L := L) R A h = 3 * R := by
  have : ∑ h : dates L, visits (L := L) R A h = ∑ h ∈ dates L, if h ∈ A then R else 0 :=
    Finset.sum_coe_sort (dates L) fun h => if h ∈ A then R else 0
  rw [this, Finset.sum_ite_mem, Finset.inter_eq_right.mpr (cohort_subset hA), Finset.sum_const,
    triple_card hA, smul_eq_mul]

end Retention
