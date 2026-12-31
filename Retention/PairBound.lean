import Mathlib.Analysis.Complex.ExponentialBounds
import Retention.Divergence
import Retention.Increments
import Retention.Populations

/-! Theorem 1.2, third assertion. With two answers per person the scale of within-person mixing
stays hidden (Section 3.3). -/
noncomputable section
namespace Retention
open Set MeasureTheory

/-- The factors (1/4)^(1/2^j). In the notation of Section 3.3 this is r_{j-1}. -/
def root (j : ℕ) : Rate := ⟨(1 / 4 : ℝ) ^ ((1 / 2 ^ j : ℝ)), Real.rpow_nonneg (by norm_num) _,
  Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)⟩

lemma root_zero : (root 0 : ℝ) = 1 / 4 := by simp [root]

lemma root_sq (j : ℕ) : (root (j + 1) : ℝ) ^ 2 = root j := by
  simp only [root]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1
  rw [pow_succ]; field_simp; norm_num

lemma root_mono : Monotone fun j => (root j : ℝ) :=
  monotone_nat_of_le_succ fun j => by
    rw [← root_sq j, sq]
    exact mul_le_of_le_one_left (root (j + 1)).2.1 (root (j + 1)).2.2

lemma root_day (j : ℕ) : (root (j + 1) : ℝ) ^ day j = 1 / 2 := by
  induction j with
  | zero =>
    have h := root_sq 0
    rw [root_zero] at h
    have h0 := (root (0 + 1)).2.1
    rw [day, pow_zero, pow_one]
    nlinarith
  | succ j ih => rw [next_day, pow_mul, root_sq, ih]

/-- The step Δ_j(h) of the two factors at scale j. -/
def stepAt (j h : ℕ) : ℝ := (root (j + 1) : ℝ) ^ h - (root j : ℝ) ^ h

lemma stepAt_mem (j h : ℕ) : 0 ≤ stepAt j h ∧ stepAt j h ≤ 1 := by
  have h1 := pow_le_pow_left₀ (root j).2.1 (root_mono (Nat.le_succ j)) h
  have h2 : (root (j + 1) : ℝ) ^ h ≤ 1 := pow_le_one₀ (root (j + 1)).2.1 (root (j + 1)).2.2
  have h3 : 0 ≤ (root j : ℝ) ^ h := pow_nonneg (root j).2.1 h
  exact ⟨sub_nonneg.mpr h1, by unfold stepAt; linarith⟩

/-- The telescoping bound in (3.1). -/
lemma sum_steps (L h g : ℕ) : ∑ j ∈ Finset.range L, stepAt j h * stepAt j g ≤ 1 := by
  calc _ ≤ ∑ j ∈ Finset.range L, stepAt j h :=
        Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (stepAt_mem j h).1 (stepAt_mem j g).2
    _ = (root L : ℝ) ^ h - (root 0 : ℝ) ^ h :=
        Finset.sum_range_sub (fun j => (root j : ℝ) ^ h) L
    _ ≤ 1 := by
        have h2 : (root L : ℝ) ^ h ≤ 1 := pow_le_one₀ (root L).2.1 (root L).2.2
        have h3 : 0 ≤ (root 0 : ℝ) ^ h := pow_nonneg (root 0).2.1 h
        linarith

section populations
variable (L : ℕ) [NeZero L] (b : Rate)

/-- One factor per person, drawn from a random scale. -/
def oneFactor : Measure Person := evenly fun x : Fin L × Bool =>
  single b (root (if x.2 then x.1 + 1 else x.1))

/-- Both factors of the scale within each person. -/
def twoFactors : Measure Person := evenly fun j : Fin L => double b (root (j + 1)) (root j)

instance : IsProbabilityMeasure (oneFactor L b) := by unfold oneFactor; infer_instance
instance : IsProbabilityMeasure (twoFactors L b) := by unfold twoFactors; infer_instance

def pairNull : Measure Person := blend halfRate (Measure.dirac (single halfRate 0)) (oneFactor L b)
def pairAlt : Measure Person := blend halfRate (Measure.dirac (single halfRate 0)) (twoFactors L b)

instance : IsProbabilityMeasure (pairNull L b) := by unfold pairNull; infer_instance
instance : IsProbabilityMeasure (pairAlt L b) := by unfold pairAlt; infer_instance

omit [NeZero L] in
lemma null_pairNull (hL : 1 ≤ L) : Null L (pairNull L b) :=
  Null.blend _ (null_dirac (rho_single L hL _ _)) (null_evenly fun _ => rho_single L hL _ _)

end populations

lemma success_single_nat (b v : Rate) (h : ℕ) :
    (success (single b v) h : ℝ) = 1 - b + b * (v : ℝ) ^ h := by
  rw [success_single, NNReal.coe_natCast, Real.rpow_natCast]

lemma success_double_nat (b v w : Rate) (h : ℕ) :
    (success (double b v w) h : ℝ) = 1 - b + b * (((v : ℝ) ^ h + (w : ℝ) ^ h) / 2) := by
  rw [success_double, NNReal.coe_natCast, Real.rpow_natCast, Real.rpow_natCast]

/-- The mixed curve at scale j is at distance at least γb. -/
lemma rho_twoFactors {L : ℕ} (j : Fin L) {b : Rate} (hb : 0 < (b : ℝ)) :
    gam * b ≤ rho L (double b (root (j + 1)) (root j)) := by
  have v : ∀ h, fails (double b (root (j + 1)) (root j)) h =
      b * (1 - ((root (j + 1) : ℝ) ^ h + (root j : ℝ) ^ h) / 2) := fun h => by
    rw [fails, success_double_nat]; ring
  have r1 := root_day j
  have r2 : (root (j : ℕ) : ℝ) ^ day j = 1 / 4 := by
    rw [← root_sq, ← pow_mul, mul_comm, pow_mul, r1]; norm_num
  have m : ∀ c x : ℕ, ∀ r : ℝ, r ^ (c * x) = (r ^ x) ^ c := fun c x r => by
    rw [mul_comm, pow_mul]
  refine det_witness j.2 _ hb (fun c _ => ?_) ?_
  · rw [v]
    have h1 := pow_nonneg (root ((j : ℕ) + 1)).2.1 (c * day j)
    have h2 := pow_nonneg (root (j : ℕ)).2.1 (c * day j)
    exact mul_le_of_le_one_right hb.le (by linarith)
  · simp only [det, v, m, r1, r2]
    apply le_of_eq; ring

lemma far_pairAlt {L : ℕ} [NeZero L] (hL : 1 ≤ L) {b : Rate} (hb : 0 < (b : ℝ)) {ε : ℝ}
    (hε : 2 * ε = gam * b) : Far L ε (pairAlt L b) := by
  have hg : 0 < gam := by norm_num [gam]
  rw [Far, pairAlt, integral_blend _ (integrable_rho_sq hL _) (integrable_rho_sq hL _),
    integral_dirac' _ _ ((measurable_rho L).pow_const 2).stronglyMeasurable, twoFactors,
    integral_evenly _ ((measurable_rho L).pow_const 2), rho_single L hL]
  have h1 : (Fintype.card (Fin L) : ℝ) * (gam * b) ^ 2 ≤
      ∑ j : Fin L, rho L (double b (root (j + 1)) (root j)) ^ 2 := by
    calc _ = ∑ _j : Fin L, (gam * b) ^ 2 := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ =>
        pow_le_pow_left₀ (mul_nonneg hg.le hb.le) (rho_twoFactors j hb) 2
  have hc : (0:ℝ) < Fintype.card (Fin L) := by rw [Fintype.card_fin]; exact_mod_cast hL
  have h2 : (gam * b) ^ 2 ≤
      (∑ j : Fin L, rho L (double b (root (j + 1)) (root j)) ^ 2) / Fintype.card (Fin L) :=
    (le_div_iff₀ hc).mpr (by linarith)
  have h3 : (halfRate : ℝ) = 1 / 2 := rfl
  have h4 : (gam * b) ^ 2 = 4 * ε ^ 2 := by rw [← hε]; ring
  rw [h3]
  linarith [sq_nonneg ε]

/-- For at most two answers, averaging the curve first and averaging the record first differ by
one product of two changes. -/
lemma product_average {S : Type*} [Fintype S] (hS : Fintype.card S ≤ 2) :
    (∀ a c : S → ℝ, ∏ s, (a s + c s) / 2 - (∏ s, a s + ∏ s, c s) / 2 = 0) ∨
    ∃ s t : S, ∀ a c : S → ℝ, ∏ s, (a s + c s) / 2 - (∏ s, a s + ∏ s, c s) / 2 =
      -((a s - c s) * (a t - c t)) / 4 := by
  classical
  rcases (by omega : Fintype.card S = 0 ∨ Fintype.card S = 1 ∨ Fintype.card S = 2) with h | h | h
  · left
    have := Fintype.card_eq_zero_iff.mp h
    intro a c; simp
  · left
    obtain ⟨s, hs⟩ := Fintype.card_eq_one_iff.mp h
    have : (Finset.univ : Finset S) = {s} := by ext x; simp [hs x]
    intro a c; simp only [this, Finset.prod_singleton]; ring
  · right
    obtain ⟨s, t, hne, hu⟩ := Finset.card_eq_two.mp (Finset.card_univ.trans h)
    refine ⟨s, t, fun a c => ?_⟩
    simp only [hu, Finset.prod_pair hne]; ring

lemma lik_average (x y : ℝ) (b : Bool) : lik ((x + y) / 2) b = (lik x b + lik y b) / 2 := by
  cases b <;> simp [lik]; ring

lemma lik_sub (x y : ℝ) (b : Bool) : |lik x b - lik y b| = |x - y| := by
  cases b
  · simp only [lik, Bool.false_eq_true, ite_false]
    rw [abs_sub_comm x y]; congr 1; ring
  · simp [lik]

section records
variable {L : ℕ} [NeZero L] {k : Counts L} (b : Rate)

/-- The number of answers of a person. -/
def total (k : Counts L) : ℕ := ∑ h, k h

omit [NeZero L] in
lemma card_slots (k : Counts L) : Fintype.card (Σ h : dates L, Fin (k h)) = total k := by
  simp [total]

omit [NeZero L] in
lemma scale_difference (hk : total k ≤ 2) (r : Record k) : ∃ h g : ℕ, ∀ j : ℕ,
    |score r (double b (root (j + 1)) (root j)) -
      (score r (single b (root (j + 1))) + score r (single b (root j))) / 2| ≤
      (b : ℝ) ^ 2 / 4 * (stepAt j h * stepAt j g) := by
  have hmid : ∀ (j : ℕ) (h : ℕ), (success (double b (root (j + 1)) (root j)) h : ℝ) =
      ((success (single b (root (j + 1))) h : ℝ) + success (single b (root j)) h) / 2 :=
    fun j h => by rw [success_double_nat, success_single_nat, success_single_nat]; ring
  have hrw : ∀ j, score r (double b (root (j + 1)) (root j)) =
      ∏ s : Σ h : dates L, Fin (k h), (lik (success (single b (root (j + 1))) (s.1 : ℕ)) (r s) +
        lik (success (single b (root j)) (s.1 : ℕ)) (r s)) / 2 := fun j =>
    Finset.prod_congr rfl fun s _ => by rw [hmid, lik_average]
  have hdiff : ∀ (j h : ℕ), (success (single b (root (j + 1))) h : ℝ) -
      success (single b (root j)) h = b * stepAt j h := fun j h => by
    rw [success_single_nat, success_single_nat, stepAt]; ring
  rcases product_average ((card_slots k).trans_le hk) with h0 | ⟨s, t, hst⟩
  · refine ⟨0, 0, fun j => ?_⟩
    rw [hrw, score, score, h0, abs_zero]
    have := stepAt_mem j 0
    exact mul_nonneg (by positivity) (mul_nonneg this.1 this.1)
  · refine ⟨s.1, t.1, fun j => ?_⟩
    rw [hrw, score, score, hst, abs_div, abs_neg, abs_mul, lik_sub, lik_sub, hdiff, hdiff,
      abs_of_nonneg (mul_nonneg b.2.1 (stepAt_mem j _).1),
      abs_of_nonneg (mul_nonneg b.2.1 (stepAt_mem j _).1), abs_of_pos (by norm_num : (0:ℝ) < 4)]
    apply le_of_eq; ring

/-- Every cell of the record law changes by at most b²/(8L), as in (3.1). -/
lemma cell_change (hk : total k ≤ 2) (r : Record k) :
    |(recordLaw (pairAlt L b) k).real {r} - (recordLaw (pairNull L b) k).real {r}| ≤
      (b : ℝ) ^ 2 / (8 * L) := by
  have hL : (0:ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  obtain ⟨h, g, hj⟩ := scale_difference b hk r
  rw [recordLaw_real, recordLaw_real, pairAlt, pairNull,
    integral_blend _ (integrable_score _ r) (integrable_score _ r),
    integral_blend _ (integrable_score _ r) (integrable_score _ r), add_sub_add_left_eq_sub,
    twoFactors, oneFactor, integral_evenly _ (measurable_score r),
    integral_evenly _ (measurable_score r), Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ite_true,
    Bool.false_eq_true, ite_false, Nat.cast_mul, Nat.cast_ofNat]
  have h3 : (halfRate : ℝ) = 1 / 2 := rfl
  have e : ∀ A B : Fin L → ℝ, (halfRate : ℝ) * ((∑ j, A j) / L) - halfRate * ((∑ j, B j) / (L * 2)) =
      (∑ j, (A j - B j / 2)) / (2 * L) := fun A B => by
    rw [h3, Finset.sum_sub_distrib, ← Finset.sum_div]; field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * L), div_le_div_iff₀ (by positivity)
    (by positivity)]
  have hsum : |∑ j : Fin L, (score r (double b (root (j + 1)) (root j)) -
      (score r (single b (root (j + 1))) + score r (single b (root j))) / 2)| ≤ (b : ℝ) ^ 2 / 4 := by
    calc _ ≤ ∑ j : Fin L, (b : ℝ) ^ 2 / 4 * (stepAt j h * stepAt j g) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hj j)
      _ = (b : ℝ) ^ 2 / 4 * ∑ j ∈ Finset.range L, stepAt j h * stepAt j g := by
          rw [← Finset.mul_sum, Finset.sum_range]
      _ ≤ (b : ℝ) ^ 2 / 4 * 1 := mul_le_mul_of_nonneg_left (sum_steps L h g) (by positivity)
      _ = _ := mul_one _
  nlinarith

/-- The common branch keeps every cell at least 1/8. -/
lemma cell_floor (hk : total k ≤ 2) (r : Record k) :
    1 / 8 ≤ (recordLaw (pairNull L b) k).real {r} := by
  rw [recordLaw_real, pairNull, integral_blend _ (integrable_score _ r) (integrable_score _ r),
    integral_dirac' _ _ (measurable_score r).stronglyMeasurable]
  have h1 : 0 ≤ ∫ p, score r p ∂(oneFactor L b) := integral_nonneg fun p => (score_mem r p).1
  have h2 : score r (single halfRate 0) = (1 / 2) ^ total k := by
    have : ∀ s : Σ h : dates L, Fin (k h),
        lik (success (single halfRate 0) (s.1 : ℕ)) (r s) = 1 / 2 := fun s => by
      have hpos : 0 < (s.1 : ℕ) := by
        obtain ⟨i, _, h | h | h⟩ := mem_dates.mp s.1.2 <;> have := day_pos i <;> omega
      rw [success_flat _ (by exact_mod_cast hpos)]
      cases r s
      · simp only [lik, halfRate, Bool.false_eq_true, ite_false]; norm_num
      · simp only [lik, halfRate, ite_true]; norm_num
    rw [score, Finset.prod_congr rfl fun s _ => this s, Finset.prod_const, Finset.card_univ,
      card_slots]
  have h3 : (1 / 2 : ℝ) ^ 2 ≤ (1 / 2) ^ total k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have h4 : (halfRate : ℝ) = 1 / 2 := rfl
  rw [h2, h4]
  linarith

/-- The individual second moment is at most 1+b⁴/(2L²). -/
lemma pair_energy (hk : total k ≤ 2) :
    recordEnergy (pairNull L b) (pairAlt L b) k ≤ 1 + (b : ℝ) ^ 4 / (2 * L ^ 2) := by
  set p := fun r : Record k => (recordLaw (pairNull L b) k).real {r}
  set q := fun r : Record k => (recordLaw (pairAlt L b) k).real {r}
  have hp : ∀ r, 1 / 8 ≤ p r := cell_floor b hk
  have hL : (0:ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hq : ∀ r, (q r - p r) ^ 2 ≤ ((b : ℝ) ^ 2 / (8 * L)) ^ 2 := fun r =>
    sq_le_sq' (abs_le.mp (cell_change b hk r)).1 (abs_le.mp (cell_change b hk r)).2
  have hc : (Fintype.card (Record k) : ℝ) ≤ 4 := by
    rw [Fintype.card_fun, card_slots, Fintype.card_bool]
    exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hk : 2 ^ total k ≤ 2 ^ 2)
  calc energy p q ≤ ∑ r, (2 * q r - p r + 8 * ((b : ℝ) ^ 2 / (8 * L)) ^ 2) := by
        refine Finset.sum_le_sum fun r _ => ?_
        have h0 : 0 < p r := by linarith [hp r]
        rw [div_le_iff₀ h0]
        nlinarith [hq r, hp r, mul_le_mul_of_nonneg_left (hp r)
          (sq_nonneg ((b : ℝ) ^ 2 / (8 * L)))]
    _ = 1 + Fintype.card (Record k) * (8 * ((b : ℝ) ^ 2 / (8 * L)) ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_real_univ,
          sum_real_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ 1 + 4 * (8 * ((b : ℝ) ^ 2 / (8 * L)) ^ 2) := by
        gcongr
    _ = _ := by field_simp; ring

end records

/-- Theorem 1.2, third assertion. Every prescheduled test with at most two answers per person that
meets both error bounds needs at least γ⁴L²/(36ε⁴) people. -/
theorem two_answers_bound {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (h0 : 0 < ε) (hε : ε ≤ 3 / 10240)
    {ι : Type} [Fintype ι] (d : Design L ι) (htwo : ∀ s i, total ((d.plan s).counts i) ≤ 2)
    (hv : d.Valid ε) : gam ^ 4 / 36 * (L ^ 2 / ε ^ 4) ≤ Fintype.card ι := by
  have : NeZero L := ⟨by omega⟩
  have hg : 0 < gam := by norm_num [gam]
  have hLr : (0:ℝ) < L := by exact_mod_cast hL
  let b : Rate := ⟨2 * ε / gam, by positivity, by
    rw [div_le_one hg]; norm_num [gam]; linarith⟩
  have hbv : (b : ℝ) = 2 * ε / gam := rfl
  have hb : 0 < (b : ℝ) := by rw [hbv]; positivity
  have h1 := d.comparison hv (pairNull L b) (pairAlt L b) (null_pairNull L b hL)
    (far_pairAlt hL hb (by rw [hbv]; field_simp))
    (fun s i r hr => absurd hr (by linarith [cell_floor b (htwo s i) r] :
      (recordLaw (pairNull L b) ((d.plan s).counts i)).real {r} ≠ 0))
    (fun s i => pair_energy b (htwo s i))
  by_contra hc
  push Not at hc
  have hn : (Fintype.card ι : ℝ) * ((b : ℝ) ^ 4 / (2 * L ^ 2)) < 2 / 9 := by
    calc _ < gam ^ 4 / 36 * (L ^ 2 / ε ^ 4) * ((b : ℝ) ^ 4 / (2 * L ^ 2)) :=
          mul_lt_mul_of_pos_right hc (by positivity)
      _ = 2 / 9 := by rw [hbv]; field_simp; norm_num
  have h2 : Real.exp ((Fintype.card ι : ℝ) * ((b : ℝ) ^ 4 / (2 * L ^ 2))) < 13 / 9 := by
    refine (Real.exp_lt_exp.mpr hn).trans ?_
    have h9 : Real.exp (2 / 9) ^ 9 < (13 / 9) ^ 9 := by
      rw [← Real.exp_nat_mul]
      have : ((9:ℕ):ℝ) * (2 / 9) = 2 * 1 := by norm_num
      rw [this, two_mul, Real.exp_add]
      have := Real.exp_one_lt_d9
      have hp := Real.exp_pos 1
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 9 (by norm_num) h9
  linarith

end Retention
