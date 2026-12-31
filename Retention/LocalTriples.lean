import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Retention.Contamination
import Retention.Slow

/-! Theorem 1.1, item 2. Visits inside one local triple do not suffice (Section 6.3). -/
noncomputable section
namespace Retention
open Set MeasureTheory Filter Topology

/-- Average over the uniform variable of [0,1]. -/
lemma integral_rate (f : ℝ → ℝ) : ∫ u : Rate, f u = ∫ x in (0:ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact integral_subtype_comap measurableSet_Icc f

section cells
variable {S : Type*} [Fintype S]

/-- The probability of the outcome r when slot s fails with probability c+e(s). -/
def cell (e : S → ℝ) (r : S → Bool) (c : ℝ) : ℝ := ∏ s, lik (1 - c - e s) (r s)

lemma continuous_cell (e : S → ℝ) (r : S → Bool) : Continuous (cell e r) :=
  continuous_finsetProd _ fun s _ => by
    cases r s <;> simp only [lik, Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

lemma lik_low {c : ℝ} (h0 : 1 / 4 ≤ c) (h1 : c ≤ 5 / 8) (b : Bool) : 1 / 4 ≤ lik (1 - c) b := by
  cases b <;> simp only [lik, Bool.false_eq_true, ite_false, ite_true] <;> linarith

lemma cell_pos (r : S → Bool) {c : ℝ} (h0 : 1 / 4 ≤ c) (h1 : c ≤ 5 / 8) : 0 < cell 0 r c :=
  Finset.prod_pos fun s _ => by
    simp only [Pi.zero_apply, sub_zero]; linarith [lik_low h0 h1 (r s)]

variable [DecidableEq S] in
/-- The conditional second moment of a whole record, one factor for each answer. -/
lemma cell_energy {e : S → ℝ} {x c : ℝ} (he : ∀ s, |e s| ≤ x) (h0 : 1 / 4 ≤ c) (h1 : c ≤ 5 / 8) :
    ∑ r, cell e r c ^ 2 / cell 0 r c ≤ Real.exp (Fintype.card S * (16 / 3 * x ^ 2)) := by
  classical
  have h := energy_pi (fun (_ : S) (b : Bool) => lik (1 - c - 0) b)
    (fun (s : S) (b : Bool) => lik (1 - c - e s) b)
  calc _ = ∏ s, energy (fun b => lik (1 - c - 0) b) (fun b => lik (1 - c - e s) b) := h
    _ ≤ ∏ _s : S, Real.exp (16 / 3 * x ^ 2) := by
        refine Finset.prod_le_prod₀ (fun s _ => energy_nonneg fun b => ?_) fun s _ => ?_
        · rw [sub_zero]; linarith [lik_low h0 h1 b]
        · have hs : e s ^ 2 ≤ x ^ 2 := sq_le_sq' (abs_le.mp (he s)).1 (abs_le.mp (he s)).2
          have hv : energy (fun b => lik (1 - c - 0) b) (fun b => lik (1 - c - e s) b) =
              1 + e s ^ 2 / (c * (1 - c)) := by
            have h2 : 0 < c := by linarith
            have h3 : 0 < 1 - c := by linarith
            simp only [energy, Fintype.sum_bool, lik, ite_true, Bool.false_eq_true, ite_false,
              sub_zero, sub_sub_cancel]
            field_simp; ring
          have h4 : 3 / 16 ≤ c * (1 - c) := by nlinarith
          have h5 : e s ^ 2 / (c * (1 - c)) ≤ 16 / 3 * x ^ 2 := by
            rw [div_le_iff₀ (by linarith)]
            nlinarith [sq_nonneg (e s), sq_nonneg x]
          rw [hv]
          linarith [Real.add_one_le_exp (16 / 3 * x ^ 2)]
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]

/-- The probability of r when the failure probability is uniform on [1/4,5/8]. -/
def flatCell (r : S → Bool) : ℝ := ∫ u in (0:ℝ)..1, cell 0 r (3 / 8 * u + 1 / 4)

/-- The probability of r when c is uniform on [1/4+δ,3/8+δ] and slot s fails with probability
c+e(s). -/
def shiftCell (δ : ℝ) (e : S → ℝ) (r : S → Bool) : ℝ :=
  ∫ v in (0:ℝ)..1, cell e r (1 / 8 * v + (1 / 4 + δ))

lemma flatCell_pos (r : S → Bool) : 0 < flatCell r :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    (((continuous_cell 0 r).comp (by fun_prop)).intervalIntegrable _ _)
    (fun u hu => cell_pos r (by linarith [hu.1]) (by linarith [hu.2])) one_pos

section shifted
variable {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 4)
include h0 h1

/-- The density of the shifted variable is three on the overlap. -/
lemma overlap (r : S → Bool) :
    ∫ v in (0:ℝ)..1, cell 0 r (1 / 8 * v + (1 / 4 + δ)) ≤ 3 * flatCell r := by
  rw [flatCell, intervalIntegral.integral_comp_mul_add (cell 0 r) (by norm_num),
    intervalIntegral.integral_comp_mul_add (cell 0 r) (by norm_num), smul_eq_mul, smul_eq_mul]
  have h : ∫ x in (1 / 8 * 0 + (1 / 4 + δ))..(1 / 8 * 1 + (1 / 4 + δ)), cell 0 r x ≤
      ∫ x in (3 / 8 * 0 + 1 / 4 : ℝ)..(3 / 8 * 1 + 1 / 4), cell 0 r x := by
    refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith) ?_
      ((continuous_cell 0 r).intervalIntegrable _ _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (cell_pos r (by linarith [hx.1]) (by linarith [hx.2])).le
  linarith

lemma cell_square (e : S → ℝ) (r : S → Bool) : shiftCell δ e r ^ 2 / flatCell r ≤
    ∫ v in (0:ℝ)..1, 3 * (cell e r (1 / 8 * v + (1 / 4 + δ)) ^ 2 /
      cell 0 r (1 / 8 * v + (1 / 4 + δ))) := by
  have hp := flatCell_pos r
  have ho := overlap h0 h1 r
  set q := shiftCell δ e r with hq
  set l := q / flatCell r with hl
  have hpos : ∀ v ∈ Icc (0:ℝ) 1, 0 < cell 0 r (1 / 8 * v + (1 / 4 + δ)) := fun v hv =>
    cell_pos r (by linarith [hv.1]) (by linarith [hv.2])
  have c1 : Continuous fun v : ℝ => cell e r (1 / 8 * v + (1 / 4 + δ)) :=
    (continuous_cell e r).comp (by fun_prop)
  have c2 : Continuous fun v : ℝ => cell 0 r (1 / 8 * v + (1 / 4 + δ)) :=
    (continuous_cell 0 r).comp (by fun_prop)
  have hsplit : ∫ v in (0:ℝ)..1, (2 * l * cell e r (1 / 8 * v + (1 / 4 + δ)) -
      l ^ 2 / 3 * cell 0 r (1 / 8 * v + (1 / 4 + δ))) =
      2 * l * q - l ^ 2 / 3 * ∫ v in (0:ℝ)..1, cell 0 r (1 / 8 * v + (1 / 4 + δ)) := by
    rw [intervalIntegral.integral_sub ((c1.const_mul _).intervalIntegrable _ _)
      ((c2.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    rfl
  calc q ^ 2 / flatCell r = 2 * l * q - l ^ 2 / 3 * (3 * flatCell r) := by
        rw [hl]; field_simp; ring
    _ ≤ 2 * l * q - l ^ 2 / 3 * ∫ v in (0:ℝ)..1, cell 0 r (1 / 8 * v + (1 / 4 + δ)) := by
        linarith [mul_le_mul_of_nonneg_left ho (by positivity : 0 ≤ l ^ 2 / 3)]
    _ = _ := hsplit.symm
    _ ≤ _ := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (((c1.const_mul _).sub (c2.const_mul _)).intervalIntegrable _ _)
          (ContinuousOn.intervalIntegrable ?_) fun v hv => ?_
        · rw [uIcc_of_le zero_le_one]
          exact continuousOn_const.mul ((c1.pow 2).continuousOn.div c2.continuousOn
            fun v hv => (hpos v hv).ne')
        · have hg := hpos v hv
          set g := cell 0 r (1 / 8 * v + (1 / 4 + δ))
          set f := cell e r (1 / 8 * v + (1 / 4 + δ))
          have : 3 * (f ^ 2 / g) - (2 * l * f - l ^ 2 / 3 * g) = (3 * f - l * g) ^ 2 / (3 * g) := by
            field_simp; ring
          linarith [div_nonneg (sq_nonneg (3 * f - l * g)) (by linarith : 0 ≤ 3 * g)]

variable [DecidableEq S] in
/-- Equation (6.3). -/
theorem averaged_energy {e : S → ℝ} {x : ℝ} (he : ∀ s, |e s| ≤ x) :
    energy (flatCell (S := S)) (shiftCell δ e) ≤
      3 * Real.exp (Fintype.card S * (16 / 3 * x ^ 2)) := by
  have hpos : ∀ v ∈ Icc (0:ℝ) 1, ∀ r : S → Bool, 0 < cell 0 r (1 / 8 * v + (1 / 4 + δ)) :=
    fun v hv r => cell_pos r (by linarith [hv.1]) (by linarith [hv.2])
  have hc : ∀ r : S → Bool, IntervalIntegrable (fun v : ℝ =>
      3 * (cell e r (1 / 8 * v + (1 / 4 + δ)) ^ 2 / cell 0 r (1 / 8 * v + (1 / 4 + δ))))
      volume 0 1 := fun r => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.mul ((((continuous_cell e r).comp (by fun_prop)).pow 2).continuousOn.div
      ((continuous_cell 0 r).comp (by fun_prop)).continuousOn fun v hv => (hpos v hv r).ne')
  have hsum : IntervalIntegrable (fun v : ℝ => ∑ r : S → Bool,
      3 * (cell e r (1 / 8 * v + (1 / 4 + δ)) ^ 2 / cell 0 r (1 / 8 * v + (1 / 4 + δ))))
      volume 0 1 := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ fun r _ => hc r
  calc _ ≤ ∑ r : S → Bool, ∫ v in (0:ℝ)..1, 3 * (cell e r (1 / 8 * v + (1 / 4 + δ)) ^ 2 /
          cell 0 r (1 / 8 * v + (1 / 4 + δ))) := Finset.sum_le_sum fun r _ => cell_square h0 h1 e r
    _ = ∫ v in (0:ℝ)..1, ∑ r : S → Bool, 3 * (cell e r (1 / 8 * v + (1 / 4 + δ)) ^ 2 /
          cell 0 r (1 / 8 * v + (1 / 4 + δ))) :=
        (intervalIntegral.integral_finsetSum fun r _ => hc r).symm
    _ ≤ ∫ _v in (0:ℝ)..1, 3 * Real.exp (Fintype.card S * (16 / 3 * x ^ 2)) := by
        refine intervalIntegral.integral_mono_on zero_le_one hsum intervalIntegrable_const
          fun v hv => ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (cell_energy he (by linarith [hv.1]) (by linarith [hv.2])) (by norm_num)
    _ = _ := by simp

end shifted
end cells

/-- The constant failure probability 1/4+3u/8. -/
def flatRate (u : Rate) : Rate := ⟨3 / 8 * u + 1 / 4, by
  have := u.2; constructor <;> linarith [this.1, this.2]⟩

lemma measurable_flatPerson : Measurable fun u : Rate => single (flatRate u) 0 := by
  refine Measurable.prodMk (Measurable.subtype_mk ?_) measurable_const
  exact measurable_const.sub ((measurable_subtype_coe.const_mul _).add_const _)

/-- The null population of Section 6.3. -/
def flatPeople : Measure Person := (volume : Measure Rate).map fun u => single (flatRate u) 0

/-- The contaminating population of Section 6.3. -/
def slowPeople (L : ℕ) [NeZero L] : Measure Person := (volume : Measure Rate).map (slowPerson L)

instance : IsProbabilityMeasure flatPeople :=
  ⟨by rw [flatPeople, Measure.map_apply measurable_flatPerson .univ]; simp⟩

instance (L : ℕ) [NeZero L] : IsProbabilityMeasure (slowPeople L) :=
  ⟨by rw [slowPeople, Measure.map_apply (measurable_slowPerson L) .univ]; simp⟩

lemma null_flatPeople {L : ℕ} (hL : 1 ≤ L) : Null L flatPeople :=
  (ae_map_iff measurable_flatPerson.aemeasurable (measurableSet_null L)).mpr
    (Eventually.of_forall fun _ => rho_single L hL _ _)

lemma far_slowPeople {L : ℕ} [NeZero L] (hL : 16 ≤ L) :
    (1 / 200) ^ 2 ≤ ∫ p, rho L p ^ 2 ∂(slowPeople L) := by
  have hm := (measurable_rho L).pow_const 2
  rw [slowPeople, integral_map (measurable_slowPerson L).aemeasurable hm.aestronglyMeasurable]
  calc (1 / 200 : ℝ) ^ 2 = ∫ _v : Rate, (1 / 200 : ℝ) ^ 2 := by simp
    _ ≤ _ := integral_mono (integrable_const _)
        (Integrable.of_bound (hm.comp (measurable_slowPerson L)).aestronglyMeasurable 1
          (Eventually.of_forall fun v => by
            have := rho_mem (by omega : 1 ≤ L) (slowPerson L v)
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact pow_le_one₀ this.1 this.2))
        fun v => pow_le_pow_left₀ (by norm_num) (rho_slow L hL v) 2

section records
variable {L : ℕ} {k : Counts L}

lemma date_pos (h : dates L) : 0 < (h : ℕ) := by
  obtain ⟨i, _, h | h | h⟩ := mem_dates.mp h.2 <;> have := day_pos i <;> omega

lemma record_flat (r : Record k) : (recordLaw flatPeople k).real {r} = flatCell r := by
  rw [recordLaw_real, flatPeople, integral_map measurable_flatPerson.aemeasurable
    (measurable_score r).aestronglyMeasurable, flatCell,
    ← integral_rate fun x => cell 0 r (3 / 8 * x + 1 / 4)]
  refine integral_congr_ae (Eventually.of_forall fun u => Finset.prod_congr rfl fun s _ => ?_)
  rw [success_flat _ (by exact_mod_cast date_pos s.1), Pi.zero_apply, sub_zero]
  rfl

lemma record_slow [NeZero L] (t : ℕ) (r : Record k) : (recordLaw (slowPeople L) k).real {r} =
    shiftCell (drift L t) (fun s : Σ h : dates L, Fin (k h) => drift L s.1 - drift L t) r := by
  rw [recordLaw_real, slowPeople, integral_map (measurable_slowPerson L).aemeasurable
    (measurable_score r).aestronglyMeasurable, shiftCell, ← integral_rate fun x =>
      cell (fun s : Σ h : dates L, Fin (k h) => drift L s.1 - drift L t) r
        (1 / 8 * x + (1 / 4 + drift L t))]
  refine integral_congr_ae (Eventually.of_forall fun v => Finset.prod_congr rfl fun s _ => ?_)
  have h := fails_slow L v (date_pos s.1)
  rw [fails, level] at h
  congr 1
  linarith

/-- The number of answers from one local triple. -/
lemma total_local {t : ℕ} (ht : ∀ h : dates L, k h ≠ 0 → (h : ℕ) = t ∨ (h : ℕ) = 2 * t ∨
    (h : ℕ) = 3 * t) {R : ℝ} (hR : ∀ h, (k h : ℝ) ≤ R) (hR0 : 0 ≤ R) :
    (Fintype.card (Σ h : dates L, Fin (k h)) : ℝ) ≤ 3 * R := by
  have hc : (attended k).card ≤ 3 := by
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    refine (Finset.card_le_card (t := {t, 2 * t, 3 * t}) fun x hx => ?_).trans Finset.card_le_three
    obtain ⟨h, hh, rfl⟩ := Finset.mem_map.mp hx
    have := ht h (Finset.mem_filter.mp hh).2
    simpa using this
  have h1 : total k = ∑ h ∈ attended k, k h := by
    rw [total, attended, Finset.sum_filter_ne_zero]
  rw [card_slots, h1]
  push_cast
  calc ∑ h ∈ attended k, (k h : ℝ) ≤ ∑ _h ∈ attended k, R := Finset.sum_le_sum fun h _ => hR h
    _ = (attended k).card * R := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 3 * R := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hR0

/-- Equation (6.3) for the records, uniformly in the triple and in the allocation of repeats. -/
lemma local_energy [NeZero L] {t : ℕ} (ht : ∀ h : dates L, k h ≠ 0 → (h : ℕ) = t ∨
    (h : ℕ) = 2 * t ∨ (h : ℕ) = 3 * t) {R : ℝ} (hR : ∀ h, (k h : ℝ) ≤ R) (hR0 : 0 ≤ R) :
    Covers flatPeople (slowPeople L) k ∧
      recordEnergy flatPeople (slowPeople L) k ≤ 3 * Real.exp (4 * R / L ^ 2) := by
  classical
  have hL := size_pos L
  refine ⟨fun r hr => absurd hr (by rw [record_flat]; exact (flatCell_pos r).ne'), ?_⟩
  have hs : ∀ s : Σ h : dates L, Fin (k h), |drift L s.1 - drift L t| ≤ 1 / (2 * L) := fun s =>
    drift_local L (ht s.1 fun h0 => (Fin.isEmpty_iff.mpr h0).elim s.2)
  have h := averaged_energy (drift_mem L t).1 (drift_mem L t).2 hs
  unfold recordEnergy
  simp_rw [record_flat, record_slow t]
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  calc _ ≤ 3 * R * (16 / 3 * (1 / (2 * (L:ℝ))) ^ 2) :=
        mul_le_mul_of_nonneg_right (total_local ht hR hR0) (by positivity)
    _ = _ := by field_simp; ring

end records

/-- The two growth conditions on L behind the conclusion of Section 6.3. -/
lemma exists_large (A B : ℝ) : ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → A ≤ (L : ℝ) ^ (1 / 3 : ℝ) ∧
    B * ((Real.log 2 + 5 / 3 * Real.log L) / (L : ℝ) ^ (2 / 3 : ℝ)) ≤ 1 / 4 := by
  have t1 : Tendsto (fun x : ℝ => x ^ (1 / 3 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  have t2 : Tendsto (fun x : ℝ => x ^ (2 / 3 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  have t3 : Tendsto (fun x : ℝ => Real.log x / x ^ (2 / 3 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num)).tendsto_div_nhds_zero
  have t4 : Tendsto (fun x : ℝ => B * ((Real.log 2 + 5 / 3 * Real.log x) / x ^ (2 / 3 : ℝ)))
      atTop (𝓝 0) := by
    have := ((t2.const_div_atTop (Real.log 2)).add (t3.const_mul (5 / 3))).const_mul B
    simp only [mul_zero, add_zero] at this
    refine this.congr fun x => ?_
    ring
  have := tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually
    ((t1.eventually_ge_atTop A).and (t4.eventually_le_const (by norm_num : (0:ℝ) < 1 / 4)))
  exact eventually_atTop.mp this

/-- Theorem 1.1, item 2. Take ε = L^(-2/3) and let all dates of a person lie in one local triple
{t,2t,3t}, which may differ between people. For every C₁ and C₂ and all large L, no successful
prescheduled test has at most C₁L/ε² people and at most C₂ε⁻²log(2L/ε) answers per visit. -/
theorem local_triples_insufficient {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ ε : ℝ, ε = (L : ℝ) ^ (-(2 / 3) : ℝ) →
      ∀ (ι : Type) [Fintype ι] (d : Design L ι),
        (∀ s i, ∃ j < L, ∀ h : dates L, (d.plan s).counts i h ≠ 0 →
          (h : ℕ) = day j ∨ (h : ℕ) = 2 * day j ∨ (h : ℕ) = 3 * day j) →
        (Fintype.card ι : ℝ) ≤ C₁ * (L / ε ^ 2) →
        (∀ s i h, ((d.plan s).counts i h : ℝ) ≤ C₂ * (Real.log (2 * L / ε) / ε ^ 2)) →
        ¬ d.Valid ε := by
  obtain ⟨L₀, hL₀⟩ := exists_large (max 200 (36 * 200 ^ 4 * C₁)) C₂
  refine ⟨max 16 L₀, fun L hL ε hε ι _ d hloc hN hR hv => ?_⟩
  have hL16 : 16 ≤ L := (le_max_left _ _).trans hL
  obtain ⟨ha, hb⟩ := hL₀ L ((le_max_right _ _).trans hL)
  have : NeZero L := ⟨by omega⟩
  have hLr : (16:ℝ) ≤ L := by exact_mod_cast hL16
  have hLp : (0:ℝ) < L := by linarith
  set a := (L : ℝ) ^ (1 / 3 : ℝ) with haL
  have ha0 : 0 < a := Real.rpow_pos_of_pos hLp _
  have ha200 : 200 ≤ a := (le_max_left _ _).trans ha
  have haC : 36 * 200 ^ 4 * C₁ ≤ a := (le_max_right _ _).trans ha
  have h3 : (L : ℝ) = a ^ 3 := by
    rw [haL, ← Real.rpow_natCast, ← Real.rpow_mul hLp.le]; norm_num
  have h2 : (L : ℝ) ^ (2 / 3 : ℝ) = a ^ 2 := by
    rw [haL, ← Real.rpow_natCast, ← Real.rpow_mul hLp.le]; norm_num
  have hεa : ε = 1 / a ^ 2 := by rw [hε, Real.rpow_neg hLp.le, h2, one_div]
  have h0 : 0 < ε := by rw [hεa]; positivity
  have hlog : Real.log (2 * L / ε) = Real.log 2 + 5 / 3 * Real.log L := by
    rw [Real.log_div (by positivity) h0.ne', Real.log_mul (by norm_num) hLp.ne', hε,
      Real.log_rpow hLp]
    ring
  have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set R := C₂ * (Real.log (2 * L / ε) / ε ^ 2) with hRdef
  have hR0 : 0 ≤ R := by rw [hRdef, hlog]; positivity
  have hRL : 4 * R / (L : ℝ) ^ 2 ≤ 1 := by
    have : 4 * R / (L : ℝ) ^ 2 =
        4 * (C₂ * ((Real.log 2 + 5 / 3 * Real.log L) / (L : ℝ) ^ (2 / 3 : ℝ))) := by
      rw [hRdef, hlog, h2, hεa]
      generalize Real.log 2 + 5 / 3 * Real.log L = y
      rw [h3]; field_simp
    linarith
  let w : Rate := ⟨200 ^ 2 * ε ^ 2, by positivity, by
    rw [hεa, div_pow, one_pow, ← pow_mul, mul_one_div, div_le_one (by positivity)]
    calc (200 : ℝ) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by norm_num) ha200 2
      _ ≤ a ^ (2 * 2) := pow_le_pow_right₀ (by linarith) (by norm_num)⟩
  have hw : (w : ℝ) = 200 ^ 2 * ε ^ 2 := rfl
  have key := contaminated_bound (by omega : 1 ≤ L) d (E := 3 * Real.exp 1) hv w flatPeople
    (slowPeople L) (null_flatPeople (by omega))
    (by rw [hw]; nlinarith [far_slowPeople hL16, sq_nonneg ε,
          mul_le_mul_of_nonneg_left (far_slowPeople hL16) (sq_nonneg ε)])
    (fun s i => by
      obtain ⟨j, _, hj⟩ := hloc s i
      obtain ⟨h4, h5⟩ := local_energy hj (hR s i) hR0
      exact ⟨h4, h5.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hRL) (by norm_num))⟩)
  refine absurd key (not_le.mpr (exp_quarter ?_))
  have he : 3 * Real.exp 1 ≤ 9 := by linarith [Real.exp_one_lt_d9]
  calc (Fintype.card ι : ℝ) * ((w : ℝ) ^ 2 * (3 * Real.exp 1))
      ≤ C₁ * (L / ε ^ 2) * ((w : ℝ) ^ 2 * 9) :=
        mul_le_mul hN (mul_le_mul_of_nonneg_left he (sq_nonneg _)) (by positivity) (by positivity)
    _ = 9 * 200 ^ 4 * C₁ / a := by rw [hw, hεa, h3]; field_simp
    _ ≤ 1 / 4 := by rw [div_le_iff₀ ha0]; linarith

end Retention
