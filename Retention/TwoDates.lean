import Retention.Contamination
import Retention.Matching
import Retention.PairBound
import Retention.SameDelay

/-! Theorem 1.1, item 1. Two menu dates per person do not suffice, even with arbitrary
replication (Section 6.2). -/
noncomputable section
namespace Retention
open Set MeasureTheory

/-- The fixed contaminant x(h) = 2^(-h)/2. -/
def outlier : Person := double 1 0 halfRate

/-- The contaminant is at distance d₀ ≥ 1/224, since its determinant is 1/32 and two triples in
[0,1] at distance d have determinants within 7d. -/
lemma outlier_distance {L : ℕ} (hL : 1 ≤ L) : 1 / 224 ≤ rho L outlier := by
  have v : ∀ c : ℕ, 0 < c → fails outlier c = 1 - (1 / 2) ^ c / 2 := fun c hc => by
    rw [fails, outlier, success_double_nat]
    simp [halfRate, zero_pow hc.ne']
  obtain ⟨f, hf⟩ : ∃ f : Fit, closeOn (fails outlier) f (dates L) (rho L outlier) :=
    (loss_spec (fails outlier) (dates_nonempty hL)).1
  have h1 := abs_le.mp (hf 1 (one_mem_dates hL (by simp)))
  have h2 := abs_le.mp (hf 2 (one_mem_dates hL (by simp)))
  have h3 := abs_le.mp (hf 3 (one_mem_dates hL (by simp)))
  have hz := det_fit f 1
  rw [v _ (by norm_num)] at h1 h2 h3
  simp only [det, mul_one] at hz
  have m1 := f.nonneg 1
  have m2 := f.mono (by norm_num : 1 ≤ 2)
  have m3 := f.mono (by norm_num : 2 ≤ 3)
  have m4 : f.val 3 ≤ 1 :=
    (mul_le_of_le_one_right f.b₀ (by linarith [pow_nonneg f.v₀ 3])).trans f.b₁
  have hd := (rho_mem hL outlier).1
  set d := rho L outlier
  set z1 := f.val 1
  set z2 := f.val 2
  set z3 := f.val 3
  norm_num at h1 h2 h3
  have e1 : (3 / 4 - z1) * (z3 - z2) ≤ d * 1 :=
    mul_le_mul (by linarith [h1.2]) (by linarith) (by linarith) hd
  have e2 : ((z2 - z1) - 1 / 8) * ((z2 - z1) + 1 / 8) ≤ 2 * d * 2 :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  nlinarith

/-- For each date of {1,2,3} a single-rate curve agrees with the contaminant at the other two. -/
lemma exists_matches (o : Fin 3) : ∃ b v : Rate, ∀ h : ℕ, h = 1 ∨ h = 2 ∨ h = 3 →
    h ≠ (o : ℕ) + 1 → fails (single b v) h = fails outlier h := by
  have key : ∀ {h g : ℕ}, 0 < h → h < g → ∃ b v : Rate, ∀ x, x = h ∨ x = g →
      fails (single b v) x = fails outlier x := fun hh hg => by
    obtain ⟨b, v, h1, h2⟩ := matching outlier hh hg
    refine ⟨b, v, fun x hx => ?_⟩
    rcases hx with rfl | rfl
    · rw [fails_single, h1]
    · rw [fails_single, h2]
  fin_cases o
  · obtain ⟨b, v, h⟩ := key (h := 2) (g := 3) (by norm_num) (by norm_num)
    exact ⟨b, v, fun x hx hne => h x (by simp at hne; omega)⟩
  · obtain ⟨b, v, h⟩ := key (h := 1) (g := 3) (by norm_num) (by norm_num)
    exact ⟨b, v, fun x hx hne => h x (by simp at hne; omega)⟩
  · obtain ⟨b, v, h⟩ := key (h := 1) (g := 2) (by norm_num) (by norm_num)
    exact ⟨b, v, fun x hx hne => h x (by simp at hne; omega)⟩

lemma menu_one {h : ℕ} (hh : h ∈ dates 1) : h = 1 ∨ h = 2 ∨ h = 3 := by
  obtain ⟨i, hi, h1⟩ := mem_dates.mp hh
  obtain rfl : i = 0 := by omega
  simpa [day] using h1

/-- Two attended dates leave one date of {1,2,3} unused. -/
lemma exists_unused {k : Counts 1} (hk : (attended k).card ≤ 2) :
    ∃ o : Fin 3, ∀ h : dates 1, k h ≠ 0 → (h : ℕ) ≠ (o : ℕ) + 1 := by
  by_contra hc
  push Not at hc
  choose f hf0 hf using hc
  have hinj : Function.Injective f := fun a b hab => by
    have h1 := hf a
    rw [hab, hf b] at h1
    exact Fin.ext (by omega)
  have : Finset.univ.image f ⊆ attended k := fun x hx => by
    obtain ⟨o, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf0 o⟩
  have := Finset.card_le_card this
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at this
  omega

/-- The three matching curves with equal weights dominate a third of the contaminating record. -/
lemma matched_dominates {f : Fin 3 → Person} (hf : ∀ o : Fin 3, ∀ h : ℕ, h = 1 ∨ h = 2 ∨ h = 3 →
    h ≠ (o : ℕ) + 1 → fails (f o) h = fails outlier h) {k : Counts 1}
    (hk : (attended k).card ≤ 2) (r : Record k) :
    (recordLaw (Measure.dirac outlier) k).real {r} ≤ 3 * (recordLaw (evenly f) k).real {r} := by
  obtain ⟨o, ho⟩ := exists_unused hk
  rw [recordLaw_real, recordLaw_real, integral_dirac' _ _ (measurable_score r).stronglyMeasurable,
    integral_evenly _ (measurable_score r), Fintype.card_fin]
  have he : score r outlier = score r (f o) := Finset.prod_congr rfl fun s _ => by
    have hs : k s.1 ≠ 0 := fun h0 => (Fin.isEmpty_iff.mpr h0).elim s.2
    have := hf o s.1 (menu_one s.1.2) (ho s.1 hs)
    simp only [fails] at this
    congr 1
    linarith
  have h1 : score r (f o) ≤ ∑ j, score r (f j) :=
    Finset.single_le_sum (fun j _ => (score_mem r (f j)).1) (Finset.mem_univ o)
  rw [he]
  push_cast
  linarith

/-- Theorem 1.1, item 1. For L = 1 and every constant C₁, every successful prescheduled test that
visits each person at no more than two dates of the menu needs more than C₁/ε² people once ε is
small. There is no bound on the number of answers. -/
theorem two_dates_insufficient {C : ℝ} (hC : 0 < C) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∀ (ι : Type) [Fintype ι] (d : Design 1 ι),
      (∀ s i, (attended ((d.plan s).counts i)).card ≤ 2) → d.Valid ε →
        C * ((1 : ℕ) / ε ^ 2) < Fintype.card ι := by
  have hg : 0 < gam := by norm_num [gam]
  set ε₀ := min gam (Real.sqrt (gam ^ 4 / (12 * C))) with hε₀
  have hs : 0 < Real.sqrt (gam ^ 4 / (12 * C)) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨ε₀, lt_min hg hs, fun ε h0 hε ι _ d hd hv => ?_⟩
  have hεg : ε ≤ gam := hε.trans (min_le_left _ _)
  have hε2 : ε ^ 2 ≤ gam ^ 4 / (12 * C) := by
    calc _ ≤ Real.sqrt (gam ^ 4 / (12 * C)) ^ 2 :=
          pow_le_pow_left₀ h0.le (hε.trans (min_le_right _ _)) 2
      _ = _ := Real.sq_sqrt (by positivity)
  choose b v hbv using exists_matches
  have hr : gam ≤ rho 1 outlier := rho_mixed le_rfl
  have hr0 : 0 < rho 1 outlier := hg.trans_le hr
  let w : Rate := ⟨ε ^ 2 / rho 1 outlier ^ 2, by positivity, by
    rw [div_le_one (by positivity)]; exact pow_le_pow_left₀ h0.le (hεg.trans hr) 2⟩
  have hw : (w : ℝ) = ε ^ 2 / rho 1 outlier ^ 2 := rfl
  have hw2 : (w : ℝ) ^ 2 ≤ ε ^ 4 / gam ^ 4 := by
    rw [hw, div_pow, ← pow_mul, ← pow_mul]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hg.le hr 4)
  have h1 := contaminated_bound le_rfl d hv w (evenly fun o => single (b o) (v o))
    (Measure.dirac outlier) (null_evenly fun o => rho_single 1 le_rfl _ _)
    (by rw [integral_dirac' _ _ ((measurable_rho 1).pow_const 2).stronglyMeasurable, hw,
          div_mul_cancel₀ _ (by positivity)])
    (fun s i => dominated_energy (matched_dominates hbv (hd s i)))
  by_contra hc
  push Not at hc
  refine absurd h1 (not_le.mpr (exp_quarter ?_))
  calc (Fintype.card ι : ℝ) * ((w : ℝ) ^ 2 * 3)
      ≤ C * ((1 : ℕ) / ε ^ 2) * (ε ^ 4 / gam ^ 4 * 3) :=
        mul_le_mul hc (by linarith) (by positivity) (by positivity)
    _ = ε ^ 2 * (3 * C / gam ^ 4) := by field_simp; push_cast; ring
    _ ≤ gam ^ 4 / (12 * C) * (3 * C / gam ^ 4) :=
        mul_le_mul_of_nonneg_right hε2 (by positivity)
    _ = 1 / 4 := by field_simp; norm_num

end Retention
