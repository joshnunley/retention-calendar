import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Retention.Secants

/-! Lemma 4.1 for the maps (4.1) themselves, with their derivatives. -/
noncomputable section
namespace Retention
open Set Filter Topology

/-- The derivative of S_m. -/
def slope (m : ℕ) (q : ℝ) : ℝ := ∑ j ∈ Finset.range m, (j : ℝ) * q ^ (j - 1)

lemma hasDerivAt_S (m : ℕ) (q : ℝ) : HasDerivAt (S m) (slope m q) q := by
  unfold S slope
  exact HasDerivAt.fun_sum fun j _ => hasDerivAt_pow j q

lemma slope_front (m : ℕ) (q : ℝ) : slope (m + 1) q = S m q + q * slope m q := by
  have h1 := hasDerivAt_S (m + 1) q
  have h2 : HasDerivAt (S (m + 1)) (S m q + q * slope m q) q := by
    have := ((hasDerivAt_id q).mul (hasDerivAt_S m q)).const_add 1
    refine (this.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    simpa using S_front m x
  exact h1.unique h2

/-- The infinitesimal form of the lower bound for divided differences. -/
lemma slope_lower {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) {k m : ℕ} (h : k ≤ m) :
    k * S m q - (k : ℝ) * (k + 1) / 2 ≤ slope m q := by
  induction k generalizing m with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, zero_div, sub_zero]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg j) (pow_nonneg hq _)
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hn : 0 ≤ S m q := Finset.sum_nonneg fun _ _ => pow_nonneg hq _
      have ha := mul_le_mul_of_nonneg_left (ih (m := m) (by omega)) hq
      have hd : 0 ≤ (1 - q) * (S m q + (k : ℝ) * (k + 1) / 2) :=
        mul_nonneg (sub_nonneg.mpr hu) (by positivity)
      rw [S_front, slope_front, Nat.cast_succ]
      linarith only [ha, hd]

lemma one_le_slope {q : ℝ} (hq : 0 ≤ q) {m : ℕ} (hm : 2 ≤ m) : 1 ≤ slope m q := by
  have := Finset.single_le_sum (f := fun j : ℕ => (j : ℝ) * q ^ (j - 1))
    (fun j _ => mul_nonneg (Nat.cast_nonneg j) (pow_nonneg hq _))
    (Finset.mem_range.mpr (by omega : 1 < m))
  simpa [slope] using this

/-- S'_m/S_m ≤ 1/(1-q). -/
lemma slope_upper {q : ℝ} (hq : 0 ≤ q) (m : ℕ) : (1 - q) * slope m q ≤ S m q := by
  have h1 : HasDerivAt (fun x => (1 - x) * S m x) (-1 * S m q + (1 - q) * slope m q) q :=
    ((hasDerivAt_id q).const_sub 1).mul (hasDerivAt_S m q)
  have h2 : HasDerivAt (fun x => (1 - x) * S m x) (-((m : ℝ) * q ^ (m - 1))) q :=
    ((hasDerivAt_pow m q).const_sub 1).congr_of_eventuallyEq
      (Eventually.of_forall fun x => S_mul m x)
  have := h1.unique h2
  have h3 : 0 ≤ (m : ℝ) * q ^ (m - 1) := by positivity
  linarith

/-- S_m increases at least as fast as q. -/
lemma S_gap {q r : ℝ} (hq : 0 ≤ q) (h : q ≤ r) {m : ℕ} (hm : 2 ≤ m) : r - q ≤ S m r - S m q := by
  unfold S
  rw [← Finset.sum_sub_distrib]
  have := Finset.single_le_sum (f := fun j : ℕ => r ^ j - q ^ j)
    (fun j _ => sub_nonneg.mpr (pow_le_pow_left₀ hq h j))
    (Finset.mem_range.mpr (by omega : 1 < m))
  simpa using this

lemma S_gap_abs {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) {m : ℕ} (hm : 2 ≤ m) :
    |r - q| ≤ |S m r - S m q| := by
  rcases le_total q r with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (S_gap hq h hm).trans (le_abs_self _)
  · rw [abs_sub_comm, abs_sub_comm (S m r), abs_of_nonneg (sub_nonneg.mpr h)]
    exact (S_gap hr h hm).trans (le_abs_self _)

/-- The parameter q in (4.1) as a function of z. Outside the domain the value is zero. -/
def factor (m : ℕ) (z : ℝ) : ℝ := by
  classical
  exact if h : ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ z * S m q = 1 then h.choose else 0

/-- The normalized map g_{m,c} of (4.1). -/
def normal (m c : ℕ) (z : ℝ) : ℝ := z * S c (factor m z)

section domain
variable {m c : ℕ} {z : ℝ}

lemma factor_spec (hm : 1 ≤ m) (hz : z ∈ Icc (1 / (m : ℝ)) 1) :
    0 ≤ factor m z ∧ factor m z ≤ 1 ∧ z * S m (factor m z) = 1 := by
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  have hz0 : 0 < z := lt_of_lt_of_le (by positivity) hz.1
  have hc : ContinuousOn (S m) (Icc 0 1) := fun q _ => (hasDerivAt_S m q).continuousAt.continuousWithinAt
  have h0 : S m 0 = 1 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [S_front]; simp
  have h1 : S m 1 = m := by simp [S]
  have hmem : 1 / z ∈ Icc (S m 0) (S m 1) := by
    rw [h0, h1, mem_Icc, le_div_iff₀ hz0, div_le_iff₀ hz0]
    have := (div_le_iff₀ hmr).mp hz.1
    exact ⟨by linarith [hz.2], by linarith⟩
  obtain ⟨q, hq, he⟩ := intermediate_value_Icc zero_le_one hc hmem
  have hex : ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ z * S m q = 1 :=
    ⟨q, hq.1, hq.2, by rw [he]; field_simp⟩
  unfold factor
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-- The map (4.1) takes the value S_c(q)/S_m(q) at z = 1/S_m(q), whatever the choice of q. -/
theorem normal_value (hm : 2 ≤ m) {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) :
    1 / S m q ∈ Icc (1 / (m : ℝ)) 1 ∧ normal m c (1 / S m q) = S c q / S m q := by
  have hS := S_bounds hq hu (by omega : 1 ≤ m)
  have hS0 : 0 < S m q := by linarith [hS.1]
  have hz : 1 / S m q ∈ Icc (1 / (m : ℝ)) 1 :=
    ⟨one_div_le_one_div_of_le hS0 hS.2, (div_le_one hS0).mpr hS.1⟩
  refine ⟨hz, ?_⟩
  obtain ⟨h0, _, h1⟩ := factor_spec (by omega) hz
  have h2 : S m (factor m (1 / S m q)) = S m q := by field_simp at h1; linarith
  have h3 := S_gap_abs (m := m) hq h0 hm
  rw [h2, sub_self, abs_zero] at h3
  have h4 : factor m (1 / S m q) = q := sub_eq_zero.mp (abs_nonpos_iff.mp h3)
  rw [normal, h4]; ring

lemma normal_point (hm : 1 ≤ m) (hz : z ∈ Icc (1 / (m : ℝ)) 1) : Point m c z (normal m c z) := by
  obtain ⟨h0, h1, h2⟩ := factor_spec hm hz
  exact ⟨_, h0, h1, h2, rfl⟩

lemma continuousOn_factor (hm : 2 ≤ m) : ContinuousOn (factor m) (Icc (1 / (m : ℝ)) 1) := by
  intro z hz
  have hmr : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hpos : ∀ w ∈ Icc (1 / (m : ℝ)) 1, 0 < w := fun w hw => lt_of_lt_of_le (by positivity) hw.1
  have hinv : Tendsto (fun w : ℝ => |w⁻¹ - z⁻¹|) (𝓝[Icc (1 / (m : ℝ)) 1] z) (𝓝 0) := by
    have h1 : Tendsto (fun w : ℝ => w⁻¹) (𝓝[Icc (1 / (m : ℝ)) 1] z) (𝓝 z⁻¹) :=
      (continuousAt_inv₀ (hpos z hz).ne').continuousWithinAt
    simpa using (h1.sub_const z⁻¹).abs
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hinv
  filter_upwards [self_mem_nhdsWithin] with w hw
  obtain ⟨a0, _, a2⟩ := factor_spec (by omega : 1 ≤ m) hw
  obtain ⟨b0, _, b2⟩ := factor_spec (by omega : 1 ≤ m) hz
  rw [Real.dist_eq, ← eq_inv_of_mul_eq_one_right a2, ← eq_inv_of_mul_eq_one_right b2]
  exact S_gap_abs b0 a0 hm

/-- The derivative found in the proof of Lemma 4.1, one-sided at the two endpoints. -/
theorem hasDerivWithinAt_normal (hm : 2 ≤ m) (hz : z ∈ Icc (1 / (m : ℝ)) 1) :
    HasDerivWithinAt (normal m c)
      (S c (factor m z) - S m (factor m z) * (slope c (factor m z) / slope m (factor m z)))
      (Icc (1 / (m : ℝ)) 1) z := by
  obtain ⟨h0, h1, h2⟩ := factor_spec (by omega : 1 ≤ m) hz
  set q := factor m z with hq
  have hS : 0 < S m q := by linarith [(S_bounds h0 h1 (by omega : 1 ≤ m)).1]
  have hs : 0 < slope m q := by linarith [one_le_slope h0 hm]
  have hf : HasDerivAt (fun x => (S m x)⁻¹) (-slope m q / S m q ^ 2) q :=
    (hasDerivAt_S m q).inv hS.ne'
  have hne : -slope m q / S m q ^ 2 ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr hs.ne') (pow_ne_zero 2 hS.ne')
  have hinv : HasDerivWithinAt (factor m) (-slope m q / S m q ^ 2)⁻¹ (Icc (1 / (m : ℝ)) 1) z := by
    refine HasFDerivWithinAt.of_local_left_inverse (g := factor m) (t := univ) ?_
      (hf.hasFDerivAt_equiv hne).hasFDerivWithinAt hz ?_
    · rw [nhdsWithin_univ]; exact continuousOn_factor hm z hz
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact (eq_inv_of_mul_eq_one_left (factor_spec (by omega : 1 ≤ m) hw).2.2).symm
  have hcomp : HasDerivWithinAt (S c ∘ factor m)
      (slope c q * (-slope m q / S m q ^ 2)⁻¹) (Icc (1 / (m : ℝ)) 1) z :=
    HasDerivAt.comp_hasDerivWithinAt z (hasDerivAt_S c q) hinv
  refine ((hasDerivWithinAt_id z _).mul hcomp).congr_deriv ?_
  have hz' : z = 1 / S m q := (eq_div_iff hS.ne').mpr h2
  have hqz : (S c ∘ factor m) z = S c q := rfl
  rw [hqz, id_eq, one_mul, hz']
  field_simp
  ring

end domain

/-- Lemma 4.1. For T/t = m ≥ 3 the maps g_{m,2} and g_{m,3} of (4.1) are nondecreasing and
c-Lipschitz on [1/m,1], they are differentiable there (one-sided at the endpoints), and g_{m,2}
satisfies (4.2), (4.3) and (4.4). -/
theorem slopes {m : ℕ} (hm : 3 ≤ m) :
    (∀ c : ℕ, c = 2 ∨ c = 3 → MonotoneOn (normal m c) (Icc (1 / (m : ℝ)) 1) ∧
      LipschitzOnWith c (normal m c) (Icc (1 / (m : ℝ)) 1) ∧
      DifferentiableOn ℝ (normal m c) (Icc (1 / (m : ℝ)) 1)) ∧
    ∀ z ∈ Icc (1 / (m : ℝ)) 1,
      (z ≤ 1 / 8 → 3 / 2 ≤ derivWithin (normal m 2) (Icc (1 / (m : ℝ)) 1) z) ∧
      (4 / 5 ≤ z → derivWithin (normal m 2) (Icc (1 / (m : ℝ)) 1) z ≤ 1 / 2) ∧
      1 - (1 - z) ^ 2 ≤ normal m 2 z := by
  have hmr : (3:ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨fun c hc => ⟨fun x hx y hy hxy => ?_, ?_, fun z hz =>
    (hasDerivWithinAt_normal (by omega) hz).differentiableWithinAt⟩, fun z hz => ?_⟩
  · obtain ⟨a0, a1, a2⟩ := factor_spec (by omega : 1 ≤ m) hx
    obtain ⟨b0, b1, b2⟩ := factor_spec (by omega : 1 ≤ m) hy
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
    have hle : factor m y ≤ factor m x := by
      by_contra hlt
      push Not at hlt
      have h1 := S_gap a0 hlt.le (by omega : 2 ≤ m)
      have h2 := (S_bounds a0 a1 (by omega : 1 ≤ m)).1
      nlinarith
    have hcr := S_cross b0 hle (by omega : c ≤ m)
    have h3 := mul_le_mul_of_nonneg_left hcr (mul_nonneg hx0.le (hx0.le.trans hxy))
    have e1 : x * y * (S c (factor m x) * S m (factor m y)) = normal m c x := by
      unfold normal; linear_combination x * S c (factor m x) * b2
    have e2 : x * y * (S c (factor m y) * S m (factor m x)) = normal m c y := by
      unfold normal; linear_combination y * S c (factor m y) * a2
    rwa [e1, e2] at h3
  · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_natCast]
    exact Point.lip (by omega) (by omega) (normal_point (by omega) hx) (normal_point (by omega) hy)
  · obtain ⟨h0, h1, h2⟩ := factor_spec (by omega : 1 ≤ m) hz
    have hu : UniqueDiffWithinAt ℝ (Icc (1 / (m : ℝ)) 1) z :=
      uniqueDiffOn_Icc (by rw [div_lt_one (by linarith)]; linarith) z hz
    have hrise := (Point.rise (by omega : 2 ≤ m) (normal_point (c := 2) (by omega) hz)).1
    rw [(hasDerivWithinAt_normal (by omega) hz).derivWithin hu]
    refine ⟨fun hl => ?_, fun hh => ?_, hrise⟩
    all_goals
      rw [normal, S_two] at hrise
      set q := factor m z
      have hS : 0 < S m q := by linarith [(S_bounds h0 h1 (by omega : 1 ≤ m)).1]
      have hs : 0 < slope m q := by linarith [one_le_slope h0 (by omega : 2 ≤ m)]
      have h22 : slope 2 q = 1 := by simp [slope, Finset.sum_range_succ]
      have hz0 : 0 < z := lt_of_lt_of_le (by positivity) hz.1
      rw [S_two, h22, mul_one_div]
    · have ql : 7 / 8 ≤ q := by by_contra! hc; nlinarith
      have hS8 : 8 ≤ S m q := by nlinarith
      have hm4 : 4 ≤ m := by
        have hh := (S_bounds h0 h1 (by omega : 1 ≤ m)).2
        have : (8:ℝ) ≤ m := hS8.trans hh
        exact_mod_cast (by linarith : (4:ℝ) ≤ m)
      have hl4 := slope_lower h0 h1 hm4
      push_cast at hl4
      have : S m q / slope m q ≤ 3 / 8 := by
        rw [div_le_iff₀ hs]; linarith
      linarith
    · have hS2 : 1 + q ≤ S m q := by
        rw [← S_two]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          fun i _ _ => pow_nonneg h0 i
      have hq4 : q ≤ 1 / 4 := by nlinarith
      have hup : 1 - q ≤ S m q / slope m q := by
        rw [le_div_iff₀ hs]; exact slope_upper h0 m
      linarith

end Retention
