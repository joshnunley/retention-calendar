import Retention.Graph

/-! Finite secants in place of differentiation of inverse maps. -/
noncomputable section
namespace Retention

lemma S_front (m : ℕ) (q : ℝ) : S (m+1) q = 1 + q * S m q := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [S_step (m+1)]
    conv_lhs => rw [ih]
    rw [S_step, pow_succ]
    ring

lemma S_mono {q r : ℝ} (hq : 0 ≤ q) (hle : q ≤ r) (m : ℕ) : S m q ≤ S m r :=
  Finset.sum_le_sum fun _ _ => pow_le_pow_left₀ hq hle _

lemma S_cross {q r : ℝ} (hq : 0 ≤ q) (hle : q ≤ r) {c m : ℕ} (hc : c ≤ m) :
    S c r * S m q ≤ S c q * S m r := by
  induction m, hc using Nat.le_induction with
  | base => exact le_of_eq (mul_comm _ _)
  | succ m hm ih =>
    rw [S_step, S_step, mul_add, mul_add]
    refine add_le_add ih ?_
    unfold S
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ((Finset.mem_range.mp hi).le.trans hm)
    rw [hk, pow_add, pow_add, ← mul_assoc, ← mul_assoc, mul_comm (r ^ i)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hle k)
      (mul_nonneg (pow_nonneg hq _) (pow_nonneg (hq.trans hle) _))

lemma S_diff_upper {q r : ℝ} (hq : 0 ≤ q) (hle : q ≤ r) (m : ℕ) :
    (1-r) * (S m r - S m q) ≤ (r-q) * S m q := by
  have hp := pow_le_pow_left₀ hq hle m
  linarith only [S_mul m r, S_mul m q, hp]

/-- Keep k terms in the expansion of the divided difference.
The correction is triangular because each power is at most one. -/
lemma S_diff_lower {q r : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (hle : q ≤ r)
    {k m : ℕ} (h : k ≤ m) :
    (r-q) * (k * S m q - (k : ℝ) * (k+1) / 2) ≤ S m r - S m q := by
  induction k generalizing m with
  | zero => simpa using sub_nonneg.mpr (S_mono hq hle m)
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hn : 0 ≤ S m q := Finset.sum_nonneg fun _ _ => pow_nonneg hq _
      have ha := mul_le_mul_of_nonneg_left (ih (m := m) (by omega)) hq
      have hb := mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (S_mono hq hle m))
      have hd : 0 ≤ (r-q) * (1-q) * (S m q + (k : ℝ) * (k+1) / 2) :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hu)) (by positivity)
      rw [S_front, S_front, Nat.cast_succ]
      linarith only [ha, hb, hd]

end Retention
