import Retention.Calendar

/-! Graph of the normalized geometric-sum maps. No inverse is chosen. -/
noncomputable section
namespace Retention

def S (n : ℕ) (q : ℝ) : ℝ := ∑ j ∈ Finset.range n, q ^ j

lemma S_step (m : ℕ) (q : ℝ) : S (m+1) q = S m q + q ^ m := Finset.sum_range_succ _ _

@[simp] lemma S_zero (q : ℝ) : S 0 q = 0 := by simp [S]
@[simp] lemma S_one (q : ℝ) : S 1 q = 1 := by simp [S]
@[simp] lemma S_two (q : ℝ) : S 2 q = 1 + q := by rw [S_step, S_one, pow_one]

lemma S_mul (m : ℕ) (q : ℝ) : (1-q) * S m q = 1 - q ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [S_step, mul_add, ih, pow_succ]; ring

lemma S_bounds {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ S m q ∧ S m q ≤ m := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    rw [S_step, Nat.cast_succ]
    exact ⟨ih.1.trans (le_add_of_nonneg_right (pow_nonneg hq _)),
      add_le_add ih.2 (pow_le_one₀ hq hu)⟩

/-- A graph point is (1/S_m(q), S_c(q)/S_m(q)). -/
def Point (m c : ℕ) (x w : ℝ) : Prop :=
  ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ x * S m q = 1 ∧ w = x * S c q

lemma Fit.factor (f : Fit) (t c : ℕ) : f.val (c*t) = f.val t * S c (f.v ^ t) := by
  unfold Fit.val
  rw [Nat.mul_comm c t, pow_mul, mul_assoc, S_mul]

lemma Fit.point (f : Fit) {L i : ℕ} (hi : i < L) (c : ℕ) {B : ℝ}
    (hb : f.val (terminal L) = B) (hp : 0 < B) :
    Point (ratio L i) c (f.val (day i) / B) (f.val (c * day i) / B) := by
  refine ⟨f.v ^ day i, pow_nonneg f.v₀ _, pow_le_one₀ f.v₀ f.v₁, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, ← f.factor, terminal_mul hi, hb, div_self hp.ne']
  · rw [div_mul_eq_mul_div, ← f.factor]

lemma Point.domain {m c : ℕ} {x w : ℝ} (p : Point m c x w) (hm : 1 ≤ m) :
    1 / (m : ℝ) ≤ x ∧ x ≤ 1 := by
  obtain ⟨q, hq, hu, hx, _⟩ := p
  obtain ⟨hl, hh⟩ := S_bounds hq hu hm
  have hp : (0 : ℝ) < m := by positivity
  have hp' : 0 < S m q := by linarith
  have xx : x = 1 / S m q := (eq_div_iff hp'.ne').mpr hx
  rw [xx]
  exact ⟨one_div_le_one_div_of_le hp' hh, (div_le_iff₀ hp').mpr (by simpa)⟩

lemma Point.last {m : ℕ} {x w : ℝ} (p : Point m m x w) : w = 1 := by
  obtain ⟨_, _, _, a, b⟩ := p
  exact b.trans a

end Retention
