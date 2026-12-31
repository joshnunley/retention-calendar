import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Powers by repeated squaring in integer arithmetic (Section 5.3). -/
namespace Retention

/-- With n/2^P in [0,1], the numerator over 2^P of an approximation to (n/2^P)^h. Every product is
rounded down to a multiple of 2^(-P). -/
def power (P n h : ℕ) : ℕ :=
  if h0 : h = 0 then 2 ^ P
  else
    let s := power P n (h / 2)
    let t := s * s / 2 ^ P
    if h % 2 = 1 then t * n / 2 ^ P else t
termination_by h
decreasing_by omega

/-- The number of products formed by `power`. -/
def products (h : ℕ) : ℕ :=
  if h0 : h = 0 then 0 else products (h / 2) + (1 + h % 2)
termination_by h
decreasing_by omega

lemma products_le {h : ℕ} (hh : 0 < h) : products h ≤ 2 * (Nat.log 2 h + 1) := by
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    rw [products]
    split_ifs with h0
    · omega
    · rcases (by omega : h = 1 ∨ 2 ≤ h) with rfl | h2
      · simp [products]
      · have h3 := ih (h / 2) (by omega) (by omega)
        have h4 := Nat.log_of_one_lt_of_le one_lt_two h2
        omega

private lemma round_down (P a b : ℕ) : ((a * b / 2 ^ P : ℕ) : ℝ) / 2 ^ P ≤ a / 2 ^ P * (b / 2 ^ P) ∧
    a / 2 ^ P * (b / 2 ^ P) - 1 / 2 ^ P ≤ ((a * b / 2 ^ P : ℕ) : ℝ) / 2 ^ P := by
  have hD : (0:ℝ) < 2 ^ P := by positivity
  have h1 : ((a * b / 2 ^ P : ℕ) : ℝ) ≤ (a * b) / 2 ^ P := by
    have := Nat.cast_div_le (α := ℝ) (m := a * b) (n := 2 ^ P)
    push_cast at this
    exact this
  have h2 : (a * b : ℝ) / 2 ^ P < ((a * b / 2 ^ P : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hD]
    have := Nat.lt_div_mul_add (a := a * b) (b := 2 ^ P) (by positivity)
    have h3 : a * b < (a * b / 2 ^ P + 1) * 2 ^ P := by rw [add_mul, one_mul]; exact this
    exact_mod_cast h3
  have e : (a : ℝ) / 2 ^ P * (b / 2 ^ P) = (a * b) / 2 ^ P / 2 ^ P := by field_simp
  rw [e, ← sub_div]
  exact ⟨div_le_div_of_nonneg_right h1 hD.le,
    div_le_div_of_nonneg_right (by linarith) hD.le⟩

/-- The accumulated rounding error after h factors is below h/2^P. -/
lemma power_error {P n : ℕ} (hn : n ≤ 2 ^ P) (h : ℕ) :
    (power P n h : ℝ) / 2 ^ P ≤ (n / 2 ^ P : ℝ) ^ h ∧
      (n / 2 ^ P : ℝ) ^ h - h / 2 ^ P ≤ (power P n h : ℝ) / 2 ^ P ∧
      (1 ≤ h → (n / 2 ^ P : ℝ) ^ h - (h - 1) / 2 ^ P ≤ (power P n h : ℝ) / 2 ^ P) := by
  have hD : (0:ℝ) < 2 ^ P := by positivity
  set x := (n / 2 ^ P : ℝ) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := (div_le_one hD).mpr (by exact_mod_cast hn)
  have hu : (0:ℝ) < 1 / 2 ^ P := by positivity
  suffices H : (power P n h : ℝ) / 2 ^ P ≤ x ^ h ∧
      (1 ≤ h → x ^ h - (h - 1) / 2 ^ P ≤ (power P n h : ℝ) / 2 ^ P) by
    refine ⟨H.1, ?_, H.2⟩
    rcases Nat.eq_zero_or_pos h with rfl | hp
    · rw [power]; simp
    · have h1 := H.2 hp
      have : ((h:ℝ) - 1) / 2 ^ P = h / 2 ^ P - 1 / 2 ^ P := by ring
      linarith
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    rw [power]
    split_ifs with h0 h1
    · subst h0
      refine ⟨by simp, fun h => by omega⟩
    · -- odd exponent
      obtain ⟨k, rfl⟩ : ∃ k, h = 2 * k + 1 := ⟨h / 2, by omega⟩
      have hk : (2 * k + 1) / 2 = k := by omega
      obtain ⟨i1, i2⟩ := ih k (by omega)
      rw [hk]
      set s := power P n k
      obtain ⟨a1, a2⟩ := round_down P s s
      obtain ⟨b1, b2⟩ := round_down P (s * s / 2 ^ P) n
      rw [← hx] at b1 b2
      have hs0 : 0 ≤ (s:ℝ) / 2 ^ P := by positivity
      have hp0 : 0 ≤ x ^ k := pow_nonneg hx0 k
      have hp1 : x ^ k ≤ 1 := pow_le_one₀ hx0 hx1
      have e : x ^ (2 * k + 1) = x ^ k * x ^ k * x := by ring
      have hsq := mul_le_mul i1 i1 hs0 hp0
      constructor
      · rw [e]
        exact b1.trans (mul_le_mul_of_nonneg_right (a1.trans hsq) hx0)
      · intro _
        rw [e]
        rcases Nat.eq_zero_or_pos k with rfl | hkp
        · have hs1 : (s:ℝ) / 2 ^ P = 1 := by
            have : s = 2 ^ P := by simp [s, power]
            rw [this]; push_cast; field_simp
          have ht : ((s * s / 2 ^ P : ℕ) : ℝ) / 2 ^ P = 1 := by
            have : s = 2 ^ P := by simp [s, power]
            rw [this, Nat.mul_div_cancel _ (by positivity)]; push_cast; field_simp
          have hr : (s * s / 2 ^ P) * n / 2 ^ P = n := by
            have : s = 2 ^ P := by simp [s, power]
            rw [this, Nat.mul_div_cancel _ (by positivity), Nat.mul_div_cancel_left _ (by positivity)]
          rw [hr]
          simp [hx]
        · have h3 := i2 hkp
          have h4 : x ^ k * x ^ k - 2 * ((k - 1) / 2 ^ P) ≤ (s:ℝ) / 2 ^ P * (s / 2 ^ P) := by
            nlinarith [sq_nonneg (x ^ k - (s:ℝ) / 2 ^ P)]
          have h5 : x ^ k * x ^ k - (2 * k - 1) / 2 ^ P ≤ ((s * s / 2 ^ P : ℕ) : ℝ) / 2 ^ P := by
            have : (2 * (k:ℝ) - 1) / 2 ^ P = 2 * ((k - 1) / 2 ^ P) + 1 / 2 ^ P := by ring
            linarith
          have hkr : (1:ℝ) ≤ k := by exact_mod_cast hkp
          have h6 : 0 ≤ (2 * (k:ℝ) - 1) / 2 ^ P := div_nonneg (by linarith) hD.le
          have h7 := mul_le_mul_of_nonneg_right h5 hx0
          have h8 := mul_le_mul_of_nonneg_left hx1 h6
          have h9 : (((2 * k + 1 : ℕ) : ℝ) - 1) / 2 ^ P = (2 * k - 1) / 2 ^ P + 1 / 2 ^ P := by
            push_cast; ring
          rw [h9]
          linarith
    · -- even exponent
      obtain ⟨k, rfl⟩ : ∃ k, h = 2 * k := ⟨h / 2, by omega⟩
      have hk : 2 * k / 2 = k := by omega
      obtain ⟨i1, i2⟩ := ih k (by omega)
      rw [hk]
      set s := power P n k
      obtain ⟨a1, a2⟩ := round_down P s s
      have hs0 : 0 ≤ (s:ℝ) / 2 ^ P := by positivity
      have hp0 : 0 ≤ x ^ k := pow_nonneg hx0 k
      have hp1 : x ^ k ≤ 1 := pow_le_one₀ hx0 hx1
      have e : x ^ (2 * k) = x ^ k * x ^ k := by ring
      rw [e]
      refine ⟨a1.trans (mul_le_mul i1 i1 hs0 hp0), fun _ => ?_⟩
      have h3 := i2 (by omega)
      have h4 : x ^ k * x ^ k - 2 * ((k - 1) / 2 ^ P) ≤ (s:ℝ) / 2 ^ P * (s / 2 ^ P) := by
        nlinarith [sq_nonneg (x ^ k - (s:ℝ) / 2 ^ P)]
      have h5 : (((2 * k : ℕ) : ℝ) - 1) / 2 ^ P = 2 * ((k - 1) / 2 ^ P) + 1 / 2 ^ P := by
        push_cast; ring
      rw [h5]
      linarith

lemma power_le {P n : ℕ} (hn : n ≤ 2 ^ P) (h : ℕ) : power P n h ≤ 2 ^ P := by
  have hD : (0:ℝ) < 2 ^ P := by positivity
  have h1 := (power_error hn h).1
  have h2 : (n / 2 ^ P : ℝ) ^ h ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one hD).mpr (by exact_mod_cast hn))
  have h3 := (div_le_one hD).mp (h1.trans h2)
  exact_mod_cast h3

end Retention
