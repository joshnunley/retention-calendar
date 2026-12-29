import Retention.Steps

/-! The two inductions use the actual changing ratio T/t at every date. -/
noncomputable section
namespace Retention

variable {L a : ℕ} {z s : ℕ → ℝ} {η : ℝ}

lemma Exact.growth (hs : Exact L s) (ha : 1/16 ≤ s (day a)) (d : ℕ) (hd : a+d ≤ L) :
    1 - s (day (a+d)) ≤ (15/16) ^ (2^d : ℕ) := by
  induction d with
  | zero => norm_num; linarith
  | succ d ih =>
    have ht : a+d < L := by omega
    have hm := ratio_ge L (a+d)
    have p := hs.step ht
    have h₁ := (p.rise (by omega)).1
    have h₂ := (p.domain (by omega)).2
    have hh := pow_le_pow_left₀ (sub_nonneg.mpr h₂) (ih ht.le) 2
    rw [pow_succ (2 : ℕ), pow_mul, ← Nat.add_assoc]
    linarith only [h₁,hh]

lemma Exact.six (hs : Exact L s) (ha : 1/16 ≤ s (day a)) {d : ℕ}
    (hd : a+d ≤ L) (hl : 6 ≤ d) : 49/50 ≤ s (day (a+d)) := by
  have h₁ : (2:ℕ)^6 ≤ 2^d := Nat.pow_le_pow_right (by decide) hl
  have h₂ := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 15/16) (by norm_num) h₁
  have h₃ : (15/16:ℝ)^((2:ℕ)^6) ≤ 1/50 := by norm_num
  linarith only [hs.growth ha d hd,h₂,h₃]

lemma Approx.early (hz : Approx L z η) (hs : Exact L s) (ha : a < L)
    (he : η < 1/10000) (hn : 0 ≤ η)
    (first : ∀ i < a, z (day i) < 1/16) (hit : z (day a) = s (day a))
    {i : ℕ} (hi : i ≤ a) : |z (day i) - s (day i)| ≤ 12*η := by
  induction hi using Nat.decreasingInduction with
  | self => rw [hit, sub_self, abs_zero]; positivity
  | of_succ i hi ih => exact hz.before hs (by omega) he (first i (by omega)) ih

lemma Approx.short (hz : Approx L z η) (hs : Exact L s) (hit : z (day a) = s (day a))
    (d : ℕ) (hd : a+d ≤ L) :
    |z (day (a+d)) - s (day (a+d))| ≤ 6*((2:ℝ)^d-1)*η := by
  induction d with
  | zero => simp [hit]
  | succ d ih =>
    have ht : a+d < L := by omega
    rw [← Nat.add_assoc, pow_succ]
    linarith only [hz.forward hs ht, ih ht.le]

lemma Approx.late (hz : Approx L z η) (hs : Exact L s)
    (he : η < 1/10000) (hn : 0 ≤ η)
    (hit : z (day a) = s (day a)) (ha : 1/16 ≤ s (day a))
    (d : ℕ) (hd : a+d ≤ L) : |z (day (a+d)) - s (day (a+d))| ≤ 378*η := by
  induction d with
  | zero => rw [Nat.add_zero, hit, sub_self, abs_zero]; positivity
  | succ d ih =>
    by_cases h : d+1 ≤ 6
    · have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
      exact (hz.short hs hit _ hd).trans
        (mul_le_mul_of_nonneg_right (by norm_num at hh; linarith) hn)
    · rw [← Nat.add_assoc]
      exact hz.after hs (by omega) hn he (hs.six ha (by omega) (by omega)) (ih (by omega))

theorem Approx.propagate (hz : Approx L z η) (hs : Exact L s) (ha : a < L)
    (he : η < 1/10000) (hn : 0 ≤ η)
    (first : ∀ i < a, z (day i) < 1/16) (hit : z (day a) = s (day a))
    (high : 1/16 ≤ z (day a)) :
    ∀ h, menu L h → |z h - s h| ≤ 1142*η := by
  have all : ∀ i ≤ L, |z (day i) - s (day i)| ≤ 378*η := by
    intro i hi
    rcases le_total i a with e|e
    · exact (hz.early hs ha he hn first hit e).trans (by linarith)
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le e
      exact hz.late hs he hn hit (hit ▸ high) d hi
  rintro _ ⟨i,hi,rfl|rfl|rfl⟩
  · exact (all i hi.le).trans (by linarith)
  · rw [← next_day]; exact (all _ hi).trans (by linarith)
  · exact hz.triple hs hi (all i hi.le)

end Retention
