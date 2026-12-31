import Retention.FiniteTest

/-! The sizes of the integers in the rule `accepts`. -/
namespace Retention

private lemma width_aux {R β D a k c p q W : ℕ}
    (hW : W = 2 * D + β + a + (Nat.log 2 R + 1) + 17) (p1 : p ≤ 2 ^ D) (p2 : q ≤ 2 ^ D)
    (h1 : c ≤ 2 ^ β) (hk : k ≤ R) : p * q < 2 ^ W ∧
      40000 * 2 ^ a * |(k : ℤ) * 2 ^ (β + D) - R * c * (2 ^ D - p)| < 2 ^ W ∧
      R * 2 ^ (β + D) < 2 ^ W := by
  have hR : R < 2 ^ (Nat.log 2 R + 1) := Nat.lt_pow_succ_log_self one_lt_two R
  have h4 : 40000 ≤ 2 ^ 16 := by norm_num
  have hlast : R * 2 ^ (β + D) * (40000 * 2 ^ a) < 2 ^ W := by
    calc _ < 2 ^ (Nat.log 2 R + 1) * 2 ^ (β + D) * (2 ^ 16 * 2 ^ a) :=
          Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hR (by positivity))
            (Nat.mul_le_mul_right _ h4) (by positivity)
      _ = 2 ^ (Nat.log 2 R + 1 + (β + D) + (16 + a)) := by rw [← pow_add, ← pow_add, ← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)
  refine ⟨?_, ?_, (Nat.le_mul_of_pos_right _ (by positivity)).trans_lt hlast⟩
  · calc _ ≤ 2 ^ D * 2 ^ D := Nat.mul_le_mul p1 p2
      _ = 2 ^ (D + D) := (pow_add _ _ _).symm
      _ < _ := Nat.pow_lt_pow_right one_lt_two (by omega)
  · have hx0 : (0:ℤ) ≤ (k : ℤ) * 2 ^ (β + D) := by positivity
    have hx1 : (k : ℤ) * 2 ^ (β + D) ≤ R * 2 ^ (β + D) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
    have hp0 : (0:ℤ) ≤ 2 ^ D - p := sub_nonneg.mpr (by exact_mod_cast p1)
    have hy0 : (0:ℤ) ≤ R * c * (2 ^ D - p) := mul_nonneg (by positivity) hp0
    have hy1 : (R : ℤ) * c * (2 ^ D - p) ≤ R * 2 ^ (β + D) := by
      rw [pow_add, ← mul_assoc]
      refine mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast h1) (by positivity)) ?_ hp0
        (by positivity)
      linarith [show (0:ℤ) ≤ p by positivity]
    have hab : |(k : ℤ) * 2 ^ (β + D) - R * c * (2 ^ D - p)| ≤ R * 2 ^ (β + D) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    calc _ ≤ 40000 * 2 ^ a * ((R : ℤ) * 2 ^ (β + D)) :=
          mul_le_mul_of_nonneg_left hab (by positivity)
      _ = ((R * 2 ^ (β + D) * (40000 * 2 ^ a) : ℕ) : ℤ) := by push_cast; ring
      _ < _ := by exact_mod_cast hlast

/-- The integers in the rule have at most `width` digits. The first statement concerns the
unrounded products in `power`, the second both sides of the comparison in `accepts`. -/
lemma width_spec {L a : ℕ} {c : ℕ × ℕ}
    (hc : c ∈ candidates (mesh a) (bands L a) (digits L a)) {k : ℕ} (hk : k ≤ answersEach L a)
    (h g : ℕ) :
    power (digits L a) (2 ^ digits L a - c.2) h * power (digits L a) (2 ^ digits L a - c.2) g <
      2 ^ width L a ∧
    40000 * 2 ^ a * |(k : ℤ) * 2 ^ (mesh a + digits L a) - answersEach L a * c.1 *
      (2 ^ digits L a - power (digits L a) (2 ^ digits L a - c.2) h)| < 2 ^ width L a ∧
    answersEach L a * 2 ^ (mesh a + digits L a) < 2 ^ width L a := by
  have hW : width L a = 2 * digits L a + mesh a + a + (Nat.log 2 (answersEach L a) + 1) + 17 := by
    rw [width]
  have h1 := candidates_fst hc
  have p1 := power_le (P := digits L a) (n := 2 ^ digits L a - c.2) (Nat.sub_le _ _) h
  have p2 := power_le (P := digits L a) (n := 2 ^ digits L a - c.2) (Nat.sub_le _ _) g
  generalize power (digits L a) (2 ^ digits L a - c.2) h = p at p1 ⊢
  generalize power (digits L a) (2 ^ digits L a - c.2) g = q at p2 ⊢
  generalize width L a = W at hW ⊢
  generalize answersEach L a = R at hk hW ⊢
  generalize digits L a = D at p1 p2 hW ⊢
  generalize mesh a = β at h1 hW ⊢
  exact width_aux hW p1 p2 h1 hk

end Retention
