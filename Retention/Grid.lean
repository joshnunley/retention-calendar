import Retention.CalendarLoss
import Retention.Losses
import Retention.Squaring

/-! The finite grid of Section 5.2. Every fitted curve has a grid curve within 2ζ on the menu. -/
namespace Retention
open Set

/-- The numerators over 2^P of the grid for w = 1-v. The grid has zero and, for every r < H, the
2^β equal parts of [2^(-r-1),2^(-r)] with both endpoints. -/
def scales (β H P : ℕ) : Finset ℕ := insert 0 ((Finset.range H ×ˢ Finset.range (2 ^ β + 1)).image
  fun x => (2 ^ β + x.2) * 2 ^ (P - (β + x.1 + 1)))

/-- The grid for (b,w), with b in multiples of ζ = 2^(-β). -/
def candidates (β H P : ℕ) : Finset (ℕ × ℕ) := Finset.range (2 ^ β + 1) ×ˢ scales β H P

lemma candidates_card (β H P : ℕ) :
    (candidates β H P).card ≤ (2 ^ β + 1) * (H * (2 ^ β + 1) + 1) := by
  rw [candidates, Finset.card_product, Finset.card_range]
  refine Nat.mul_le_mul_left _ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_))
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_range, Finset.card_range]

lemma candidates_nonempty (β H P : ℕ) : (candidates β H P).Nonempty :=
  ⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by positivity),
    Finset.mem_insert_self _ _⟩⟩

lemma candidates_fst {β H P : ℕ} {c : ℕ × ℕ} (hc : c ∈ candidates β H P) : c.1 ≤ 2 ^ β :=
  Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hc).1)

lemma scales_le {β H P w : ℕ} (hP : β + H ≤ P) (hw : w ∈ scales β H P) : w ≤ 2 ^ P := by
  rcases Finset.mem_insert.mp hw with rfl | hw
  · positivity
  · obtain ⟨⟨r, j⟩, hx, rfl⟩ := Finset.mem_image.mp hw
    have hr := Finset.mem_range.mp (Finset.mem_product.mp hx).1
    have hj := Finset.mem_range.mp (Finset.mem_product.mp hx).2
    dsimp only at hr hj ⊢
    calc _ ≤ 2 ^ (β + 1) * 2 ^ (P - (β + r + 1)) := by
          refine Nat.mul_le_mul_right _ ?_
          rw [pow_succ]; omega
      _ = 2 ^ (β + 1 + (P - (β + r + 1))) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The derivative bound on a band, as a finite difference uniform in h. -/
lemma band_change {x z : ℝ} (hx : 0 ≤ x) (h : x ≤ z) (hz : z ≤ 1) (n : ℕ) :
    x * ((1 - x) ^ n - (1 - z) ^ n) ≤ z - x := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have h1 := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 - x)
    have h2 : (1 - z) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hx (sub_nonneg.mpr h))
    calc _ = (1 - x) * (x * ((1 - x) ^ n - (1 - z) ^ n)) + x * (z - x) * (1 - z) ^ n := by ring
      _ ≤ (1 - x) * (z - x) + x * (z - x) * 1 := add_le_add h1 h3
      _ = _ := by ring

/-- Every w has a grid point that changes v^h by at most ζ at all delays up to T. -/
lemma scale_near {β H P T : ℕ} (hT : T * 2 ^ β ≤ 2 ^ H) (hP : β + H ≤ P) {w : ℝ} (h0 : 0 ≤ w)
    (h1 : w ≤ 1) : ∃ W ∈ scales β H P, ∀ h ≤ T,
      |(1 - w) ^ h - (1 - (W : ℝ) / 2 ^ P) ^ h| ≤ 1 / 2 ^ β := by
  have hm : (0:ℝ) < 2 ^ β := by positivity
  rcases le_or_gt w (1 / 2 ^ H) with hs | hs
  · refine ⟨0, Finset.mem_insert_self _ _, fun h hh => ?_⟩
    have h2 : (1 - w) ^ h ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have h3 := one_add_mul_le_pow (a := -w) (by linarith) h
    have h4 : (h:ℝ) * w ≤ 1 / 2 ^ β := by
      have hhT : (h:ℝ) ≤ T := by exact_mod_cast hh
      have hTr : (T:ℝ) * 2 ^ β ≤ 2 ^ H := by exact_mod_cast hT
      calc (h:ℝ) * w ≤ T * (1 / 2 ^ H) := mul_le_mul hhT hs h0 (by positivity)
        _ ≤ 1 / 2 ^ β := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) hm]; linarith
    have h5 : (1 - w) ^ h = (1 + -w) ^ h := by ring
    simp only [Nat.cast_zero, zero_div, sub_zero, one_pow]
    rw [abs_le]
    constructor <;> linarith
  · have hw0 : 0 < w := lt_of_le_of_lt (by positivity) hs
    obtain ⟨r, hr1, hr2⟩ := exists_nat_pow_near_of_lt_one hw0 h1 (by norm_num : (0:ℝ) < 1 / 2)
      (by norm_num)
    rw [one_div_pow] at hr1 hr2
    have hrH : r < H := by
      by_contra hc
      push Not at hc
      have : (1:ℝ) / 2 ^ r ≤ 1 / 2 ^ H :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hc)
      linarith
    set lo := (1:ℝ) / 2 ^ (r + 1) with hlo
    have hl0 : 0 < lo := by positivity
    have hl2 : (1:ℝ) / 2 ^ r = 2 * lo := by rw [hlo, pow_succ]; field_simp
    set j := ⌊(w / lo - 1) * 2 ^ β⌋₊ with hj
    have hq0 : 0 ≤ w / lo - 1 := by
      rw [sub_nonneg, le_div_iff₀ hl0]; linarith
    have hq1 : w / lo - 1 ≤ 1 := by
      rw [sub_le_iff_le_add, div_le_iff₀ hl0]; linarith
    have hj1 : (j:ℝ) ≤ (w / lo - 1) * 2 ^ β := Nat.floor_le (by positivity)
    have hj2 : (w / lo - 1) * 2 ^ β < j + 1 := Nat.lt_floor_add_one _
    have hjm : j ≤ 2 ^ β := by
      have : (j:ℝ) ≤ 2 ^ β := by nlinarith
      exact_mod_cast this
    have hval : (((2 ^ β + j) * 2 ^ (P - (β + r + 1)) : ℕ) : ℝ) / 2 ^ P = lo * (1 + j / 2 ^ β) := by
      have hp : (2:ℝ) ^ P = 2 ^ β * 2 ^ (r + 1) * 2 ^ (P - (β + r + 1)) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      push_cast
      rw [hp, hlo]; field_simp
    refine ⟨(2 ^ β + j) * 2 ^ (P - (β + r + 1)), Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨(r, j), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hrH, Finset.mem_range.mpr (by omega)⟩,
        rfl⟩), fun h _ => ?_⟩
    rw [hval]
    set x := lo * (1 + j / 2 ^ β) with hx
    have hxl : lo ≤ x := by
      rw [hx]; nlinarith [div_nonneg (Nat.cast_nonneg (α := ℝ) j) hm.le]
    have hj3 : (j:ℝ) / 2 ^ β ≤ w / lo - 1 := (div_le_iff₀ hm).mpr hj1
    have hj4 : w / lo - 1 ≤ j / 2 ^ β + 1 / 2 ^ β := by
      rw [← add_div, le_div_iff₀ hm]; exact hj2.le
    have hwl : w = lo * (1 + (w / lo - 1)) := by field_simp; ring
    have hxw : x ≤ w := by
      calc x ≤ lo * (1 + (w / lo - 1)) := mul_le_mul_of_nonneg_left (by linarith) hl0.le
        _ = w := hwl.symm
    have hgap : w - x ≤ lo * (1 / 2 ^ β) := by
      calc w - x = lo * (1 + (w / lo - 1)) - x := by rw [← hwl]
        _ = lo * ((w / lo - 1) - j / 2 ^ β) := by rw [hx]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hl0.le
    have hb := band_change (hl0.le.trans hxl) hxw h1 h
    have hd : 0 ≤ (1 - x) ^ h - (1 - w) ^ h :=
      sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) (by linarith) h)
    rw [abs_sub_comm, abs_of_nonneg hd]
    have h6 : lo * ((1 - x) ^ h - (1 - w) ^ h) ≤ lo * (1 / 2 ^ β) :=
      (mul_le_mul_of_nonneg_right hxl hd).trans (hb.trans hgap)
    exact le_of_mul_le_mul_left h6 hl0

/-- The value at delay h of a grid curve, with the power computed in integer arithmetic. -/
noncomputable def gridValue (β P : ℕ) (c : ℕ × ℕ) (h : ℕ) : ℝ :=
  c.1 / 2 ^ β * (1 - (power P (2 ^ P - c.2) h : ℝ) / 2 ^ P)

/-- The curve of a grid point. -/
noncomputable def gridFit (β P : ℕ) (c : ℕ × ℕ) (h1 : c.1 ≤ 2 ^ β) (h2 : c.2 ≤ 2 ^ P) : Fit where
  b := c.1 / 2 ^ β
  v := 1 - c.2 / 2 ^ P
  b₀ := by positivity
  b₁ := (div_le_one (by positivity)).mpr (by exact_mod_cast h1)
  v₀ := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by exact_mod_cast h2))
  v₁ := by linarith [show (0:ℝ) ≤ (c.2:ℝ) / 2 ^ P by positivity]

section error
variable {β H P T : ℕ} (hT : T * 2 ^ β ≤ 2 ^ H) (hP : β + H ≤ P)
include hT hP

/-- The computed values are within ζ of the grid curve. -/
lemma gridValue_error {c : ℕ × ℕ} (h1 : c.1 ≤ 2 ^ β) (h2 : c.2 ≤ 2 ^ P) {h : ℕ} (hh : h ≤ T) :
    |gridValue β P c h - (gridFit β P c h1 h2).val h| ≤ 1 / 2 ^ β := by
  have hm : (0:ℝ) < 2 ^ β := by positivity
  have hD : (0:ℝ) < 2 ^ P := by positivity
  have hv : ((2 ^ P - c.2 : ℕ) : ℝ) / 2 ^ P = 1 - c.2 / 2 ^ P := by
    rw [Nat.cast_sub h2]; push_cast; field_simp
  obtain ⟨e1, e2, _⟩ := power_error (n := 2 ^ P - c.2) (Nat.sub_le _ _) h
  rw [hv] at e1 e2
  have hb0 : 0 ≤ (c.1:ℝ) / 2 ^ β := by positivity
  have hb1 : (c.1:ℝ) / 2 ^ β ≤ 1 := (div_le_one hm).mpr (by exact_mod_cast h1)
  have h3 : (h:ℝ) / 2 ^ P ≤ 1 / 2 ^ β := by
    have h4 : h * 2 ^ β ≤ 2 ^ P := (Nat.mul_le_mul_right _ hh).trans (hT.trans
      (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [div_le_div_iff₀ hD hm, one_mul]; exact_mod_cast h4
  have e : gridValue β P c h - (gridFit β P c h1 h2).val h = (c.1:ℝ) / 2 ^ β *
      ((1 - (c.2:ℝ) / 2 ^ P) ^ h - (power P (2 ^ P - c.2) h : ℝ) / 2 ^ P) := by
    simp only [gridValue, gridFit, Fit.val]; ring
  rw [e, abs_mul, abs_of_nonneg hb0, abs_of_nonneg (by linarith)]
  calc _ ≤ 1 * ((h:ℝ) / 2 ^ P) := mul_le_mul hb1 (by linarith) (by linarith) zero_le_one
    _ ≤ _ := by linarith

/-- Every fitted curve has a computed grid curve within 3ζ on the menu. -/
lemma grid_near (f : Fit) : ∃ c ∈ candidates β H P, ∀ h ≤ T,
    |f.val h - gridValue β P c h| ≤ 3 * (1 / 2 ^ β) := by
  have hm : (0:ℝ) < 2 ^ β := by positivity
  obtain ⟨W, hW, hw⟩ := scale_near hT hP (w := 1 - f.v) (by linarith [f.v₁]) (by linarith [f.v₀])
  set i := ⌊f.b * 2 ^ β⌋₊
  have hi1 : (i:ℝ) ≤ f.b * 2 ^ β := Nat.floor_le (mul_nonneg f.b₀ hm.le)
  have hi2 : f.b * 2 ^ β < i + 1 := Nat.lt_floor_add_one _
  have him : i ≤ 2 ^ β := by
    have : (i:ℝ) ≤ 2 ^ β := hi1.trans (mul_le_of_le_one_left hm.le f.b₁)
    exact_mod_cast this
  have hWP := scales_le hP hW
  refine ⟨(i, W), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hW⟩, fun h hh => ?_⟩
  have h1 := gridValue_error hT hP (c := (i, W)) him hWP hh
  have h2 := hw h hh
  rw [sub_sub_cancel] at h2
  have hb0 : 0 ≤ (i:ℝ) / 2 ^ β := by positivity
  have hb1 : (i:ℝ) / 2 ^ β ≤ 1 := (div_le_one hm).mpr (by exact_mod_cast him)
  have hb2 : |f.b - i / 2 ^ β| ≤ 1 / 2 ^ β := by
    have h3 : (i:ℝ) / 2 ^ β ≤ f.b := (div_le_iff₀ hm).mpr hi1
    have h4 : f.b ≤ i / 2 ^ β + 1 / 2 ^ β := by rw [← add_div, le_div_iff₀ hm]; exact hi2.le
    rw [abs_of_nonneg (by linarith)]; linarith
  have hp : |1 - f.v ^ h| ≤ 1 := by
    have h5 := pow_nonneg f.v₀ h
    have h6 := pow_le_one₀ (n := h) f.v₀ f.v₁
    rw [abs_of_nonneg (by linarith)]; linarith
  have h7 : |f.val h - (gridFit β P (i, W) him hWP).val h| ≤ 2 * (1 / 2 ^ β) := by
    have e : f.val h - (gridFit β P (i, W) him hWP).val h = (f.b - i / 2 ^ β) * (1 - f.v ^ h) -
        i / 2 ^ β * (f.v ^ h - (1 - (W:ℝ) / 2 ^ P) ^ h) := by
      simp only [gridFit, Fit.val]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hb0]
    have h8 := mul_le_mul hb2 hp (abs_nonneg _) (by positivity)
    have h9 := mul_le_mul hb1 h2 (abs_nonneg _) zero_le_one
    linarith
  calc _ = |(f.val h - (gridFit β P (i, W) him hWP).val h) -
          (gridValue β P (i, W) h - (gridFit β P (i, W) him hWP).val h)| := by congr 1; ring
    _ ≤ _ := (abs_sub _ _).trans (by linarith)

end error
end Retention
