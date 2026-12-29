import Retention.Secants

/-! Each scheduled fit is normalized by its own terminal value. -/
noncomputable section
namespace Retention

lemma coordinate {a A x B δ : ℝ} (ha : 0 ≤ a) (haa : a ≤ A)
    (hp : 0 < A) (hb : 0 < B) (ha' : |x-a| ≤ δ) (he : |B-A| ≤ δ) :
    |x/B - a/A| ≤ 2*(δ/B) := by
  have h : |a/A| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg ha hp.le)]
    exact (div_le_one hp).mpr haa
  calc
    _ = |(x-a) + a/A * (A-B)| / B := by
      rw [← abs_of_pos hb, ← abs_div, abs_of_pos hb]
      congr 1
      field_simp
      ring
    _ ≤ (δ + δ) / B := by
      apply div_le_div_of_nonneg_right _ hb.le
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_sub_comm A]
      exact add_le_add ha' ((mul_le_of_le_one_left (abs_nonneg _) h).trans he)
    _ = _ := by ring

/-- At the last scale, the missing 3t triple repeats T. -/
lemma localFits.all {L i c : ℕ} {y : ℕ → ℝ} {δ : ℝ} (h : localFits L y δ)
    (hm : Matches L y) (hd : 0 ≤ δ) (hi : i < L) (hc : c = 2 ∨ c = 3) :
    ∃ f : Fit, closeOn y f (triple L i c) δ := by
  rcases hc with rfl | rfl
  · exact h _ ⟨i,hi,Or.inl rfl⟩
  rcases (triple_le hi (le_refl 3)).lt_or_eq with hlt|he
  · exact h _ ⟨i,hi,Or.inr ⟨hlt,rfl⟩⟩
  obtain ⟨f,ht,hT⟩ := hm i hi
  refine ⟨f, fun j hj => ?_⟩
  simp only [triple, he, Finset.mem_insert, Finset.mem_singleton, or_self] at hj
  rcases hj with rfl|rfl <;> simp [ht, hT, hd]

def normAt (L : ℕ) (y : ℕ → ℝ) (h : ℕ) : ℝ := y h / y (terminal L)

lemma Matches.graph {L i : ℕ} {y : ℕ → ℝ} (hm : Matches L y)
    (hb : 0 < y (terminal L)) (hi : i < L) (c : ℕ) :
    ∃ w, Point (ratio L i) c (normAt L y (day i)) w := by
  obtain ⟨f,ht,hT⟩ := hm i hi
  have a := f.point hi c hT hb
  rw [ht] at a
  exact ⟨_,a⟩

/-- The estimate labelled eq:approx in the paper, with c equal to 2 or 3. -/
theorem normalized_step {L i c : ℕ} {y : ℕ → ℝ} {δ : ℝ}
    (hm : Matches L y) (hs : localFits L y δ)
    (hd : 0 ≤ δ) (hb : δ < y (terminal L)) (hi : i < L) (hc : c = 2 ∨ c = 3) :
    ∃ w, Point (ratio L i) c (normAt L y (day i)) w ∧
      |normAt L y (c * day i) - w| ≤ 2*(1+(c:ℝ)) * (δ / y (terminal L)) := by
  have hB := hd.trans_lt hb
  obtain ⟨w,hw⟩ := hm.graph hB hi c
  obtain ⟨f,hf⟩ := hs.all hm hd hi hc
  have hT := hf (terminal L) (by simp [triple])
  have hF : 0 < f.val (terminal L) := by linarith [(abs_le.mp hT).2]
  have hnorm : ∀ j ∈ triple L i c, j ≤ terminal L →
      |normAt L y j - f.val j / f.val (terminal L)| ≤ 2*(δ / y (terminal L)) :=
    fun j hj hj' => coordinate (f.nonneg _) (f.mono hj') hF hB (hf j hj) hT
  have ht := hnorm (day i) (by simp [triple]) (day_lt hi).le
  have hct := hnorm (c * day i) (by simp [triple]) (triple_le hi (by omega))
  have hm' := ratio_ge L i
  have a := hw.lip (by omega) (by omega) (f.point hi c rfl hF)
  have b := a.trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg c))
  rw [abs_sub_comm w] at b
  refine ⟨w, hw, ?_⟩
  exact (abs_sub_le _ _ _).trans ((add_le_add hct b).trans (le_of_eq (by ring)))

end Retention
