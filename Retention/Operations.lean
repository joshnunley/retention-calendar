import Retention.FiniteTest

/-! The operation counts of Section 5.3, and Theorem 1.1 for the finite test. -/
noncomputable section
namespace Retention
open Set MeasureTheory

section bounds
variable {L a : ℕ} {ε : ℝ} (hL : 1 ≤ L) (h0 : 0 < ε) (h1 : ε ≤ 1 / 4) (ha : ε / 2 < 1 / 2 ^ a)
include hL h0 h1

lemma scale_facts : 4 ≤ (L : ℝ) / ε ∧ (L : ℝ) ≤ L / ε / 4 ∧ 1 / ε ≤ L / ε := by
  have hLr : (1:ℝ) ≤ L := by exact_mod_cast hL
  refine ⟨?_, ?_, div_le_div_of_nonneg_right hLr h0.le⟩
  · rw [le_div_iff₀ h0]; linarith
  · rw [le_div_iff₀ (by norm_num), le_div_iff₀ h0]; nlinarith

include ha

lemma size_a : (2:ℝ) ^ a ≤ 2 * (L / ε) ∧ (a : ℝ) ≤ 2 * (L / ε) := by
  obtain ⟨_, _, f3⟩ := scale_facts hL h0 h1
  have h2 : (2:ℝ) ^ a ≤ 2 * (1 / ε) := by
    rw [lt_div_iff₀ (by positivity)] at ha
    rw [mul_one_div, le_div_iff₀ h0]; linarith
  have h3 : (a : ℝ) ≤ 2 ^ a := by exact_mod_cast Nat.lt_two_pow_self.le
  constructor <;> linarith

lemma size_digits : (mesh a : ℝ) ≤ 7 * (L / ε) ∧ (bands L a : ℝ) ≤ 8 * (L / ε) ∧
    (digits L a : ℝ) ≤ 16 * (L / ε) := by
  obtain ⟨f1, f2, _⟩ := scale_facts hL h0 h1
  obtain ⟨_, g2⟩ := size_a hL h0 h1 ha
  have h2 : (mesh a : ℝ) ≤ 7 * (L / ε) := by rw [mesh]; push_cast; linarith
  have h3 : (bands L a : ℝ) ≤ 8 * (L / ε) := by rw [bands]; push_cast; linarith
  refine ⟨h2, h3, ?_⟩
  rw [digits]; push_cast; linarith

lemma size_answers : (answersEach L a : ℝ) ≤ 15000000000000 * (Real.log (2 * L / ε) / ε ^ 2) ∧
    (answersEach L a : ℝ) ≤ 30000000000000 * (L / ε) ^ 3 := by
  have h2 := repeats_cost hL (by positivity : 0 < 2 ^ mesh a) h0 h1 ha (mesh_mem a).1
  rw [answersEach_eq] at h2
  refine ⟨h2, h2.trans ?_⟩
  obtain ⟨f1, _, f3⟩ := scale_facts hL h0 h1
  set X := (L : ℝ) / ε
  have h3 : Real.log (2 * L / ε) ≤ 2 * X := by
    rw [mul_div_assoc]
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 2 * X)]
  have h4 : 1 / ε ^ 2 ≤ X ^ 2 := by
    rw [← one_div_pow]; exact pow_le_pow_left₀ (by positivity) f3 2
  calc _ = 15000000000000 * (Real.log (2 * L / ε) * (1 / ε ^ 2)) := by ring
    _ ≤ 15000000000000 * (2 * X * X ^ 2) := mul_le_mul_of_nonneg_left
        (mul_le_mul h3 h4 (by positivity) (by linarith)) (by norm_num)
    _ = _ := by ring

lemma size_people : (((2 * L - 1) * groupSize a : ℕ) : ℝ) ≤ 34 * (L / ε ^ 2) ∧
    (((2 * L - 1) * groupSize a : ℕ) : ℝ) ≤ 34 * (L / ε) ^ 2 := by
  have h2 := people_cost (e := 1 / 2 ^ a) hL h0 h1 ha
  rw [people, groupSize_eq] at h2
  refine ⟨h2, h2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
  obtain ⟨f1, _, f3⟩ := scale_facts hL h0 h1
  calc (L : ℝ) / ε ^ 2 = L / ε * (1 / ε) := by field_simp
    _ ≤ L / ε * (L / ε) := mul_le_mul_of_nonneg_left f3 (by linarith)
    _ = _ := by ring

lemma size_candidates : ((candidates (mesh a) (bands L a) (digits L a)).card : ℝ) ≤
    40000000000000 * (L / ε) ^ 3 := by
  obtain ⟨f1, _, _⟩ := scale_facts hL h0 h1
  obtain ⟨g1, _⟩ := size_a hL h0 h1 ha
  obtain ⟨_, h3, _⟩ := size_digits hL h0 h1 ha
  have h2 : (2:ℝ) ^ mesh a + 1 ≤ 1048577 * (L / ε) := by
    rw [mesh, pow_add]; linarith
  have h4 : ((candidates (mesh a) (bands L a) (digits L a)).card : ℝ) ≤
      (2 ^ mesh a + 1) * (bands L a * (2 ^ mesh a + 1) + 1) := by
    exact_mod_cast candidates_card (mesh a) (bands L a) (digits L a)
  set X := (L : ℝ) / ε
  set M := (2:ℝ) ^ mesh a + 1
  have hM : 0 ≤ M := by positivity
  have h5 : (bands L a : ℝ) * M + 1 ≤ 8 * X * (1048577 * X) + X * X := by
    have := mul_le_mul h3 h2 hM (by linarith)
    nlinarith
  calc _ ≤ M * (bands L a * M + 1) := h4
    _ ≤ 1048577 * X * (8 * X * (1048577 * X) + X * X) :=
        mul_le_mul h2 h5 (by positivity) (by linarith)
    _ = (1048577 * (8 * 1048577 + 1)) * X ^ 3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

omit h0 h1 ha in
lemma products_date {A : Finset ℕ} (hA : A ∈ cohorts L) {h : ℕ} (hh : h ∈ A) :
    products h ≤ 2 * (L + 2) := by
  have hle : h ≤ 2 ^ (L + 1) := by
    refine le_trans ?_ (terminal_le hL)
    obtain ⟨i, hi, h1⟩ := mem_dates.mp (cohort_subset hA hh)
    rcases h1 with rfl | rfl | rfl
    · simpa using triple_le (c := 1) hi (by norm_num)
    · exact triple_le hi (by norm_num)
    · exact triple_le hi le_rfl
  rcases Nat.eq_zero_or_pos h with rfl | hp
  · simp [products]
  · refine (products_le hp).trans ?_
    have := Nat.log_mono_right (b := 2) hle
    rw [Nat.log_pow one_lt_two] at this
    omega

lemma size_work : (work L a : ℝ) ≤ 100000000000000000 * (L / ε) ^ 6 := by
  obtain ⟨f1, f2, _⟩ := scale_facts hL h0 h1
  have hR := (size_answers hL h0 h1 ha).2
  have hN := (size_people hL h0 h1 ha).2
  have hC := size_candidates hL h0 h1 ha
  set X := (L : ℝ) / ε
  have hperson : ∀ i : Cohort L × Fin (groupSize a), ((3 * answersEach L a +
      ∑ _c ∈ candidates (mesh a) (bands L a) (digits L a),
        ∑ h ∈ (i.1 : Finset ℕ), (products h + 10) : ℕ) : ℝ) ≤ 2000000000000000 * X ^ 4 := by
    intro i
    have h2 : ∑ h ∈ (i.1 : Finset ℕ), (products h + 10) ≤ 3 * (2 * (L + 2) + 10) := by
      calc _ ≤ ∑ _h ∈ (i.1 : Finset ℕ), (2 * (L + 2) + 10) :=
            Finset.sum_le_sum fun h hh => Nat.add_le_add_right (products_date hL i.1.2 hh) 10
        _ = _ := by rw [Finset.sum_const, triple_card i.1.2, smul_eq_mul]
    have h3 : ((∑ h ∈ (i.1 : Finset ℕ), (products h + 10) : ℕ) : ℝ) ≤ 12 * X := by
      calc _ ≤ ((3 * (2 * (L + 2) + 10) : ℕ) : ℝ) := by exact_mod_cast h2
        _ ≤ _ := by push_cast; linarith
    rw [Finset.sum_const, smul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    calc _ ≤ (3:ℕ) * (30000000000000 * X ^ 3) + 40000000000000 * X ^ 3 * (12 * X) :=
          add_le_add (mul_le_mul_of_nonneg_left hR (by positivity))
            (mul_le_mul hC h3 (Nat.cast_nonneg _) (by positivity))
      _ ≤ (3:ℕ) * (30000000000000 * X ^ 3) * X + 40000000000000 * X ^ 3 * (12 * X) := by
          have : 0 ≤ ((3:ℕ):ℝ) * (30000000000000 * X ^ 3) := by positivity
          nlinarith
      _ = 570000000000000 * X ^ 4 := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  rw [work, Nat.cast_sum]
  calc _ ≤ ∑ _i : Cohort L × Fin (groupSize a), 2000000000000000 * X ^ 4 :=
        Finset.sum_le_sum fun i _ => hperson i
    _ = (((2 * L - 1) * groupSize a : ℕ) : ℝ) * (2000000000000000 * X ^ 4) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_coe,
          Fintype.card_fin, cohorts_card hL, nsmul_eq_mul]
    _ ≤ 34 * X ^ 2 * (2000000000000000 * X ^ 4) := mul_le_mul_of_nonneg_right hN (by positivity)
    _ = 68000000000000000 * X ^ 6 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

lemma size_width : (width L a : ℝ) ≤ 70 * (L / ε) := by
  obtain ⟨f1, _, _⟩ := scale_facts hL h0 h1
  obtain ⟨_, g2⟩ := size_a hL h0 h1 ha
  obtain ⟨h2, _, h4⟩ := size_digits hL h0 h1 ha
  have hR := (size_answers hL h0 h1 ha).2
  set X := (L : ℝ) / ε
  have hlog : Nat.log 2 (answersEach L a) ≤ 45 + 3 * ⌈X⌉₊ := by
    have hX : X ≤ 2 ^ ⌈X⌉₊ :=
      (Nat.le_ceil X).trans (by exact_mod_cast Nat.lt_two_pow_self.le)
    have h5 : answersEach L a ≤ 2 ^ (45 + 3 * ⌈X⌉₊) := by
      have : (answersEach L a : ℝ) ≤ 2 ^ (45 + 3 * ⌈X⌉₊) := by
        calc _ ≤ 30000000000000 * X ^ 3 := hR
          _ ≤ 2 ^ 45 * (2 ^ ⌈X⌉₊) ^ 3 := mul_le_mul (by norm_num)
              (pow_le_pow_left₀ (by linarith) hX 3) (by positivity) (by positivity)
          _ = _ := by rw [pow_add, mul_comm 3, pow_mul]
      exact_mod_cast this
    calc _ ≤ Nat.log 2 (2 ^ (45 + 3 * ⌈X⌉₊)) := Nat.log_mono_right h5
      _ = _ := Nat.log_pow one_lt_two _
  have hceil : (⌈X⌉₊ : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
  have hlogr : (Nat.log 2 (answersEach L a) : ℝ) ≤ 45 + 3 * ⌈X⌉₊ := by exact_mod_cast hlog
  rw [width]
  push_cast
  linarith

end bounds

/-- Theorem 1.1, the finite test. The input is L and a reciprocal power of two 2^(-a) in (ε/2,ε].
The schedule and the integer rule `accepts` are explicit functions of L and a. The numbers of
people and answers satisfy (1.5), both error probabilities are below 1/3, every integer has at most
`width L a` digits, and with a cost of `width`² for each operation the total cost is polynomial in
L/ε. -/
theorem finite_test : ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
    ∀ a : ℕ, ε / 2 < 1 / 2 ^ a → 1 / 2 ^ a ≤ ε →
      Fintype.card (Cohort L × Fin (groupSize a)) = (2 * L - 1) * groupSize a ∧
      (Fintype.card (Cohort L × Fin (groupSize a)) : ℝ) ≤ C * (L / ε ^ 2) ∧
      (answersEach L a : ℝ) ≤ C * (Real.log (2 * L / ε) / ε ^ 2) ∧
      (∀ P : Measure Person, IsProbabilityMeasure P →
        (Null L P → (finitePlan L a).power P < 1 / 3) ∧
        (Far L ε P → 1 - (finitePlan L a).power P < 1 / 3)) ∧
      (work L a : ℝ) * (width L a : ℝ) ^ 2 ≤ C * (L / ε) ^ 8 := by
  refine ⟨1000000000000000000000, by norm_num, fun L hL ε h0 h1 a ha1 ha2 => ?_⟩
  have hc : Fintype.card (Cohort L × Fin (groupSize a)) = (2 * L - 1) * groupSize a := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, cohorts_card hL]
  have hLr : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hlog : 0 ≤ Real.log (2 * L / ε) :=
    Real.log_nonneg ((one_le_div h0).mpr (by linarith))
  have hX : 0 < (L : ℝ) / ε := by positivity
  refine ⟨hc, ?_, ?_, fun P _ => finite_errors hL ha2 P, ?_⟩
  · rw [hc]
    exact (size_people hL h0 h1 ha1).1.trans
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  · exact (size_answers hL h0 h1 ha1).1.trans
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  · calc _ ≤ 100000000000000000 * (L / ε) ^ 6 * (70 * (L / ε)) ^ 2 :=
          mul_le_mul (size_work hL h0 h1 ha1)
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (size_width hL h0 h1 ha1) 2) (by positivity)
            (by positivity)
      _ = 490000000000000000000 * (L / ε) ^ 8 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end Retention
