import Mathlib.Probability.Moments.SubGaussian
import Retention.Experiment

/-! Hoeffding's bound (5.4) for the observed failure frequencies of one person. -/
noncomputable section
namespace Retention
open Set MeasureTheory ProbabilityTheory

/-- The fraction of failures among the answers at delay h, and zero off the menu. -/
def freq {L : ℕ} {k : Counts L} (r : Record k) (h : ℕ) : ℝ :=
  if hh : h ∈ dates L then
    (∑ j : Fin (k ⟨h, hh⟩), if r ⟨⟨h, hh⟩, j⟩ then (0:ℝ) else 1) / k ⟨h, hh⟩ else 0

variable {L : ℕ} (k : Counts L) (p : Person)

private lemma integral_answer (x : Rate) (f : Bool → ℝ) :
    ∫ b, f b ∂(answer x) = x * f true + (1 - x) * f false := by
  rw [answer, integral_bernoulliMeasure]; rfl

private lemma one_sided (h : dates L) (hk : 0 < k h) (f : Bool → ℝ) (hf : ∀ b, f b ∈ Icc (0:ℝ) 1)
    {z : ℝ} (hz : 0 ≤ z) : (answers k p).real {r | (k h : ℝ) * z ≤ ∑ j : Fin (k h),
      (f (r ⟨h, j⟩) - ∫ b, f b ∂(answer (success p (h : ℕ))))} ≤
      Real.exp (-2 * k h * z ^ 2) := by
  have hR : (0:ℝ) < k h := by exact_mod_cast hk
  let X : (Σ h : dates L, Fin (k h)) → Bool → ℝ := fun s b =>
    f b - ∫ b, f b ∂(answer (success p (s.1 : ℕ)))
  have hind : iIndepFun (fun s (r : Record k) => X s (r s)) (answers k p) :=
    iIndepFun_pi fun s => (Measurable.of_discrete (f := X s)).aemeasurable
  have hsub : ∀ s : Σ h : dates L, Fin (k h),
      HasSubgaussianMGF (fun r : Record k => X s (r s)) ((‖(1:ℝ) - 0‖₊ / 2) ^ 2) (answers k p) := by
    intro s
    have h1 := hasSubgaussianMGF_of_mem_Icc (μ := answers k p) (X := fun r : Record k => f (r s))
      (a := 0) (b := 1) (Measurable.of_discrete (f := fun r : Record k => f (r s))).aemeasurable
      (Filter.Eventually.of_forall fun r => hf _)
    have h2 : ∫ r : Record k, f (r s) ∂(answers k p) =
        ∫ b, f b ∂(answer (success p (s.1 : ℕ))) := by
      have mp := measurePreserving_eval (fun s : Σ h : dates L, Fin (k h) =>
        answer (success p (s.1 : ℕ))) s
      rw [← mp.map_eq, integral_map mp.measurable.aemeasurable
        (Measurable.of_discrete (f := f)).aestronglyMeasurable]
      rfl
    rw [h2] at h1
    exact h1
  let S : Finset (Σ h : dates L, Fin (k h)) :=
    Finset.univ.map ⟨Sigma.mk h, sigma_mk_injective⟩
  have hb := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind (s := S)
    (fun s _ => hsub s) (mul_nonneg hR.le hz)
  have he : -((k h : ℝ) * z) ^ 2 / (2 * ((∑ _s ∈ S, (‖(1:ℝ) - 0‖₊ / 2) ^ 2 : NNReal) : ℝ)) =
      -2 * k h * z ^ 2 := by
    have : S.card = k h := by simp [S]
    rw [Finset.sum_const, this]
    simp only [sub_zero, nnnorm_one, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast,
      NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    field_simp
  rw [he] at hb
  refine le_trans (le_of_eq ?_) hb
  congr 1
  ext r
  simp only [mem_ofPred_eq, S, Finset.sum_map, X]
  rfl

/-- Both tails at one attended date. -/
lemma date_tail {h : ℕ} (hh : h ∈ dates L) (hk : 0 < k ⟨h, hh⟩) {z : ℝ} (hz : 0 ≤ z) :
    (answers k p).real {r | z < |freq r h - fails p h|} ≤
      2 * Real.exp (-2 * k ⟨h, hh⟩ * z ^ 2) := by
  have hR : (0:ℝ) < k ⟨h, hh⟩ := by exact_mod_cast hk
  have a := one_sided k p ⟨h, hh⟩ hk (fun b => if b then 0 else 1)
    (fun b => by cases b <;> simp) hz
  have b := one_sided k p ⟨h, hh⟩ hk (fun b => if b then 1 else 0)
    (fun b => by cases b <;> simp) hz
  simp only [integral_answer] at a b
  rw [two_mul]
  refine (measureReal_mono (s₂ := _ ∪ _) ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add a b))
  intro r hr
  have hf : freq r h = (∑ j : Fin (k ⟨h, hh⟩), if r ⟨⟨h, hh⟩, j⟩ then (0:ℝ) else 1) /
      k ⟨h, hh⟩ := by simp only [freq, hh, dite_true]
  set y := ∑ j : Fin (k ⟨h, hh⟩), if r ⟨⟨h, hh⟩, j⟩ then (0:ℝ) else 1 with hy
  have hy' : ∑ j : Fin (k ⟨h, hh⟩), (if r ⟨⟨h, hh⟩, j⟩ then (1:ℝ) else 0) = k ⟨h, hh⟩ - y := by
    rw [hy, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    have : ∀ j : Fin (k ⟨h, hh⟩), ((if r ⟨⟨h, hh⟩, j⟩ then (1:ℝ) else 0) +
        if r ⟨⟨h, hh⟩, j⟩ then (0:ℝ) else 1) = 1 := fun j => by split_ifs <;> simp
    simp [this]
  have hfail : fails p h = 1 - success p h := rfl
  simp only [mem_ofPred_eq] at hr
  simp only [mem_union, mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ite_true, Bool.false_eq_true, ite_false, hy', ← hy]
  rw [hf] at hr
  rcases lt_abs.mp hr with h1 | h1
  · left
    rw [lt_sub_iff_add_lt, lt_div_iff₀ hR] at h1
    rw [hfail] at h1
    nlinarith
  · right
    rw [neg_sub, lt_sub_comm, div_lt_iff₀ hR, hfail] at h1
    nlinarith

/-- All three attended dates together. -/
lemma triple_tail {A : Finset ℕ} (hA : A ⊆ dates L) (hc : A.card ≤ 3) {R : ℕ} (hR : 0 < R)
    (hk : ∀ h (hh : h ∈ dates L), h ∈ A → k ⟨h, hh⟩ = R) {z : ℝ} (hz : 0 ≤ z) :
    (answers k p).real {r | ∃ h ∈ A, z < |freq r h - fails p h|} ≤
      6 * Real.exp (-2 * R * z ^ 2) := by
  have hset : {r : Record k | ∃ h ∈ A, z < |freq r h - fails p h|} =
      ⋃ h ∈ A, {r | z < |freq r h - fails p h|} := by ext r; simp
  rw [hset]
  calc _ ≤ ∑ h ∈ A, (answers k p).real {r | z < |freq r h - fails p h|} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _h ∈ A, 2 * Real.exp (-2 * R * z ^ 2) := Finset.sum_le_sum fun h hh => by
        have e := hk h (hA hh) hh
        have := date_tail k p (hA hh) (by rw [e]; exact hR) hz
        rwa [e] at this
    _ = A.card * (2 * Real.exp (-2 * R * z ^ 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 3 * (2 * Real.exp (-2 * R * z ^ 2)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = _ := by ring

end Retention
