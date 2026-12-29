import Retention.Graph

/-! Legal two-point anchors from the power-moment inequality.
Only an integer ratio is needed for the calendar. -/
noncomputable section
namespace Retention
open Set

lemma S_at_zero {m : ℕ} (hm : 0 < m) : S m 0 = 1 := by
  simpa [zero_pow hm.ne'] using S_mul m 0

/-- Find a factor v and amplitude b in the closed unit interval. -/
lemma exact_anchor {t m : ℕ} (ht : 0 < t) (hm : 0 < m) {x B : ℝ}
    (hx : 0 ≤ x) (hl : x ≤ B) (hu : B ≤ 1) (hp : (1-x)^m ≤ 1-B) :
    ∃ f : Fit, f.val t = x ∧ f.val (m*t) = B := by
  rcases hx.eq_or_lt with he|he
  · subst x
    simp only [sub_zero, one_pow] at hp
    refine ⟨⟨0,0,le_rfl,zero_le_one,le_rfl,zero_le_one⟩, ?_, ?_⟩
    · simp [Fit.val]
    · simp only [Fit.val, zero_mul]; linarith
  have hpow : ContinuousOn (fun v : ℝ => v^t) (Icc 0 1) := by fun_prop
  have hmem : 1-x ∈ Icc ((0:ℝ)^t) ((1:ℝ)^t) := by
    rw [zero_pow ht.ne', one_pow]
    constructor <;> linarith
  obtain ⟨v₀,⟨h₀,h₁⟩,hv₀⟩ := intermediate_value_Icc zero_le_one hpow hmem
  change v₀^t = 1-x at hv₀
  have hc : ContinuousOn (fun v : ℝ => x*S m (v^t)) (Icc 0 v₀) := by
    unfold S
    fun_prop
  have hmem' : B ∈ Icc (x*S m ((0:ℝ)^t)) (x*S m (v₀^t)) := by
    constructor
    · simpa [zero_pow ht.ne', S_at_zero hm] using hl
    · rw [hv₀]
      have eq := S_mul m (1-x)
      rw [sub_sub_cancel] at eq
      linarith
  obtain ⟨v,⟨hv,hle⟩,hv'⟩ := intermediate_value_Icc h₀ hc hmem'
  have hxv : x ≤ 1-v^t := by linarith [pow_le_pow_left₀ hv hle t]
  have pos := he.trans_le hxv
  let f : Fit := ⟨x/(1-v^t),v,div_nonneg hx pos.le,(div_le_one pos).mpr hxv,hv,hle.trans h₁⟩
  have hfit : f.val t = x := div_mul_cancel₀ x pos.ne'
  refine ⟨f,hfit,?_⟩
  rw [f.factor,hfit]
  exact hv'

end Retention
