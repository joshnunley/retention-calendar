import Retention.Normalize

/-! Pointwise error inequalities used in the two inductions. -/
noncomputable section
namespace Retention

def Approx (L : ℕ) (z : ℕ → ℝ) (η : ℝ) : Prop :=
  ∀ i < L, ∀ c : ℕ, c = 2 ∨ c = 3 →
    ∃ w, Point (ratio L i) c (z (day i)) w ∧ |z (c*day i) - w| ≤ 2*(1+(c:ℝ))*η

def Exact (L : ℕ) (s : ℕ → ℝ) : Prop :=
  ∀ i < L, ∀ c : ℕ, Point (ratio L i) c (s (day i)) (s (c*day i))

variable {L i : ℕ} {z s : ℕ → ℝ} {η : ℝ}

lemma Exact.step (hs : Exact L s) (hi : i < L) :
    Point (ratio L i) 2 (s (day i)) (s (day (i+1))) := by
  rw [next_day]; exact hs i hi 2

lemma Approx.step (hz : Approx L z η) (hi : i < L) :
    ∃ w, Point (ratio L i) 2 (z (day i)) w ∧ |z (day (i+1)) - w| ≤ 6*η := by
  obtain ⟨w,p,h⟩ := hz i hi 2 (Or.inl rfl)
  refine ⟨w,p,?_⟩
  rw [next_day]
  norm_num at h
  exact h

lemma Approx.crossing (hz : Approx L z η) (hL : 1 ≤ L) :
    ∃ a < L, 1/16 ≤ z (day a) ∧ ∀ i < a, z (day i) < 1/16 := by
  classical
  obtain ⟨w,p,_⟩ := hz.step (show L-1 < L by omega)
  have hr : ratio L (L-1) = 3 := by simp [ratio, day]
  rw [hr] at p
  have ex : ∃ a, a < L ∧ 1/16 ≤ z (day a) :=
    ⟨L-1,by omega, le_trans (by norm_num) (p.domain (by decide)).1⟩
  obtain ⟨ha,hz'⟩ := Nat.find_spec ex
  exact ⟨_,ha,hz',fun i hi => lt_of_not_ge fun hn =>
    Nat.find_min ex hi ⟨by omega,hn⟩⟩

/-- Use the rise bound to exclude a jump past 1/8 before applying expansion. -/
lemma Approx.before (hz : Approx L z η) (hs : Exact L s) (hi : i < L)
    (he : η < 1/10000) (hx : z (day i) < 1/16)
    (hb : |z (day (i+1)) - s (day (i+1))| ≤ 12*η) :
    |z (day i) - s (day i)| ≤ 12*η := by
  obtain ⟨w,p,hw⟩ := hz.step hi
  have m : 2 ≤ ratio L i := le_trans (by decide) (ratio_ge L i)
  have p' := hs.step hi
  have gap : |w - s (day (i+1))| ≤ 18*η := by
    rw [abs_sub_comm] at hw
    exact (abs_sub_le _ _ _).trans ((add_le_add hw hb).trans (by linarith))
  have hy : s (day i) ≤ 1/8 := by
    by_contra! h
    have hu := (p'.domain (by omega)).2
    have low := (p'.rise m).1
    have up := (p.rise m).2
    have g := (abs_le.mp gap).1
    nlinarith only [h, hu, low, up, g, he, hx,
      mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hu)]
  linarith only [gap, (p.regions m p').1 (by linarith) hy]

lemma Approx.forward (hz : Approx L z η) (hs : Exact L s) (hi : i < L) :
    |z (day (i+1)) - s (day (i+1))| ≤ 6*η + 2*|z (day i) - s (day i)| := by
  obtain ⟨w,p,hw⟩ := hz.step hi
  have hl := p.lip (by decide) (le_trans (by decide) (ratio_ge L i)) (hs.step hi)
  norm_num at hl
  exact (abs_sub_le _ w _).trans (add_le_add hw hl)

lemma Approx.after (hz : Approx L z η) (hs : Exact L s) (hi : i < L)
    (hn : 0 ≤ η) (he : η < 1/10000) (hh : 49/50 ≤ s (day i))
    (hb : |z (day i) - s (day i)| ≤ 378*η) :
    |z (day (i+1)) - s (day (i+1))| ≤ 378*η := by
  obtain ⟨w,p,hw⟩ := hz.step hi
  have m : 2 ≤ ratio L i := le_trans (by decide) (ratio_ge L i)
  have h1 : 4/5 ≤ z (day i) := by linarith [(abs_le.mp hb).1]
  have h2 : 4/5 ≤ s (day i) := by linarith
  have h := (p.regions m (hs.step hi)).2 h1 h2
  exact (abs_sub_le _ w _).trans ((add_le_add hw h).trans (by linarith))

lemma Approx.triple (hz : Approx L z η) (hs : Exact L s) (hi : i < L)
    (hb : |z (day i) - s (day i)| ≤ 378*η) :
    |z (3 * day i) - s (3 * day i)| ≤ 1142*η := by
  obtain ⟨w,p,hw⟩ := hz i hi 3 (Or.inr rfl)
  have hl := p.lip (by decide) (ratio_ge L i) (hs i hi 3)
  norm_num at hl hw
  exact (abs_sub_le _ w _).trans ((add_le_add hw hl).trans (by linarith))

end Retention
