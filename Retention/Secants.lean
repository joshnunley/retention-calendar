import Retention.Sums

/-! Uniform secant estimates for graph points, including both endpoints. -/
noncomputable section
namespace Retention

private lemma inv_pos {x q : ℝ} {m : ℕ} (hm : 1 ≤ m) (hq : 0 ≤ q)
    (hu : q ≤ 1) (hx : x * S m q = 1) : 0 < x := by
  by_contra! h
  have := mul_nonpos_of_nonpos_of_nonneg h
    (show 0 ≤ S m q from zero_le_one.trans (S_bounds hq hu hm).1)
  linarith

private lemma ordered {q r x y : ℝ} {m c : ℕ} (hm : 1 ≤ m) (hc : c ≤ m)
    (hq : 0 ≤ q) (hu : q ≤ 1) (hr : r ≤ 1) (h : q ≤ r)
    (hx : x * S m q = 1) (hy : y * S m r = 1) :
    0 ≤ x-y ∧ 0 ≤ x * S c q - y * S c r ∧
    x-y = x*y*(S m r - S m q) := by
  have hxy := mul_pos (inv_pos hm hq hu hx) (inv_pos hm (hq.trans h) hr hy)
  have he : x-y = x*y*(S m r - S m q) := by
    linear_combination y * hx - x * hy
  refine ⟨LE.le.trans ?_ he.ge, ?_, he⟩
  · exact mul_nonneg hxy.le (sub_nonneg.mpr (S_mono hq h m))
  · have a := mul_le_mul_of_nonneg_left (S_cross hq h hc) hxy.le
    calc
      0 ≤ x*y*(S c q * S m r) - x*y*(S c r * S m q) := sub_nonneg.mpr a
      _ = _ := by linear_combination x * S c q * hy - y * S c r * hx

private lemma lip_aux {q r x y : ℝ} {m c : ℕ} (hc : 1 ≤ c) (hm : c ≤ m)
    (hq : 0 ≤ q) (hu : q ≤ 1) (hr : r ≤ 1) (h : q ≤ r)
    (hx : x * S m q = 1) (hy : y * S m r = 1) :
    |x * S c q - y * S c r| ≤ c * |x-y| := by
  obtain ⟨a,b,_⟩ := ordered (hc.trans hm) hm hq hu hr h hx hy
  rw [abs_of_nonneg a, abs_of_nonneg b]
  have h₁ := mul_nonneg a (sub_nonneg.mpr (S_bounds hq hu hc).2)
  have h₂ := mul_nonneg (inv_pos (hc.trans hm) (hq.trans h) hr hy).le
    (sub_nonneg.mpr (S_mono hq h c))
  linarith only [h₁,h₂]

lemma Point.lip {m c : ℕ} {x y w u : ℝ} (hc : 1 ≤ c) (hm : c ≤ m)
    (p : Point m c x w) (p' : Point m c y u) : |w-u| ≤ c * |x-y| := by
  obtain ⟨q,hq,hu,hx,rfl⟩ := p
  obtain ⟨r,hr,hv,hy,rfl⟩ := p'
  rcases le_total q r with h|h
  · exact lip_aux hc hm hq hu hv h hx hy
  · rw [abs_sub_comm, abs_sub_comm x]
    exact lip_aux hc hm hr hv hu h hy hx

lemma Point.rise {m : ℕ} {x w : ℝ} (hm : 2 ≤ m) (p : Point m 2 x w) :
    1 - (1-x)^2 ≤ w ∧ w ≤ 2*x := by
  obtain ⟨q,hq,hu,hx,rfl⟩ := p
  have xp := inv_pos (by omega) hq hu hx
  have a : 1-q ≤ x := by
    calc
      1-q = x*((1-q)*S m q) := by linear_combination (q-1)*hx
      _ ≤ x := by rw [S_mul]; nlinarith [mul_nonneg xp.le (pow_nonneg hq m)]
  rw [S_two]
  constructor <;> nlinarith

private lemma double_aux {q r x y : ℝ} {m : ℕ} (hm : 2 ≤ m)
    (hq : 0 ≤ q) (hr : r ≤ 1) (h : q ≤ r)
    (hx : x * S m q = 1) (hy : y * S m r = 1) :
    (x ≤ 1/8 → y ≤ 1/8 → 3/2 * |x-y| ≤ |x * S 2 q - y * S 2 r|) ∧
    (4/5 ≤ x → 4/5 ≤ y → |x * S 2 q - y * S 2 r| ≤ |x-y| / 2) := by
  have hu := h.trans hr
  have hr₀ := hq.trans h
  have hm₁ : 1 ≤ m := by omega
  have xp := inv_pos hm₁ hq hu hx
  have yp := inv_pos hm₁ hr₀ hr hy
  have xy := mul_pos xp yp
  obtain ⟨a,b,d⟩ := ordered hm₁ hm hq hu hr h hx hy
  rw [abs_of_nonneg a, abs_of_nonneg b, S_two, S_two]
  constructor
  · intro xl _
    have ql : 7/8 ≤ q := by
      have l := (Point.rise hm (show Point m 2 x (x*S 2 q) from ⟨q,hq,hu,hx,rfl⟩)).1
      rw [S_two] at l
      by_contra! neg
      nlinarith
    have ml : 4 ≤ m := by
      have hh := (S_bounds hq hu hm₁).2
      by_contra! hlt
      have ml' : (m : ℝ) < 4 := by exact_mod_cast hlt
      nlinarith
    have e := mul_le_mul_of_nonneg_left (S_diff_lower hq hu h ml) xy.le
    norm_num only [Nat.cast_ofNat] at e
    have f : (r-q)*y*(4-10*x) ≤ x-y := by
      rw [d]
      convert e using 1
      linear_combination -4*(r-q)*y*hx
    have g := mul_le_mul_of_nonneg_left xl (mul_nonneg (sub_nonneg.mpr h) yp.le)
    have j := mul_le_mul_of_nonneg_right ql a
    linarith only [f,g,j,a]
  · intro _ yh
    have u : y*(1+r) ≤ 1 := by
      rw [← S_two, ← hy]
      apply mul_le_mul_of_nonneg_left _ yp.le
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
        (fun i _ _ => pow_nonneg hr₀ i)
    have rh : r ≤ 1/4 := by nlinarith
    have s : (1-r)*(x-y) ≤ (r-q)*y := by
      rw [d]
      have e := mul_le_mul_of_nonneg_left (S_diff_upper hq h m) xy.le
      linarith only [e, show (r-q)*y*(x*S m q) = (r-q)*y from by rw [hx, mul_one]]
    linarith only [s, mul_le_mul_of_nonneg_right rh a,
      mul_le_mul_of_nonneg_right (h.trans rh) a]

lemma Point.regions {m : ℕ} {x y w u : ℝ} (hm : 2 ≤ m)
    (p : Point m 2 x w) (p' : Point m 2 y u) :
    (x ≤ 1/8 → y ≤ 1/8 → 3/2 * |x-y| ≤ |w-u|) ∧
    (4/5 ≤ x → 4/5 ≤ y → |w-u| ≤ |x-y| / 2) := by
  obtain ⟨q,hq,hu,hx,rfl⟩ := p
  obtain ⟨r,hr,hv,hy,rfl⟩ := p'
  rcases le_total q r with h|h
  · exact double_aux hm hq hv h hx hy
  · rw [abs_sub_comm, abs_sub_comm (x * S 2 q)]
    obtain ⟨lo,hi⟩ := double_aux hm hr hu h hy hx
    exact ⟨fun a b => lo b a, fun a b => hi b a⟩

end Retention
