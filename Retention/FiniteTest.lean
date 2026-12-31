import Mathlib.Analysis.SpecialFunctions.Log.Base
import Retention.Costs
import Retention.Grid

/-! The finite test (5.5). Its decision rule is a function on integers, and the counts of products
and digits are polynomial in L and 1/ε. All parameters are functions of L and of a, where
e = 2^(-a) is the given reciprocal power of two. -/
namespace Retention
open Set MeasureTheory

/-- n₀ = ⌈4/e²⌉. -/
def groupSize (a : ℕ) : ℕ := 4 * 4 ^ a

/-- ζ = 2^(-(a+19)), which lies in (τ/32,τ/16] for τ = e/20000. Lean should not unfold the
number 2^(a+19). -/
@[irreducible] def mesh (a : ℕ) : ℕ := a + 19

/-- H = ⌈log₂(T/ζ)⌉. -/
def bands (L a : ℕ) : ℕ := L + 1 + mesh a

/-- The number of binary digits kept in every product. -/
def digits (L a : ℕ) : ℕ := mesh a + bands L a + 2

/-- R = ζ⁻²⌈log₂(36N)⌉. -/
def answersEach (L a : ℕ) : ℕ := 4 ^ mesh a * Nat.clog 2 (36 * ((2 * L - 1) * groupSize a))

/-- The rule (5.5) for one person on triple A with k(h) failures at delay h, in integers. The
person is accepted if some grid curve is within τ/2 of the observed frequencies on A. -/
def accepts (L a : ℕ) (A : Finset ℕ) (k : ℕ → ℕ) : Bool :=
  decide (∃ c ∈ candidates (mesh a) (bands L a) (digits L a), ∀ h ∈ A,
    40000 * 2 ^ a * |(k h : ℤ) * 2 ^ (mesh a + digits L a) - answersEach L a * c.1 *
      (2 ^ digits L a - power (digits L a) (2 ^ digits L a - c.2) h)| ≤
      answersEach L a * 2 ^ (mesh a + digits L a))

/-- The number of failures among the answers at delay h, and zero off the menu. -/
def failures {L : ℕ} {k : Counts L} (r : Record k) (h : ℕ) : ℕ :=
  if hh : h ∈ dates L then
    (Finset.univ.filter fun j : Fin (k ⟨h, hh⟩) => r ⟨⟨h, hh⟩, j⟩ = false).card else 0

/-- The three-visit design with the finite rule. It rejects if any person is not accepted. -/
def finitePlan (L a : ℕ) : Plan L (Cohort L × Fin (groupSize a)) where
  counts := fun i => visits (answersEach L a) i.1
  reject := {d | ∃ i, accepts L a i.1 (failures (d i)) = false}

noncomputable section

/-- The residual over the grid, as a real number. -/
def gridLoss (β H P : ℕ) (A : Finset ℕ) (y : ℕ → ℝ) : ℝ :=
  if hA : A.Nonempty then (candidates β H P).inf' (candidates_nonempty β H P)
    fun c => A.sup' hA fun h => |y h - gridValue β P c h| else 0

lemma terminal_le {L : ℕ} (hL : 1 ≤ L) : terminal L ≤ 2 ^ (L + 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hL
  simp only [terminal, day, Nat.add_sub_cancel]
  rw [pow_succ, pow_succ]; omega

/-- The grid residual lies between the exact residual minus ζ and plus 3ζ. -/
theorem grid_accurate {L β H P : ℕ} (hT : terminal L * 2 ^ β ≤ 2 ^ H) (hP : β + H ≤ P) :
    Accurate L (gridLoss β H P) (1 / 2 ^ β) := by
  intro A hA y
  have hne := (mem_cohorts.mp hA).nonempty
  have hle : ∀ h ∈ A, h ≤ terminal L := fun h hh => by
    obtain ⟨i, hi, h1⟩ := mem_dates.mp (cohort_subset hA hh)
    rcases h1 with rfl | rfl | rfl
    · simpa using triple_le (c := 1) hi (by norm_num)
    · exact triple_le hi (by norm_num)
    · exact triple_le hi le_rfl
  simp only [gridLoss, hne, dite_true]
  constructor
  · obtain ⟨c, hc, he⟩ := Finset.exists_mem_eq_inf' (candidates_nonempty β H P)
      fun c => A.sup' hne fun h => |y h - gridValue β P c h|
    rw [he]
    have h1 := candidates_fst hc
    have h2 := scales_le hP (Finset.mem_product.mp hc).2
    rw [sub_le_iff_le_add]
    refine loss_le (f := gridFit β P c h1 h2) hne fun h hh => ?_
    have h3 := gridValue_error hT hP h1 h2 (hle h hh)
    have h4 := Finset.le_sup' (fun h => |y h - gridValue β P c h|) hh
    exact (abs_sub_le _ (gridValue β P c h) _).trans (add_le_add h4 h3)
  · obtain ⟨f, hf⟩ := (loss_spec y hne).1
    obtain ⟨c, hc, hn⟩ := grid_near hT hP f
    refine (Finset.inf'_le _ hc).trans (Finset.sup'_le hne _ fun h hh => ?_)
    exact (abs_sub_le _ (f.val h) _).trans (add_le_add (hf h hh) (hn h (hle h hh)))

lemma mesh_terminal {L : ℕ} (hL : 1 ≤ L) (a : ℕ) :
    terminal L * 2 ^ mesh a ≤ 2 ^ bands L a := by
  rw [bands, pow_add]
  exact Nat.mul_le_mul_right _ (terminal_le hL)

lemma digits_ge (L a : ℕ) : mesh a + bands L a ≤ digits L a := by unfold digits; omega

lemma failures_freq {L R : ℕ} {A : Finset ℕ} (hA : A ∈ cohorts L)
    (r : Record (visits (L := L) R A)) {h : ℕ} (hh : h ∈ A) :
    freq r h = failures r h / R := by
  have hd := cohort_subset hA hh
  simp only [freq, failures, hd, dite_true]
  congr 1
  · rw [Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun j _ => by cases r ⟨⟨h, hd⟩, j⟩ <;> simp
  · simp [visits, hh]

lemma integer_compare {R β D a c p k : ℕ} (hR : 0 < R) :
    40000 * 2 ^ a * |(k : ℤ) * 2 ^ (β + D) - R * c * (2 ^ D - p)| ≤ R * 2 ^ (β + D) ↔
      |(k : ℝ) / R - c / 2 ^ β * (1 - p / 2 ^ D)| ≤ 1 / 2 ^ a / 20000 / 2 := by
  have hRr : (0:ℝ) < R := by exact_mod_cast hR
  have e : (k:ℝ) / R - c / 2 ^ β * (1 - p / 2 ^ D) =
      (k * 2 ^ (β + D) - R * c * (2 ^ D - p)) / (R * 2 ^ (β + D)) := by
    rw [pow_add]; field_simp
  have e2 : (1:ℝ) / 2 ^ a / 20000 / 2 * (R * 2 ^ (β + D)) = R * 2 ^ (β + D) / (40000 * 2 ^ a) := by
    field_simp; norm_num
  rw [e, abs_div, abs_of_pos (by positivity : (0:ℝ) < R * 2 ^ (β + D)),
    div_le_iff₀ (by positivity), e2, le_div_iff₀ (by positivity),
    mul_comm |_| (40000 * 2 ^ a : ℝ)]
  exact_mod_cast Iff.rfl

/-- The integer rule compares the grid residual to τ/2. -/
lemma accepts_iff {L a : ℕ} {A : Finset ℕ} (hA : A ∈ cohorts L) (hR : 0 < answersEach L a)
    (r : Record (visits (L := L) (answersEach L a) A)) : accepts L a A (failures r) = true ↔
      gridLoss (mesh a) (bands L a) (digits L a) A (freq r) ≤ 1 / 2 ^ a / 20000 / 2 := by
  have hne := (mem_cohorts.mp hA).nonempty
  simp only [gridLoss, hne, dite_true]
  rw [accepts, decide_eq_true_eq, Finset.inf'_le_iff]
  refine exists_congr fun c => and_congr_right fun _ => ?_
  rw [Finset.sup'_le_iff]
  refine forall₂_congr fun h hh => ?_
  rw [failures_freq hA r hh, gridValue]
  exact integer_compare hR

lemma groupSize_eq (a : ℕ) : perCohort (1 / 2 ^ a) = groupSize a := by
  rw [perCohort, groupSize]
  have : (4:ℝ) / (1 / 2 ^ a) ^ 2 = ((4 * 4 ^ a : ℕ) : ℝ) := by
    push_cast
    rw [div_pow, one_pow, div_div_eq_mul_div, div_one, ← pow_mul, mul_comm a 2, pow_mul]
    norm_num
  rw [this, Nat.ceil_natCast]

lemma answersEach_eq (L a : ℕ) : repeats L (2 ^ mesh a) (1 / 2 ^ a) = answersEach L a := by
  have h : (36:ℝ) * people L (1 / 2 ^ a) = ((36 * ((2 * L - 1) * groupSize a) : ℕ) : ℝ) := by
    rw [people, groupSize_eq]; push_cast; ring
  have hc : ∀ n : ℕ, ⌈Real.logb 2 (n : ℝ)⌉₊ = Nat.clog 2 n := fun n => by
    exact_mod_cast Real.natCeil_logb_natCast 2 n
  have h4 : (4:ℕ) = 2 ^ 2 := rfl
  rw [repeats, answersEach, h, hc, h4, ← pow_mul, ← pow_mul, mul_comm (mesh a) 2]

lemma answersEach_pos {L : ℕ} (hL : 1 ≤ L) (a : ℕ) : 0 < answersEach L a := by
  rw [← answersEach_eq]; exact repeats_pos hL (by positivity) (by positivity)

/-- The finite plan is the three-visit plan with the grid residual. -/
lemma finitePlan_eq {L : ℕ} (hL : 1 ≤ L) (a : ℕ) : finitePlan L a =
    cohortPlan L (groupSize a) (answersEach L a) (gridLoss (mesh a) (bands L a) (digits L a))
      (1 / 2 ^ a / 20000 / 2) := by
  refine congrArg (Plan.mk _) (Set.ext fun d => exists_congr fun i => ?_)
  rw [← not_le, ← accepts_iff i.1.2 (answersEach_pos hL a), Bool.not_eq_true]

lemma mesh_mem (a : ℕ) : (1 / 2 ^ a : ℝ) / 20000 / 32 < 1 / ((2 ^ mesh a : ℕ) : ℝ) ∧
    1 / ((2 ^ mesh a : ℕ) : ℝ) ≤ (1 / 2 ^ a : ℝ) / 20000 / 16 := by
  have h : (0:ℝ) < 1 / 2 ^ a := by positivity
  have e : 1 / ((2 ^ mesh a : ℕ) : ℝ) = 1 / 2 ^ a * (1 / 2 ^ 19) := by
    rw [mesh, pow_add]; push_cast; field_simp; norm_num
  rw [e]
  constructor <;> linarith

/-- Both error probabilities of the finite test are below 1/3. -/
theorem finite_errors {L a : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hle : 1 / 2 ^ a ≤ ε) (P : Measure Person)
    [IsProbabilityMeasure P] : (Null L P → (finitePlan L a).power P < 1 / 3) ∧
      (Far L ε P → 1 - (finitePlan L a).power P < 1 / 3) := by
  have hS := grid_accurate (mesh_terminal hL a) (digits_ge L a)
  have h := cohort_errors (m := 2 ^ mesh a) hL (by positivity : (0:ℝ) < 1 / 2 ^ a) hle
    (by positivity) (mesh_mem a).2 (by push_cast; exact hS) P
  rw [groupSize_eq, answersEach_eq, ← finitePlan_eq hL a] at h
  exact h

end

/-- Operations on integers performed by the test. For each person there is one step for each of
the 3R answers. For each grid point and date there are the products of the power and ten further
sums, products and comparisons. -/
def work (L a : ℕ) : ℕ := ∑ i : Cohort L × Fin (groupSize a), (3 * answersEach L a +
  ∑ _c ∈ candidates (mesh a) (bands L a) (digits L a), ∑ h ∈ (i.1 : Finset ℕ), (products h + 10))

/-- A bound on the number of binary digits of every integer in the test. -/
def width (L a : ℕ) : ℕ :=
  2 * digits L a + mesh a + a + (Nat.log 2 (answersEach L a) + 1) + 17

end Retention
