import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The actual dates and the free-floor class in failure coordinates. -/
noncomputable section
namespace Retention

def day (i : ℕ) : ℕ := 2 ^ i
def terminal (L : ℕ) : ℕ := 3 * day (L - 1)
def ratio (L i : ℕ) : ℕ := 3 * day (L - 1 - i)

def menu (L h : ℕ) : Prop :=
  ∃ i < L, h = day i ∨ h = 2 * day i ∨ h = 3 * day i

def triple (L i c : ℕ) : Finset ℕ := {day i, c * day i, terminal L}

def scheduled (L : ℕ) (A : Finset ℕ) : Prop :=
  ∃ i < L, A = triple L i 2 ∨ (3 * day i < terminal L ∧ A = triple L i 3)

structure Fit where
  b : ℝ
  v : ℝ
  b₀ : 0 ≤ b
  b₁ : b ≤ 1
  v₀ : 0 ≤ v
  v₁ : v ≤ 1

def Fit.val (f : Fit) (h : ℕ) : ℝ := f.b * (1 - f.v ^ h)

def closeOn (y : ℕ → ℝ) (f : Fit) (A : Finset ℕ) (δ : ℝ) : Prop :=
  ∀ h ∈ A, |y h - f.val h| ≤ δ

def localFits (L : ℕ) (y : ℕ → ℝ) (δ : ℝ) : Prop :=
  ∀ A, scheduled L A → ∃ f : Fit, closeOn y f A δ

/-- Only the instances of Lemma 2.1 with second date T are needed. -/
def Matches (L : ℕ) (y : ℕ → ℝ) : Prop :=
  ∀ i < L, ∃ f : Fit, f.val (day i) = y (day i) ∧ f.val (terminal L) = y (terminal L)

lemma day_pos (i : ℕ) : 0 < day i := by unfold day; positivity
lemma next_day (i : ℕ) : day (i+1) = 2 * day i := by simp [day, pow_succ, mul_comm]

lemma terminal_mul {L i : ℕ} (hi : i < L) : ratio L i * day i = terminal L := by
  unfold ratio terminal day
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : i ≤ L - 1)]

lemma ratio_ge (L i : ℕ) : 3 ≤ ratio L i := by
  unfold ratio
  have := day_pos (L - 1 - i)
  omega

lemma triple_le {L i c : ℕ} (hi : i < L) (hc : c ≤ 3) :
    c * day i ≤ terminal L := by
  rw [← terminal_mul hi]
  exact Nat.mul_le_mul_right _ (hc.trans (ratio_ge L i))

lemma day_lt {L i : ℕ} (hi : i < L) : day i < terminal L := by
  have := triple_le hi (le_refl 3)
  have := day_pos i
  omega

lemma Fit.nonneg (f : Fit) (h : ℕ) : 0 ≤ f.val h :=
  mul_nonneg f.b₀ (sub_nonneg.mpr (pow_le_one₀ f.v₀ f.v₁))

lemma Fit.mono (f : Fit) : Monotone f.val := by
  intro h g hle
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (pow_le_pow_of_le_one f.v₀ f.v₁ hle) _) f.b₀

end Retention
