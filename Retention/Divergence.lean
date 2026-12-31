import Retention.Experiment

/-! A second-moment comparison of two laws on a finite set, and its use for prescheduled tests.
It gives the bounds of Section 3.2 without relative entropy. -/
noncomputable section
namespace Retention
open Set MeasureTheory

/-- ∑ q²/p, which is 1 + χ²(q‖p) for probability vectors with q ≪ p. -/
def energy {X : Type*} [Fintype X] (p q : X → ℝ) : ℝ := ∑ x, q x ^ 2 / p x

lemma energy_nonneg {X : Type*} [Fintype X] {p q : X → ℝ} (hp : ∀ x, 0 ≤ p x) :
    0 ≤ energy p q := Finset.sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (hp x)

/-- Independent coordinates multiply the second moments. -/
lemma energy_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
    (p q : ∀ i, X i → ℝ) :
    energy (fun x : ∀ i, X i => ∏ i, p i (x i)) (fun x => ∏ i, q i (x i)) =
      ∏ i, energy (p i) (q i) := by
  simp only [energy]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.prod_pow, Finset.prod_div_distrib]

/-- For every event E, (Q(E)-P(E))² ≤ χ²(Q‖P)/4. -/
lemma event_gap {X : Type*} [Fintype X] {p q : X → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) (hq : ∑ x, q x = 1) (hac : ∀ x, p x = 0 → q x = 0) (E : Finset X) :
    (∑ x ∈ E, q x - ∑ x ∈ E, p x) ^ 2 ≤ (energy p q - 1) / 4 := by
  classical
  set a := ∑ x ∈ E, p x with ha
  set d := ∑ x ∈ E, q x - a with hd
  let g : X → ℝ := fun x => (if x ∈ E then 1 else 0) - a
  have point : ∀ x, 2 * q x - p x + 2 * (4 * d) * ((q x - p x) * g x)
      - (4 * d) ^ 2 * (p x * g x ^ 2) ≤ q x ^ 2 / p x := fun x => by
    rcases (hp x).eq_or_lt with h0 | hpos
    · simp [← h0, hac x h0.symm]
    · rw [le_div_iff₀ hpos]
      nlinarith [sq_nonneg (q x - p x - (4 * d) * (p x * g x))]
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => point x
  have e1 : ∑ x, (q x - p x) * g x = d := by
    have : ∀ x, (q x - p x) * g x = (if x ∈ E then q x else 0) - (if x ∈ E then p x else 0)
        - a * q x + a * p x := fun x => by simp only [g]; split_ifs <;> ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hs, hq, Finset.sum_ite_mem, Finset.sum_ite_mem,
      Finset.univ_inter, hd, ha]
    ring
  have e2 : ∑ x, p x * g x ^ 2 = a - a ^ 2 := by
    have : ∀ x, p x * g x ^ 2 = (1 - 2 * a) * (if x ∈ E then p x else 0) + a ^ 2 * p x :=
      fun x => by simp only [g]; split_ifs <;> ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs, Finset.sum_ite_mem,
      Finset.univ_inter, ← ha]
    ring
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, hs, hq, e1, e2] at hsum
  change _ ≤ energy p q at hsum
  nlinarith [sq_nonneg (a - 1 / 2), sq_nonneg d, mul_nonneg (sq_nonneg d) (sq_nonneg (a - 1 / 2))]

lemma sum_real_singleton {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : Measure X) [IsFiniteMeasure μ] (E : Finset X) : ∑ x ∈ E, μ.real {x} = μ.real E := by
  simp

lemma sum_real_univ {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : Measure X) [IsProbabilityMeasure μ] : ∑ x, μ.real {x} = 1 := by
  rw [sum_real_singleton]; simp

/-- The second moment of the record of one person with counts k. -/
def recordEnergy {L : ℕ} (P Q : Measure Person) (k : Counts L) : ℝ :=
  energy (fun r : Record k => (recordLaw P k).real {r}) (fun r => (recordLaw Q k).real {r})

/-- Absolute continuity of the record laws. -/
def Covers {L : ℕ} (P Q : Measure Person) (k : Counts L) : Prop :=
  ∀ r : Record k, (recordLaw P k).real {r} = 0 → (recordLaw Q k).real {r} = 0

lemma Plan.gap {L : ℕ} {ι : Type} [Fintype ι] (d : Plan L ι) (P Q : Measure Person)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hac : ∀ i, Covers P Q (d.counts i)) :
    (d.power Q - d.power P) ^ 2 ≤ (∏ i, recordEnergy P Q (d.counts i) - 1) / 4 := by
  classical
  let E := d.reject.toFinite.toFinset
  have h := event_gap (p := fun x => (dataLaw P d.counts).real {x})
    (q := fun x => (dataLaw Q d.counts).real {x}) (fun _ => measureReal_nonneg)
    (sum_real_univ _) (sum_real_univ _) (fun x hx => by
      rw [dataLaw_real] at hx ⊢
      obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hx
      exact Finset.prod_eq_zero (Finset.mem_univ i) (hac i _ hi)) E
  rw [sum_real_singleton, sum_real_singleton] at h
  simp_rw [dataLaw_real] at h
  rw [energy_pi (fun i (r : Record (d.counts i)) => (recordLaw P (d.counts i)).real {r})
    (fun i r => (recordLaw Q (d.counts i)).real {r})] at h
  simpa [E, Plan.power, recordEnergy] using h

/-- Two populations in opposing hypotheses, whose individual records are close for every plan
that can occur, force many people. -/
theorem Design.comparison {L : ℕ} {ι : Type} [Fintype ι] (d : Design L ι) {ε c : ℝ}
    (hv : d.Valid ε) (P Q : Measure Person) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : Null L P) (hQ : Far L ε Q) (hac : ∀ s i, Covers P Q ((d.plan s).counts i))
    (hen : ∀ s i, recordEnergy P Q ((d.plan s).counts i) ≤ 1 + c) :
    13 / 9 ≤ Real.exp (Fintype.card ι * c) := by
  have h1 := hv.1 P inferInstance hP
  have h2 := hv.2 Q inferInstance hQ
  obtain ⟨s, hs⟩ : ∃ s, 1 / 3 ≤ (d.plan s).power Q - (d.plan s).power P := by
    by_contra hc
    push Not at hc
    have hi : Integrable (fun s => (d.plan s).power Q - (d.plan s).power P) d.law :=
      (d.integrable_power Q).sub (d.integrable_power P)
    have hlt : ∫ s, ((d.plan s).power Q - (d.plan s).power P) ∂d.law < 1 / 3 := by
      have hpos : 0 < ∫ s, (1 / 3 - ((d.plan s).power Q - (d.plan s).power P)) ∂d.law := by
        rw [integral_pos_iff_support_of_nonneg (fun s => (sub_pos.mpr (hc s)).le)
          ((integrable_const _).sub hi)]
        have : Function.support (fun s => 1 / 3 - ((d.plan s).power Q - (d.plan s).power P)) =
            univ := by
          ext s; simpa using (sub_pos.mpr (hc s)).ne'
        rw [this]; simp
      rw [integral_sub (integrable_const _) hi] at hpos
      simpa using hpos
    rw [integral_sub (d.integrable_power Q) (d.integrable_power P)] at hlt
    change d.power Q - d.power P < 1 / 3 at hlt
    linarith
  have hg := (d.plan s).gap P Q (hac s)
  have hprod : ∏ i, recordEnergy P Q ((d.plan s).counts i) ≤ Real.exp (Fintype.card ι * c) := by
    calc _ ≤ ∏ _i : ι, Real.exp c := Finset.prod_le_prod₀
          (fun i _ => energy_nonneg fun _ => measureReal_nonneg)
          fun i _ => (hen s i).trans (by linarith [Real.add_one_le_exp c])
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
  nlinarith

end Retention
