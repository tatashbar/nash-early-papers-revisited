import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/- Scalar checks for the tilted Fourier bound. The reduction to these
   scalars, Fourier extraction, and moment expansion are written proofs. -/
noncomputable section
namespace Tilt

theorem deficit {μ M V S : ℝ} (hv : V = M - μ^2)
    (hs : S^2 = (1+M)^2 - 4*μ^2) :
    (1+V)^2 - S^2 = μ^2 * (2-M-V) := by
  rw [hv, hs]
  ring

theorem bounds {μ M V S D : ℝ}
    (hv : V = M - μ^2) (hv0 : 0 ≤ V) (hm : M ≤ 1)
    (hs0 : 0 ≤ S) (hs : S^2 = (1+M)^2 - 4*μ^2)
    (hd : D = 1-M) :
    0 ≤ D ∧ D ≤ 1-V ∧ S ≤ 1+V ∧ (μ ≠ 0 → S < 1+V) := by
  have hvm : V ≤ M := by linarith [sq_nonneg μ]
  have gap : 0 ≤ 2-M-V := by linarith
  have coeff : 0 < 1+V+S := by linarith
  have prod : (1+V-S) * (1+V+S) = μ^2 * (2-M-V) := by
    rw [← deficit hv hs]
    ring
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · have hp : 0 ≤ (1+V-S)*(1+V+S) := by
      rw [prod]
      exact mul_nonneg (sq_nonneg _) gap
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hp coeff)
  · intro hne
    have hu := sq_pos_of_ne_zero hne
    have hp : 0 < (1+V-S)*(1+V+S) := by
      rw [prod]
      exact mul_pos hu (by linarith)
    exact sub_pos.mp (pos_of_mul_pos_left hp coeff.le)

theorem existence_of_tilt {P Q : ℝ} (hp : 0 < P) (hq : 0 < Q) :
    ∃ z : ℝ, 0 < z ∧ z^4 = Q/P := by
  have hu := div_pos hq hp
  refine ⟨Real.sqrt (Real.sqrt (Q/P)), Real.sqrt_pos_of_pos (Real.sqrt_pos_of_pos hu), ?_⟩
  rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hu.le]

theorem tilted_sum {P Q z : ℝ} (hp : 0 < P) (hz : 0 < z) (ht : z^4 = Q/P) :
    2*(P*z^2 + Q/z^2) = 4*Real.sqrt (P*Q) := by
  have hq : P*z^4 = Q := by
    rw [mul_comm]
    exact (eq_div_iff hp.ne').mp ht
  have hq' : Q/z^2 = P*z^2 := by
    apply (div_eq_iff (sq_pos_of_ne_zero hz.ne').ne').mpr
    rw [← hq]
    ring
  have hs : Real.sqrt (P*Q) = P*z^2 := by
    have he : P*Q = (P*z^2)^2 := by
      rw [← hq]
      ring
    rw [he, Real.sqrt_sq (mul_nonneg hp.le (sq_nonneg _))]
  rw [hs, hq']
  ring

theorem tilted_square {μ M P Q S : ℝ}
    (hp : P = (1+M+2*μ)/4) (hq : Q = (1+M-2*μ)/4)
    (hp0 : 0 ≤ P) (hq0 : 0 ≤ Q)
    (hs : S = 4*Real.sqrt (P*Q)) :
    0 ≤ S ∧ S^2 = (1+M)^2 - 4*μ^2 := by
  rw [hs]
  refine ⟨mul_nonneg (by norm_num) (Real.sqrt_nonneg _), ?_⟩
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hp0 hq0), hp, hq]
  ring

theorem moment_mono {ι : Type} (s : Finset ι) (w : ι → ℝ) (u v : ι → ℕ)
    (hw : ∀ i ∈ s, 0 ≤ w i) {S D S' D' : ℝ}
    (hs : 0 ≤ S) (hd : 0 ≤ D) (hs' : S ≤ S') (hd' : D ≤ D') :
    (∑ i ∈ s, w i * (S^(u i) * D^(v i))) ≤
    ∑ i ∈ s, w i * (S'^(u i) * D'^(v i)) := by
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (hw i hi)
  exact mul_le_mul (pow_le_pow_left₀ hs hs' _) (pow_le_pow_left₀ hd hd' _)
    (pow_nonneg hd _) (pow_nonneg (hs.trans hs') _)

#print axioms deficit
#print axioms bounds
#print axioms existence_of_tilt
#print axioms tilted_sum
#print axioms tilted_square
#print axioms moment_mono
end Tilt
end

/- Nash, Non-Cooperative Games (1951), pp. 292–293.
   s' dominates s. The printed sentence says t dominates the shifted t'.
   u records pure payoffs against arbitrary fixed opponents. -/
noncomputable section
namespace Dominance
variable {I : Type} [Fintype I]

def mixed (t : I → ℝ) : Prop := (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1
def payoff (u t : I → ℝ) : ℝ := ∑ i, t i * u i
def shift (t s s' : I → ℝ) (r : ℝ) (i : I) := t i + r * (s' i - s i)

theorem payoff_change (u t s s' : I → ℝ) (r : ℝ) :
    payoff u (shift t s s' r) - payoff u t = r * (payoff u s' - payoff u s) := by
  unfold payoff shift
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem positive_shift (u t s s' : I → ℝ) {r : ℝ}
    (hr : 0 < r) (hu : payoff u s < payoff u s') :
    payoff u t < payoff u (shift t s s' r) := by
  rw [← sub_pos, payoff_change]
  exact mul_pos hr (sub_pos.mpr hu)

/- A common radius exists because only finitely many coordinates can shrink. -/
theorem feasible (t s s' : I → ℝ)
    (ht : mixed t) (hs : mixed s) (hp : mixed s')
    (supp : ∀ i, s' i < s i → 0 < t i) :
    ∃ d : ℝ, 0 < d ∧ ∀ r : ℝ, 0 < r → r < d → mixed (shift t s s' r) := by
  classical
  have aux (S : Finset I) : ∃ d : ℝ, 0 < d ∧ ∀ r : ℝ, 0 < r → r < d →
      ∀ i ∈ S, 0 ≤ shift t s s' r i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | @insert i S _ ih =>
      obtain ⟨d,hd,h⟩ := ih
      by_cases hi : s' i < s i
      · have hsub := sub_pos.mpr hi
        refine ⟨min d (t i / (s i - s' i)), lt_min hd (div_pos (supp i hi) hsub), ?_⟩
        intro r hr he j hj
        obtain ⟨he₁,he₂⟩ := lt_min_iff.mp he
        rcases Finset.mem_insert.mp hj with rfl | hmem
        · unfold shift
          linarith [(lt_div_iff₀ hsub).mp he₂]
        · exact h r hr he₁ j hmem
      · refine ⟨d,hd,?_⟩
        intro r hr he j hj
        rcases Finset.mem_insert.mp hj with rfl | hmem
        · exact add_nonneg (ht.1 _) (mul_nonneg hr.le (sub_nonneg.mpr (le_of_not_gt hi)))
        · exact h r hr he j hmem
  obtain ⟨d,hd,h⟩ := aux Finset.univ
  refine ⟨d,hd,?_⟩
  intro r hr he
  refine ⟨fun i => h r hr he i (Finset.mem_univ i),?_⟩
  unfold shift
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ht.2, hp.2, hs.2]
  ring

/- Two actions with constant payoffs 0 and 1. A strategy is identified
   with its probability of the better action, also its expected payoff.
   Taking t=s=0, s'=1 satisfies the required support condition. -/
def step (q r : ℝ) := q + r * (1 - 0)

theorem feasible_iff (r : ℝ) :
    (0 ≤ step 0 r ∧ step 0 r ≤ 1) ↔ 0 ≤ r ∧ r ≤ 1 := by simp [step]

theorem no_reverse (r : ℝ) (hr : 0 ≤ step 0 r ∧ step 0 r ≤ 1) :
    ¬ (0 > step 0 r) ∧ (step 0 r = 0 ↔ r = 0) ∧ (r ≠ 0 → 0 < step 0 r) := by
  have h := ((feasible_iff r).mp hr).1
  rw [show step 0 r = r by simp [step]]
  exact ⟨not_lt.mpr h, Iff.rfl, fun hn => lt_of_le_of_ne h (Ne.symm hn)⟩

/- For a fixed t both sufficiently short forward steps improve payoff.
   The first shifted strategy is itself strictly dominated by the second. -/
theorem two_steps (u t s s' : I → ℝ) {r : ℝ}
    (hr : 0 < r) (hu : payoff u s < payoff u s') :
    payoff u (shift t s s' r) < payoff u (shift t s s' (2*r)) := by
  linarith [payoff_change u t s s' r, payoff_change u t s s' (2*r),
    mul_pos hr (sub_pos.mpr hu)]

theorem boundary_step (e : ℝ) (he : 0 < e) (h : e ≤ 1) :
    0 ≤ 1-e ∧ 1-e < 1 ∧ step (1-e) e = 1 := by
  exact ⟨sub_nonneg.mpr h, by linarith, by unfold step; ring⟩

#print axioms payoff_change
#print axioms positive_shift
#print axioms feasible
#print axioms feasible_iff
#print axioms no_reverse
#print axioms two_steps
#print axioms boundary_step

end Dominance
end

