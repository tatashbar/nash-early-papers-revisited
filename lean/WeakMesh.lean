import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Two explicit tests of affine interpolation of Nash's gain map.
   p and q denote first-action probabilities. A and B are expected
   payoffs from the two pure actions against the opponent's mixture. -/
noncomputable section
namespace NashMesh

def avg (p A B : ℝ) : ℝ := p*A + (1-p)*B

def gain (p A B : ℝ) : ℝ :=
  (p + max (A - avg p A B) 0) /
  (1 + max (A - avg p A B) 0 + max (B - avg p A B) 0)

/- Game 1. Each player gets 1 for its first action and 0 for its
   second action, irrespective of the other player's strategy. -/
def t (p : ℝ) : ℝ := 1 / (2-p)

theorem gain_eq_t {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    gain p 1 0 = t p := by
  unfold gain avg t
  simp only [mul_one, mul_zero, add_zero, zero_sub]
  rw [max_eq_left (by linarith : 0 ≤ 1 - p), max_eq_right (by linarith : -p ≤ 0)]
  ring

theorem t_fixed {p : ℝ} (hp' : p ≤ 1) : t p = p ↔ p = 1 := by
  unfold t
  have h : 0 < 2-p := by linarith
  constructor
  · intro he
    have hh := (div_eq_iff h.ne').mp he
    nlinarith [sq_nonneg (p-1)]
  · intro he
    rw [he]
    norm_num

def dominant (p q : ℝ) : ℝ × ℝ := (gain p 1 0, gain q 1 0)

theorem dominant_formula {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) : dominant p q = (t p, t q) := by
  rw [dominant, gain_eq_t hp hp', gain_eq_t hq hq']

theorem dominant_fixed {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) :
    dominant p q = (p,q) ↔ p = 1 ∧ q = 1 := by
  rw [dominant_formula hp hp' hq hq', Prod.mk.injEq, t_fixed hp', t_fixed hq']

def gap (u v : ℝ) : ℝ := (t u + t v)/2 - t ((u+v)/2)

theorem gap_eq {u v : ℝ} (hu : u ≤ 1) (hv : v ≤ 1) :
    gap u v = (u-v)^2 / (2*(2-u)*(2-v)*((2-u)+(2-v))) := by
  have h1 : 0 < 2-u := by linarith
  have h2 : 0 < 2-v := by linarith
  have h4 : 0 < (2-u)+(2-v) := by linarith
  unfold gap t
  rw [show 2-(u+v)/2 = ((2-u)+(2-v))/2 by ring]
  field_simp
  ring

theorem gap_bound {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hv : 0 ≤ v) (hv' : v ≤ 1) : (u-v)^2 / 32 ≤ gap u v := by
  rw [gap_eq hu' hv']
  have h1 : 0 < 2-u := by linarith
  have h2 : 0 < 2-v := by linarith
  have h3 : 0 < (2-u)+(2-v) := by linarith
  have h4 : 2 * (2-u) * (2-v) ≤ 8 := by
    nlinarith [mul_nonneg hu h2.le]
  have h5 : 2 * (2-u) * (2-v) * ((2-u)+(2-v)) ≤ 32 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h4) h3.le]
  have h6 := mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) h1) h2) h3
  rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 32) h6]
  exact mul_le_mul_of_nonneg_left h5 (sq_nonneg _)

theorem max_gap_bound {p q r s : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (max |p-r| |q-s|)^2 / 32 ≤ max (gap p r) (gap q s) := by
  rcases le_total |p-r| |q-s| with h|h
  · rw [max_eq_right h, sq_abs]
    exact le_trans (gap_bound hq hq' hs hs') (le_max_right _ _)
  · rw [max_eq_left h, sq_abs]
    exact le_trans (gap_bound hp hp' hr hr') (le_max_left _ _)

theorem persistent_edge : gap 0 1 = 1/12 := by
  norm_num [gap, t]

/- Game 2. Payoff matrices in row/column order are [[1,0],[0,1]]
   and [[0,2],[1,0]]. The line q=1/2 will be one unsplit edge. -/
def game (p q : ℝ) : ℝ × ℝ := (gain p q (1-q), gain q (1-p) (2*p))

def secant (p : ℝ) : ℝ × ℝ :=
  ((1-p)*(game 0 (1/2)).1 + p*(game 1 (1/2)).1,
   (1-p)*(game 0 (1/2)).2 + p*(game 1 (1/2)).2)

theorem endpoints : game 0 (1/2) = (0,2/3) ∧ game 1 (1/2) = (1,1/4) := by
  norm_num [game, gain, avg, max_def]

theorem spurious_fixed :
    secant (2/5) = (2/5,1/2) ∧ game (2/5) (1/2) = (2/5,5/11) ∧
    (secant (2/5)).2 - (game (2/5) (1/2)).2 = 1/22 ∧
    (2 * (2/5) - avg (1/2) (1 - 2/5) (2 * (2/5)) = 1/10) := by
  norm_num [secant, game, gain, avg, max_def]

theorem mixed_fixed : game (1/3) (1/2) = (1/3,1/2) := by
  norm_num [game, gain, avg, max_def]

/- A strictly better pure action forces a strict gain-map
   displacement unless its probability is already one. -/
theorem gain_up {p A B : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (h : B < A) :
    p < gain p A B := by
  have hA : 0 < A - avg p A B := by
    unfold avg
    nlinarith [mul_pos (sub_pos.mpr hp') (sub_pos.mpr h)]
  have hB : B - avg p A B ≤ 0 := by
    unfold avg
    nlinarith [mul_nonneg hp (sub_nonneg.mpr h.le)]
  rw [gain, max_eq_left hA.le, max_eq_right hB, add_zero]
  rw [lt_div_iff₀ (by linarith : 0 < 1 + (A - avg p A B))]
  nlinarith [mul_pos (sub_pos.mpr hp') hA]

theorem gain_down {p A B : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (h : A < B) :
    gain p A B < p := by
  have hB : 0 < B - avg p A B := by
    unfold avg
    nlinarith [mul_pos hp (sub_pos.mpr h)]
  have hA : A - avg p A B ≤ 0 := by
    unfold avg
    nlinarith [mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr h.le)]
  rw [gain, max_eq_right hA, max_eq_left hB.le, add_zero, add_zero]
  rw [div_lt_iff₀ (by linarith : 0 < 1 + (B - avg p A B))]
  nlinarith [mul_pos hp hB]

theorem game_fixed_iff {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) :
    game p q = (p,q) ↔ p = 1/3 ∧ q = 1/2 := by
  constructor
  · intro he
    rw [game, Prod.mk.injEq] at he
    obtain ⟨e1,e2⟩ := he
    have hmid : q = 1/2 := by
      rcases lt_trichotomy q (1/2) with h|h|h
      · have hz : p = 0 := by
          rcases hp.lt_or_eq with hpos | heq
          · exact False.elim ((gain_down hpos hp' (by linarith : q < 1-q)).ne e1)
          · exact heq.symm
        exact False.elim ((gain_up hq (by linarith : q < 1)
          (by linarith : 2*p < 1-p)).ne e2.symm)
      · exact h
      · have ho : p = 1 := by
          rcases hp'.lt_or_eq with hlt | heq
          · exact False.elim ((gain_up hp hlt (by linarith : 1-q < q)).ne e1.symm)
          · exact heq
        exact False.elim ((gain_down (by linarith : 0 < q) hq'
          (by linarith : 1-p < 2*p)).ne e2)
    refine ⟨?_,hmid⟩
    rcases lt_trichotomy p (1/3) with h|h|h
    · exact False.elim ((gain_up hq (by linarith : q < 1)
        (by linarith : 2*p < 1-p)).ne e2.symm)
    · exact h
    · exact False.elim ((gain_down (by linarith : 0 < q) hq'
        (by linarith : 1-p < 2*p)).ne e2)
  · rintro ⟨rfl,rfl⟩
    exact mixed_fixed

theorem secant_fixed_iff (p : ℝ) : secant p = (p,1/2) ↔ p = 2/5 := by
  constructor
  · intro he
    rw [secant, endpoints.1, endpoints.2, Prod.mk.injEq] at he
    have h : (1-p)*(2/3) + p*(1/4) = 1/2 := he.2
    linarith
  · rintro rfl
    exact spurious_fixed.1

/- Geometric sign conditions for a candidate interpolant. -/
theorem interpolant_fixed_iff (F : ℝ → ℝ → ℝ × ℝ)
    (center : ∀ p, 0 ≤ p → p ≤ 1 → F p (1/2) = secant p)
    (above : ∀ p q, 0 ≤ p → p ≤ 1 → 1/2 < q → q ≤ 1 →
      p < (F p q).1 ∨ (p = 1 ∧ (F p q).2 < q))
    (below : ∀ p q, 0 ≤ p → p ≤ 1 → 0 ≤ q → q < 1/2 →
      (F p q).1 < p ∨ (p = 0 ∧ q < (F p q).2))
    {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    F p q = (p,q) ↔ p = 2/5 ∧ q = 1/2 := by
  constructor
  · intro he
    rcases lt_trichotomy q (1/2) with h|h|h
    · have hx := below p q hp hp' hq h
      rw [he] at hx
      simp at hx
    · subst q
      rw [center p hp hp', secant_fixed_iff] at he
      exact ⟨he,rfl⟩
    · have hx := above p q hp hp' h hq'
      rw [he] at hx
      simp at hx
  · rintro ⟨rfl,rfl⟩
    rw [center _ hp hp']
    exact spurious_fixed.1

#print axioms game_fixed_iff
#print axioms secant_fixed_iff
#print axioms interpolant_fixed_iff
#print axioms dominant_fixed
#print axioms gap_eq
#print axioms max_gap_bound
#print axioms persistent_edge
#print axioms spurious_fixed
#print axioms mixed_fixed

end NashMesh
end

/- In a signed facet of the octahedron use the three nonnegative coordinate
   magnitudes. The test map sends them to the following magnitudes in the
   opposite facet. Its quadratic coefficient is 1/2. -/

namespace MeshTest
noncomputable section

def Facet (x y z : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x + y + z = 1

def A (x : ℝ) := x * (1 + (1 - x) / 2)
def B (x y z : ℝ) := y * (1 + (z - x) / 2)
def C (z : ℝ) := z * (1 - (1 - z) / 2)

theorem preserves_facet {x y z : ℝ} (h : Facet x y z) :
    Facet (A x) (B x y z) (C z) := by
  obtain ⟨hx,hy,hz,hs⟩ := h
  unfold A B C
  refine ⟨mul_nonneg hx (by linarith), mul_nonneg hy (by linarith),
    mul_nonneg hz (by linarith), ?_⟩
  have he : (x - z) * (1 - (x + y + z)) = 0 := by rw [hs, sub_self, mul_zero]
  linarith

theorem A_strict {x u : ℝ} (hu : u ≤ 1) (h : x < u) : A x < A u := by
  have hp := mul_pos (sub_pos.mpr h) (show 0 < 3 - u - x by linarith)
  unfold A
  linarith

theorem C_strict {z w : ℝ} (hz : 0 ≤ z) (h : z < w) : C z < C w := by
  have hp := mul_pos (sub_pos.mpr h) (show 0 < 1 + z + w by linarith)
  unfold C
  linarith

theorem complement (x : ℝ) : A x + C (1 - x) = 1 := by
  unfold A C
  ring

theorem facet_injective {x y z u v w : ℝ} (hp : Facet x y z) (hq : Facet u v w)
    (hA : A x = A u) (hC : C z = C w) : x = u ∧ y = v ∧ z = w := by
  obtain ⟨hx,hy,hz,hs⟩ := hp
  obtain ⟨hu,hv,hw,ht⟩ := hq
  have ex : x = u := le_antisymm
    (le_of_not_gt (fun h => (A_strict (by linarith) h).ne hA.symm))
    (le_of_not_gt (fun h => (A_strict (by linarith) h).ne hA))
  have ez : z = w := le_antisymm
    (le_of_not_gt (fun h => (C_strict hw h).ne hC.symm))
    (le_of_not_gt (fun h => (C_strict hz h).ne hC))
  exact ⟨ex, by linarith, ez⟩

def midpointError (f : ℝ → ℝ) (s t : ℝ) : ℝ :=
  f ((s + t) / 2) - (f s + f t) / 2

theorem first_error (x u : ℝ) : midpointError A x u = (x - u)^2 / 8 := by
  unfold midpointError A
  ring

theorem third_error (z w : ℝ) : midpointError C z w = -(z - w)^2 / 8 := by
  unfold midpointError C
  ring

/- The difference of the middle coordinates is fixed by the other two.
   The bound requires no shape regularity or assumptions on the subdivision. -/
theorem edge_sq_le {x y z u v w E : ℝ} (hp : Facet x y z) (hq : Facet u v w)
    (he₁ : |midpointError A x u| ≤ E) (he₃ : |midpointError C z w| ≤ E) :
    (x - u)^2 + (y - v)^2 + (z - w)^2 ≤ 48 * E := by
  rw [first_error] at he₁
  rw [third_error] at he₃
  have hx := (abs_le.mp he₁).2
  have hz := (abs_le.mp he₃).1
  have hd : y - v = -((x - u) + (z - w)) := by
    linarith [hp.2.2.2, hq.2.2.2]
  rw [hd]
  linarith only [hx,hz,sq_nonneg ((x - u) - (z - w))]

end
end MeshTest


#print axioms MeshTest.preserves_facet
#print axioms MeshTest.facet_injective
#print axioms MeshTest.edge_sq_le
#check MeshTest.edge_sq_le
#check NashMesh.interpolant_fixed_iff
#check NashMesh.game_fixed_iff
