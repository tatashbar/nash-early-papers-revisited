import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Exact payoff expectations with non-identified opponent probabilities.
   The coordinates correspond to actions -1, 0, +1. -/
noncomputable section
namespace Beliefs

structure Mix where
  neg : ℝ
  mid : ℝ
  pos : ℝ
  hneg : 0 ≤ neg
  hmid : 0 ≤ mid
  hpos : 0 ≤ pos
  total : neg + mid + pos = 1

def center : Mix := ⟨0,1,0, le_rfl, zero_le_one, le_rfl, by norm_num⟩
def plus : Mix := ⟨0,0,1, le_rfl, le_rfl, zero_le_one, by norm_num⟩
def balanced (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : Mix :=
  ⟨t/2,1-t,t/2, by linarith, by linarith, by linarith, by ring⟩
def mean (x : Mix) : ℝ := x.pos - x.neg
def cost (x : Mix) : ℝ := 2*x.neg + x.pos
def row (x y : Mix) : ℝ := 3*mean x*mean y - cost x
def col (x y : Mix) : ℝ := -(3*mean x*mean y) - cost y
def tv (x y : Mix) : ℝ :=
  (|x.neg-y.neg| + |x.mid-y.mid| + |x.pos-y.pos|)/2

def NE (x y : Mix) : Prop :=
  (∀ a, row a y ≤ row x y) ∧ (∀ b, col x b ≤ col x y)

theorem cost_nonneg (x : Mix) : 0 ≤ cost x := by
  unfold cost
  linarith [x.hneg, x.hpos]

theorem cost_forces_center (x : Mix) (h : cost x ≤ 0) : x = center := by
  unfold cost at h
  have hn : x.neg = 0 := by linarith [x.hneg, x.hpos]
  have hp : x.pos = 0 := by linarith [x.hneg, x.hpos]
  have hm : x.mid = 1 := by linarith [x.total]
  cases x
  simp only at hn hm hp
  subst_vars
  rfl

theorem original : NE center center := by
  constructor
  · intro a
    have h : 0 ≤ 2*a.neg+a.pos := cost_nonneg a
    simp [row, mean, center, cost]
    linarith
  · intro b
    have h : 0 ≤ 2*b.neg+b.pos := cost_nonneg b
    simp [col, mean, center, cost]
    linarith

theorem unique (x y : Mix) : NE x y ↔ x = center ∧ y = center := by
  constructor
  · intro h
    have hr := h.1 center
    have hc := h.2 center
    have zr : row center y = 0 := by simp [row, center, mean, cost]
    have zc : col x center = 0 := by simp [col, center, mean, cost]
    rw [zr] at hr
    rw [zc] at hc
    unfold row at hr
    unfold col at hc
    constructor
    · apply cost_forces_center
      linarith [cost_nonneg y]
    · apply cost_forces_center
      linarith [cost_nonneg x]
  · rintro ⟨rfl, rfl⟩
    exact original

theorem strict_at_center (x : Mix) (hx : x ≠ center) :
    row x center < row center center ∧ col center x < col center center := by
  have hp : 0 < cost x :=
    lt_of_not_ge (fun h => hx (cost_forces_center x h))
  unfold cost at hp
  constructor
  · simp [row, mean, center, cost]
    linarith
  · simp [col, mean, center, cost]
    linarith

theorem row_equal_iff (q : Mix) :
    (∀ x, row x q = row x center) ↔ q.pos = q.neg := by
  constructor
  · intro h
    have hh := h plus
    norm_num [row,mean,center,plus,cost] at hh
    linarith
  · intro h x
    simp [row, mean, h, center]

theorem column_equal_iff (q : Mix) :
    (∀ y, col q y = col center y) ↔ q.pos = q.neg := by
  constructor
  · intro h
    have hh := h plus
    norm_num [col,mean,center,plus,cost] at hh
    linarith
  · intro h y
    simp [col, mean, h, center]

theorem all_errors (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    (∀ x, row x (balanced t lo hi) = row x center) ∧
    (∀ y, col (balanced t lo hi) y = col center y) ∧
    tv (balanced t lo hi) center = t := by
  refine ⟨(row_equal_iff _).mpr rfl, (column_equal_iff _).mpr rfl, ?_⟩
  simp only [tv, balanced, center, sub_zero]
  rw [abs_of_nonneg (show 0 ≤ t/2 by linarith),
      abs_of_nonpos (show 1-t-1 ≤ 0 by linarith)]
  ring

#print axioms original
#print axioms unique
#print axioms strict_at_center
#print axioms row_equal_iff
#print axioms column_equal_iff
#print axioms all_errors
end Beliefs
end
