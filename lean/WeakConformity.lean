import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Nash 1950/51. Predictive conformity for a solvable game.
   A strategy here can be the player's entire mixed strategy. No
   topology or regularity of predictions across games is assumed. -/
noncomputable section
namespace Forecast
variable {I : Type} [DecidableEq I] {S : I → Type}
variable (u : I → ((i : I) → S i) → ℝ)

def NE (x : (i : I) → S i) : Prop :=
  ∀ i (t : S i), u i (Function.update x i t) ≤ u i x

def projected (i : I) (t : S i) : Prop :=
  ∃ x : (j : I) → S j, NE u x ∧ x i = t

def BR (x : (i : I) → S i) (i : I) (t : S i) : Prop :=
  ∀ r : S i, u i (Function.update x i r) ≤ u i (Function.update x i t)

def interchangeable : Prop :=
  ∀ x, NE u x → ∀ i (t : S i), projected u i t → NE u (Function.update x i t)

def strong : Prop :=
  interchangeable u ∧
    ∀ x, NE u x → ∀ i (t : S i),
      u i (Function.update x i t) = u i x → NE u (Function.update x i t)

theorem weak_iff_NE (x : (i : I) → S i) :
    (∀ i, BR u x i (x i)) ↔ NE u x := by
  simp [BR, NE]

theorem best_iff_tie (x : (i : I) → S i) (hx : NE u x) (i : I) (t : S i) :
    BR u x i t ↔ u i (Function.update x i t) = u i x := by
  constructor
  · intro h
    exact le_antisymm (hx i t) (by simpa using h (x i))
  · intro h r
    rw [h]
    exact hx i r

theorem weak_inclusion (sol : interchangeable u) (x : (i : I) → S i)
    (hx : NE u x) (i : I) (t : S i) (ht : projected u i t) :
    BR u x i t := by
  intro r
  simpa using sol x hx i t ht i r

theorem strong_iff (sol : interchangeable u) :
    strong u ↔ (∀ x, NE u x → ∀ i (t : S i),
      BR u x i t ↔ projected u i t) := by
  constructor
  · intro hs x hx i t
    refine ⟨?_, weak_inclusion u sol x hx i t⟩
    intro hb
    exact ⟨Function.update x i t, hs.2 x hx i t
      ((best_iff_tie u x hx i t).mp hb), by simp⟩
  · intro h
    refine ⟨sol, ?_⟩
    intro x hx i t ht
    exact sol x hx i t ((h x hx i t).mp ((best_iff_tie u x hx i t).mpr ht))

#print axioms weak_iff_NE
#print axioms best_iff_tie
#print axioms weak_inclusion
#print axioms strong_iff
end Forecast

/- Nash (1951), p. 291, Example 1. p and q are first-action probabilities.
   This independent two-player calculation uses the published cell payoffs. -/
namespace PrintedOne
def row (p q : ℝ) := p * (5*q - 4*(1-q)) + (1-p) * (-5*q + 3*(1-q))
def col (p q : ℝ) := q * (-3*p + 5*(1-p)) + (1-q) * (4*p - 4*(1-p))
def prob (p : ℝ) := 0 ≤ p ∧ p ≤ 1
def eqm (p q : ℝ) :=
  prob p ∧ prob q ∧
  (∀ a, prob a → row a q ≤ row p q) ∧ (∀ b, prob b → col p b ≤ col p q)
def p0 : ℝ := 9/16
def q0 : ℝ := 7/17

theorem all_indifferent (p q : ℝ) :
    row p q0 = row p0 q0 ∧ col p0 q = col p0 q0 := by
  unfold row col p0 q0
  constructor <;> ring

theorem original : eqm p0 q0 := by
  refine ⟨?_, ?_, fun a _ => (all_indifferent a q0).1.le,
    fun b _ => (all_indifferent p0 b).2.le⟩ <;> norm_num [prob, p0, q0]

theorem tie_break :
    prob 1 ∧ row 1 q0 = row p0 q0 ∧
    col 1 0 - col 1 q0 = 49/17 ∧ ¬ eqm 1 q0 := by
  refine ⟨by norm_num [prob], (all_indifferent 1 q0).1, ?_, ?_⟩
  · norm_num [col, q0]
  · intro h
    have hh := h.2.2.2 0 (by norm_num [prob])
    norm_num [col, q0] at hh

/- Positive weights 7, 9, 10, 7 on r0, r1, c0, c1 respectively cancel
   identically. Hence all four bind and the probabilities are forced. -/
theorem unique {p q : ℝ} (h : eqm p q) : p = p0 ∧ q = q0 := by
  have r0 := h.2.2.1 0 (by norm_num [prob])
  have r1 := h.2.2.1 1 (by norm_num [prob])
  have c0 := h.2.2.2 0 (by norm_num [prob])
  have c1 := h.2.2.2 1 (by norm_num [prob])
  unfold row at r0 r1
  unfold col at c0 c1
  unfold p0 q0
  constructor <;> nlinarith only [r0,r1,c0,c1]

#print axioms unique
#print axioms all_indifferent
#print axioms original
#print axioms tie_break
end PrintedOne
end

