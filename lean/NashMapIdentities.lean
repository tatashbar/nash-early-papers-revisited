/-!
# Nash 1950, p. 49, and 1951, p. 288. Independent algebra checks.

Lean 4.33.1 core, no external packages. A list has one record per action.
Payoffs v are evaluated against the original opponents. x and y are the
old and new probabilities. We use the update with its denominator cleared.
The result holds over any linearly ordered commutative ring, hence also
for real inputs. This file checks the finite algebra only. It does not
formalize multidimensional topology or assume the existence of equilibrium.
-/

open Std Lean.Grind
namespace Nash

structure Row (R : Type) where
  x : R
  v : R
  y : R

variable {R : Type} [CommRing R]

def total (xs : List (Row R)) (f : Row R → R) : R :=
  match xs with
  | [] => 0
  | a :: as => f a + total as f


theorem total_zero (xs : List (Row R)) (f : Row R → R)
    (h : ∀ a ∈ xs, f a = 0) : total xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    simp only [total]
    grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

/- For 1950, fix the other players at the input profile. In this part
   x is the candidate response. M is any upper bound on pure payoffs.
   When M is attained, the equality case describes the entire best-reply face. -/
theorem mixed_bound (xs : List (Row R)) (M : R)
    (hx : ∀ a ∈ xs, 0 ≤ a.x) (hv : ∀ a ∈ xs, a.v ≤ M) :
    total xs (fun a => a.x * a.v) ≤ M * total xs (fun a => a.x) := by
  induction xs with
  | nil => simp only [total]; grind
  | cons a xs ih =>
    have h1 := hx a (by simp)
    have h2 := hv a (by simp)
    have h3 : 0 ≤ M - a.v := by grind
    have h4 := OrderedRing.mul_nonneg h1 h3
    have ht := ih (fun b hb => hx b (by simp [hb])) (fun b hb => hv b (by simp [hb]))
    simp only [total]
    grind

theorem face (xs : List (Row R)) (M : R)
    (hx : ∀ a ∈ xs, 0 ≤ a.x) (hv : ∀ a ∈ xs, a.v ≤ M) :
    total xs (fun a => a.x * a.v) = M * total xs (fun a => a.x) ↔
    ∀ a ∈ xs, 0 < a.x → a.v = M := by
  induction xs with
  | nil => simp only [total]; grind
  | cons a xs ih =>
    have h1 := hx a (by simp)
    have h2 := hv a (by simp)
    have h3 : 0 ≤ M - a.v := by grind
    have h4 := OrderedRing.mul_nonneg h1 h3
    have xt : ∀ b ∈ xs, 0 ≤ b.x := fun b hb => hx b (by simp [hb])
    have vt : ∀ b ∈ xs, b.v ≤ M := fun b hb => hv b (by simp [hb])
    have ht := mixed_bound xs M xt vt
    have tail := ih xt vt
    simp only [total]
    constructor
    · intro eq
      have he : 0 < a.x → a.v = M := by
        intro hp
        by_cases e : a.v = M
        · exact e
        · have pos : 0 < M - a.v := by grind
          have h5 := OrderedRing.mul_pos hp pos
          grind
      have hi := tail.mp (by grind)
      intro b hb
      rcases List.mem_cons.mp hb with hb | hb
      · subst b; exact he
      · exact hi b hb
    · intro supp
      have he := supp a (by simp)
      have hi := tail.mpr (fun b hb => supp b (by simp [hb]))
      by_cases hp : 0 < a.x
      · have := he hp
        grind
      · have : a.x = 0 := by grind
        grind

theorem best_reply_face (xs : List (Row R)) (M : R)
    (hx : ∀ a ∈ xs, 0 ≤ a.x) (hv : ∀ a ∈ xs, a.v ≤ M)
    (unit : total xs (fun a => a.x) = 1) :
    total xs (fun a => a.x * a.v) ≤ M ∧
    (total xs (fun a => a.x * a.v) = M ↔ ∀ a ∈ xs, 0 < a.x → a.v = M) := by
  have hb := mixed_bound xs M hx hv
  have hf := face xs M hx hv
  have he : M * total xs (fun a => a.x) = M := by grind
  rw [he] at hb hf
  exact ⟨hb, hf⟩

/- For 1951, use x for old probabilities and y for their update. -/
variable [DecidableLE R]

def g (u : R) (a : Row R) : R := if a.v ≤ u then 0 else a.v - u

def Updated (xs : List (Row R)) (u G : R) : Prop :=
  ∀ a ∈ xs, (1 + G) * a.y = a.x + g u a

omit [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem scalar (u G : R) (a : Row R)
    (h : (1 + G) * a.y = a.x + g u a) :
    (1 + G) * ((a.y - a.x) * a.v) =
    g u a * g u a + u * g u a - G * (a.x * a.v) := by
  unfold g at *
  split at h <;> grind

omit [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem sum_balance (xs : List (Row R)) (u G : R) (h : Updated xs u G) :
    (1 + G) * total xs (fun a => (a.y - a.x) * a.v) =
    total xs (fun a => g u a * g u a) + u * total xs (g u)
      - G * total xs (fun a => a.x * a.v) := by
  induction xs with
  | nil => simp only [total]; grind
  | cons a xs ih =>
    have ha := scalar u G a (h a (by simp))
    have ht := ih (fun b hb => h b (by simp [hb]))
    simp only [total]
    grind

omit [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem sum_of_squares (xs : List (Row R)) (u G : R)
    (hu : u = total xs (fun a => a.x * a.v)) (hG : G = total xs (g u))
    (h : Updated xs u G) :
    (1 + G) * total xs (fun a => (a.y - a.x) * a.v) =
    total xs (fun a => g u a * g u a) := by
  have hh := sum_balance xs u G h
  grind
theorem g_nonneg (u : R) (a : Row R) : 0 ≤ g u a := by
  unfold g
  split <;> grind

theorem sq_nonneg (xs : List (Row R)) (u : R) :
    0 ≤ total xs (fun a => g u a * g u a) := by
  induction xs with
  | nil => simp only [total]; grind
  | cons a xs ih =>
    have ha := OrderedRing.mul_nonneg (g_nonneg u a) (g_nonneg u a)
    simp only [total]
    grind

theorem zero_sq (xs : List (Row R)) (u : R)
    (h : total xs (fun a => g u a * g u a) = 0) :
    ∀ a ∈ xs, a.v ≤ u := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [total] at h
    have ht := sq_nonneg xs u
    have ha := OrderedRing.mul_nonneg (g_nonneg u a) (g_nonneg u a)
    have he : a.v ≤ u := by
      by_cases hc : a.v ≤ u
      · exact hc
      · have hp : 0 < g u a := by unfold g; simp only [if_neg hc]; grind
        have := OrderedRing.mul_pos hp hp
        grind
    have hi := ih (by grind)
    intro b hb
    rcases List.mem_cons.mp hb with hb | hb
    · exact hb.symm ▸ he
    · exact hi b hb

theorem fixed_iff (xs : List (Row R)) (u G : R)
    (hu : u = total xs (fun a => a.x * a.v)) (hG : G = total xs (g u))
    (h : Updated xs u G) :
    (∀ a ∈ xs, a.y = a.x) ↔ (∀ a ∈ xs, a.v ≤ u) := by
  constructor
  · intro fix
    have hz : total xs (fun a => (a.y - a.x) * a.v) = 0 := by
      apply total_zero
      intro a ha
      have := fix a ha
      grind
    apply zero_sq
    have hh := sum_of_squares xs u G hu hG h
    grind
  · intro best
    have hz : ∀ a ∈ xs, g u a = 0 := by
      intro a ha
      exact if_pos (best a ha)
    have ht := total_zero xs (g u) hz
    intro a ha
    have hh := h a ha
    have := hz a ha
    grind

#print axioms best_reply_face
#print axioms sum_of_squares
#print axioms fixed_iff

end Nash