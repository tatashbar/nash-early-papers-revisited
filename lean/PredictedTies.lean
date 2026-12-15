import Std

/- A profile specifies the actions used by each player. In a finite mixed
   game these are the actions with positive probability. V gives the true
   payoff of each pure action against the opponents at the stated profile.
   The arguments allow different action sets for different players. -/

namespace Origin

variable {I X W : Type} {A : I → Type} [LE W]
variable (V : (i : I) → A i → X → W)
variable (Uses : (i : I) → A i → X → Prop)

def NE (x : X) : Prop :=
  ∀ (i : I) (a : A i), Uses i a x → ∀ b : A i, V i b x ≤ V i a x

def Scores (x : X) : (i : I) → A i → W :=
  fun i a => V i a x

def Optimal (x : X) (m : (i : I) → A i → W) : Prop :=
  ∀ (i : I) (a : A i), Uses i a x → ∀ b : A i, m i b ≤ m i a

def Full (x : X) : Prop :=
  ∀ (i : I) (a : A i), Uses i a x

def Tied (x : X) : Prop :=
  ∀ (i : I) (a b : A i), V i a x = V i b x

/- Correct scores together with optimization characterize equilibrium. -/
theorem exact_optimal_iff_NE (x : X) :
    (∃ m : (i : I) → A i → W,
      (∀ i a, m i a = V i a x) ∧ Optimal Uses x m) ↔ NE V Uses x := by
  constructor
  · rintro ⟨m, hm, ho⟩ i a ha b
    rw [← hm i b, ← hm i a]
    exact ho i a ha b
  · intro hn
    exact ⟨Scores V x, fun _ _ => rfl, hn⟩

variable {e : X}

/- Full support makes optimization against these fixed scores automatic.
   This implication already holds without uniqueness. -/
theorem optimal_everywhere (he : NE V Uses e) (hf : Full Uses e) (x : X) :
    Optimal Uses x (Scores V e) := by
  intro i a _ b
  exact he i a (hf i a) b

/- With uniqueness, accuracy of the fixed scores singles out e. -/
theorem agreement_iff_eq (he : NE V Uses e) (hf : Full Uses e)
    (hu : ∀ y, NE V Uses y → y = e) (x : X) :
    Scores V x = Scores V e ↔ x = e := by
  constructor
  · intro h
    apply hu
    change Optimal Uses x (Scores V x)
    rw [h]
    exact optimal_everywhere V Uses he hf x
  · intro h
    rw [h]

/- Even retaining just the ties suffices. The only order laws needed for
   the equality formulation are reflexivity and antisymmetry. -/
theorem tied_iff_eq (le_self : ∀ u : W, u ≤ u)
    (antisymm : ∀ u v : W, u ≤ v → v ≤ u → u = v)
    (he : NE V Uses e) (hf : Full Uses e)
    (hu : ∀ y, NE V Uses y → y = e) (x : X) :
    Tied V x ↔ x = e := by
  constructor
  · intro h
    apply hu
    intro i a _ b
    rw [h i b a]
    exact le_self _
  · intro h
    subst x
    intro i a b
    exact antisymm _ _ (he i b (hf i b) a) (he i a (hf i a) b)

#print axioms exact_optimal_iff_NE
#print axioms optimal_everywhere
#print axioms agreement_iff_eq
#print axioms tied_iff_eq

end Origin
