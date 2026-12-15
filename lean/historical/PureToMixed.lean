/-!
# Pure to mixed strategies. Nash 1951, pp. 286-287.

Lean 4.33.1 core only. A profile assigns to each player a list of pairs
(action, weight). The action type can include tags for different players.
Each player's feasible lists may differ. The predicate on lists need only
admit replacing a listed action with the singleton list at weight one.
Thus probabilities, arbitrary real payoffs and arbitrary finite player and
action counts are covered. The proof works over any commutative ring.
The word "linear" here is implemented as the finite barycentric identity.
-/
open Lean.Grind
namespace PureToMixed
variable {R A I : Type} [CommRing R]

abbrev Mix (A R : Type) := List (A × R)
abbrev Profile (I A R : Type) := I → Mix A R

def mean (p : Mix A R) (f : A → R) : R :=
  match p with
  | [] => 0
  | (a,w) :: t => w * f a + mean t f

def vertex (a : A) : Mix A R := [(a,1)]

theorem mean_single (a : A) (f : A → R) :
    mean (vertex a) f = f a := by
  simp only [mean, vertex]
  grind

theorem mean_congr (p : Mix A R) (f g : A → R)
    (h : ∀ a w, (a,w) ∈ p → f a = g a) : mean p f = mean p g := by
  induction p with
  | nil => rfl
  | cons aw t ih =>
    obtain ⟨a,w⟩ := aw
    have hh := h a w (by simp)
    have ht := ih fun b v hb => h b v (by simp [hb])
    simp only [mean, hh, ht]

theorem mean_zero (p : Mix A R) : mean p (fun _ => 0) = 0 := by
  induction p with
  | nil => rfl
  | cons aw t ih =>
    obtain ⟨a,w⟩ := aw
    simp only [mean]
    grind

theorem mean_add (p : Mix A R) (c : R) (f g : A → R) :
    mean p (fun a => c * f a + g a) = c * mean p f + mean p g := by
  induction p with
  | nil => simp only [mean]; grind
  | cons aw t ih =>
    obtain ⟨a,w⟩ := aw
    simp only [mean]
    grind

theorem exchange (p q : Mix A R) (f : A → A → R) :
    mean p (fun a => mean q (f a)) = mean q (fun b => mean p (fun a => f a b)) := by
  induction p with
  | nil => simp only [mean, mean_zero]
  | cons aw t ih =>
    obtain ⟨a,w⟩ := aw
    simp only [mean]
    rw [ih, mean_add]

variable [DecidableEq I]

def put (x : Profile I A R) (i : I) (a : A) : Profile I A R :=
  fun j => if j = i then vertex a else x j

def expand (i : I) (f : Profile I A R → R) (x : Profile I A R) : R :=
  mean (x i) (fun a => f (put x i a))

def productLift (todo : List I) (f : Profile I A R → R) : Profile I A R → R :=
  match todo with
  | [] => f
  | i :: rest => expand i (productLift rest f)

theorem expand_vertex (i : I) (f : Profile I A R → R) (x : Profile I A R)
    (h : ∃ a, x i = vertex a) : expand i f x = f x := by
  obtain ⟨a,ha⟩ := h
  have he : put x i a = x := by
    funext j
    by_cases hji : j = i
    · subst j; simp [put,ha]
    · simp [put,hji]
  unfold expand
  rw [ha, mean_single, he]

theorem expand_twice (i : I) (f : Profile I A R → R) :
    expand i (expand i f) = expand i f := by
  funext x
  unfold expand
  apply mean_congr
  intro a _ _
  exact expand_vertex i f (put x i a) ⟨a, by simp [put]⟩

theorem expand_exchange (i j : I) (f : Profile I A R → R) :
    expand i (expand j f) = expand j (expand i f) := by
  by_cases h : i = j
  · subst j; rfl
  have swap (x : Profile I A R) (a b : A) :
      put (put x i a) j b = put (put x j b) i a := by
    funext k
    unfold put
    split <;> split <;> grind
  funext x
  have hj (a : A) : put x i a j = x j := by simp [put, Ne.symm h]
  have hi (b : A) : put x j b i = x i := by simp [put, h]
  simp only [expand, hj, hi, swap]
  exact exchange (x i) (x j) (fun a b => f (put (put x j b) i a))

theorem lift_expands (todo : List I) (f : Profile I A R → R) (i : I) (hi : i ∈ todo) :
    expand i (productLift todo f) = productLift todo f := by
  induction todo with
  | nil => simp at hi
  | cons j t ih =>
    simp only [productLift]
    rcases List.mem_cons.mp hi with h | h
    · subst j; exact expand_twice i _
    · rw [expand_exchange i j, ih h]

def Pure (x : Profile I A R) : Prop := ∀ i, ∃ a, x i = vertex a

theorem lift_agrees (todo : List I) (f : Profile I A R → R) (x : Profile I A R)
    (hx : Pure x) : productLift todo f x = f x := by
  induction todo with
  | nil => rfl
  | cons j t ih => rw [productLift, expand_vertex j _ x (hx j), ih]

/- Validity is imposed only on the input lists for a particular game.
   A player may have a different allowed set of actions from any other.
   For a usual game, Allowed i p says that p represents a distribution
   over i's actions. Use singleton lists with weight one for pure play. -/

def Legal (Allowed : I → Mix A R → Prop) (x : Profile I A R) : Prop :=
  ∀ i, Allowed i (x i)

def VertexClosed (Allowed : I → Mix A R → Prop) : Prop :=
  ∀ i p a w, Allowed i p → (a,w) ∈ p → Allowed i (vertex a)

def Extends (Allowed : I → Mix A R → Prop) (f F : Profile I A R → R) : Prop :=
  (∀ x, Legal Allowed x → Pure x → F x = f x) ∧
  (∀ x, Legal Allowed x → ∀ i, F x = expand i F x)

/- The function f supplies a pure payoff table. Values of f on
   non-vertex profiles are arbitrary. Expansion forgets them. -/
theorem existence (Allowed : I → Mix A R → Prop) (f : Profile I A R → R)
    (players : List I) (all : ∀ i, i ∈ players) :
    Extends Allowed f (productLift players f) := by
  constructor
  · exact fun x _ hp => lift_agrees players f x hp
  · intro x _ i
    rw [lift_expands players f i (all i)]

theorem determined (Allowed : I → Mix A R → Prop) (hc : VertexClosed Allowed)
    (f F : Profile I A R → R) (hF : Extends Allowed f F)
    (todo : List I) (x : Profile I A R) (hx : Legal Allowed x)
    (cover : ∀ j, j ∈ todo ∨ ∃ a, x j = vertex a) :
    F x = productLift todo f x := by
  induction todo generalizing x with
  | nil =>
    have pure : Pure x := by
      intro j
      exact (cover j).resolve_left (by simp)
    exact hF.1 x hx pure
  | cons i rest ih =>
    rw [hF.2 x hx i]
    simp only [productLift, expand]
    apply mean_congr
    intro a w ha
    apply ih
    · intro j
      by_cases h : j = i
      · subst j
        simpa [put] using hc i (x i) a w (hx i) ha
      · simpa [put,h] using hx j
    · intro j
      by_cases h : j = i
      · exact Or.inr ⟨a, by simp [put,h]⟩
      · rcases cover j with hin | hp
        · exact Or.inl ((List.mem_cons.mp hin).resolve_left h)
        · exact Or.inr (by simpa [put,h] using hp)

theorem uniqueness (Allowed : I → Mix A R → Prop) (hc : VertexClosed Allowed)
    (f F G : Profile I A R → R) (hF : Extends Allowed f F) (hG : Extends Allowed f G)
    (players : List I) (all : ∀ i, i ∈ players)
    (x : Profile I A R) (hx : Legal Allowed x) : F x = G x := by
  exact (determined Allowed hc f F hF players x hx (fun i => Or.inl (all i))).trans
    (determined Allowed hc f G hG players x hx (fun i => Or.inl (all i))).symm

#print axioms existence
#print axioms determined
#print axioms uniqueness
end PureToMixed
