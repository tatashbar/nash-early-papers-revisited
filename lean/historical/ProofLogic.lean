/-
Inference checks for Nash's original proof paragraphs, Lean 4.33.1 core.
No existence theorem, alternative existence proof or equilibrium oracle is used.
See the README for the interpretation and the unformalized topology.
-/
open Std Lean.Grind
namespace ProofLogic
set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R]
structure Move (R : Type) where
  id : Nat -- give each pure action a distinct index
  v : R    -- payoff against the old opponents
  x : R    -- current weight
  y : R    -- updated weight

def total {A : Type} (L : List A) (f : A → R) : R :=
  match L with
  | [] => 0
  | a :: tail => f a + total tail f

theorem zero_total {A : Type} (L : List A) (f : A → R)
    (h : ∀ a ∈ L, f a = 0) : total L f = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    simp only [total]
    grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

def Prob (L : List (Move R)) (w : Move R → R) : Prop :=
  (∀ a ∈ L, 0 ≤ w a) ∧ total L w = 1

def pay (L : List (Move R)) (w : Move R → R) : R :=
  total L (fun a => w a * a.v)

-- The menu is finite. The predicate restricts consideration to eligible moves.
theorem maximum_on {A : Type} (L : List A) (v : A → R) (p : A → Prop)
    (hne : ∃ a ∈ L, p a) :
    ∃ a ∈ L, p a ∧ ∀ b ∈ L, p b → v b ≤ v a := by
  induction L with
  | nil => simp at hne
  | cons a L ih =>
    by_cases h : ∃ b ∈ L, p b
    · obtain ⟨b,hb,pb,top⟩ := ih h
      by_cases ha : p a ∧ v b ≤ v a
      · refine ⟨a, by simp, ha.1, ?_⟩
        intro z hz pz
        rcases List.mem_cons.mp hz with hz | hz
        · subst z; grind
        · have := top z hz pz
          grind
      · refine ⟨b,by simp [hb],pb,?_⟩
        intro z hz pz
        rcases List.mem_cons.mp hz with hz | hz
        · subst z; grind
        · exact top z hz pz
    · have pa : p a := by
        obtain ⟨z,hz,pz⟩ := hne
        rcases List.mem_cons.mp hz with hz | hz
        · subst z; exact pz
        · exact False.elim (h ⟨z,hz,pz⟩)
      refine ⟨a,by simp,pa,?_⟩
      intro z hz pz
      rcases List.mem_cons.mp hz with hz | hz
      · subst z; grind
      · exact False.elim (h ⟨z,hz,pz⟩)

-- Both weighted bounds, using only the positive-weight part of the menu.
theorem bounds (L : List (Move R)) (w : Move R → R) (m M : R)
    (hw : ∀ a ∈ L, 0 ≤ w a)
    (h : ∀ a ∈ L, 0 < w a → m ≤ a.v ∧ a.v ≤ M) :
    m * total L w ≤ pay L w ∧ pay L w ≤ M * total L w := by
  unfold pay
  induction L with
  | nil => simp only [total]; grind
  | cons a L ih =>
    have ht := ih (fun b hb => hw b (by simp [hb])) (fun b hb => h b (by simp [hb]))
    have ha := hw a (by simp)
    simp only [total]
    by_cases hp : 0 < w a
    · have hb := h a (by simp) hp
      have lo := OrderedRing.mul_nonneg ha (show 0 ≤ a.v - m by grind)
      have hi := OrderedRing.mul_nonneg ha (show 0 ≤ M - a.v by grind)
      grind
    · have : w a = 0 := by grind
      rw [this]
      grind

theorem positive_used (L : List (Move R)) (p : Prob L Move.x) :
    ∃ a ∈ L, 0 < a.x := by
  have hn := p.1
  have hs := p.2
  apply Classical.byContradiction
  intro empty
  have z := zero_total L Move.x (by
    intro a ha
    have h1 := hn a ha
    have h2 : ¬ 0 < a.x := fun h => empty ⟨a,ha,h⟩
    grind)
  grind

-- PNAS, p. 49: at a FIXED input, there is a maximizing pure reply.
theorem pure_reply (L : List (Move R)) (hne : ∃ a, a ∈ L) :
    ∃ a ∈ L, (∀ b ∈ L, b.v ≤ a.v) ∧ (∀ w, Prob L w → pay L w ≤ a.v) := by
  obtain ⟨b,hb⟩ := hne
  obtain ⟨hi,hiL,_,upper⟩ := maximum_on L Move.v (fun _ => True) ⟨b,hb,trivial⟩
  obtain ⟨lo,loL,_,lower⟩ := maximum_on L (fun a => -a.v) (fun _ => True) ⟨b,hb,trivial⟩
  refine ⟨hi,hiL,fun z hz => upper z hz trivial,?_⟩
  intro w hw
  have h := bounds L w lo.v hi.v hw.1 (by
    intro z hz _
    have h1 := upper z hz trivial
    have h2 := lower z hz trivial
    grind)
  rw [hw.2] at h
  grind

-- This conclusion has a separate output reply for each INPUT.
-- The input stays in the payoff entries. There is no self-reply assumption.
theorem simultaneous_replies {X I : Type} (menu : X → I → List (Move R))
    (hne : ∀ s i, ∃ a, a ∈ menu s i) :
    ∀ s, ∃ reply : I → Move R, ∀ i,
      reply i ∈ menu s i ∧ (∀ w, Prob (menu s i) w → pay (menu s i) w ≤ (reply i).v) := by
  intro s
  have h := fun i => pure_reply (menu s i) (hne s i)
  refine ⟨fun i => Classical.choose (h i),?_⟩
  intro i
  have hi := Classical.choose_spec (h i)
  exact ⟨hi.1, hi.2.2⟩


-- Annals, p. 288. Choose a minimum on the SUPPORT, not the whole menu.
theorem least_used (L : List (Move R)) (p : Prob L Move.x) :
    ∃ a ∈ L, 0 < a.x ∧ (∀ b ∈ L, 0 < b.x → a.v ≤ b.v) ∧ a.v ≤ pay L Move.x := by
  have hp := positive_used L p
  obtain ⟨a,ha,pa,lo⟩ := maximum_on L (fun z => -z.v) (fun z => 0 < z.x) hp
  obtain ⟨b,hb,_,hi⟩ := maximum_on L Move.v (fun z => 0 < z.x) hp
  have minH : ∀ z ∈ L, 0 < z.x → a.v ≤ z.v := by
    intro z hz h
    have := lo z hz h
    grind
  have low := (bounds L Move.x a.v b.v p.1 (fun z hz h => ⟨minH z hz h,hi z hz h⟩)).1
  rw [p.2] at low
  exact ⟨a,ha,pa,minH,by grind⟩

variable [DecidableLE R]

def gain (u : R) (a : Move R) : R := if a.v ≤ u then 0 else a.v - u
theorem gain_nonneg (u : R) (a : Move R) : 0 ≤ gain u a := by
  unfold gain
  split <;> grind

theorem gain_total (L : List (Move R)) (u : R) : 0 ≤ total L (gain u) := by
  induction L with
  | nil => simp only [total]; grind
  | cons a L ih =>
    have := gain_nonneg u a
    simp only [total]
    grind

theorem gain_zero (L : List (Move R)) (u : R) (z : total L (gain u) = 0) :
    ∀ a ∈ L, a.v ≤ u := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [total] at z
    have hn := gain_nonneg u a
    have ht := gain_total L u
    have he : gain u a = 0 := by grind
    have hle : a.v ≤ u := by
      unfold gain at he
      split at he <;> grind
    have tail := ih (by grind)
    intro b hb
    rcases List.mem_cons.mp hb with hb | hb
    · subst b; exact hle
    · exact tail b hb

-- The normalization equation is written after clearing its positive denominator.
theorem fixed_to_pure (L : List (Move R)) (p : Prob L Move.x) (u G : R)
    (hu : u = pay L Move.x) (hG : G = total L (gain u))
    (adj : ∀ a ∈ L, (1+G)*a.y = a.x + gain u a)
    (fix : ∀ a ∈ L, a.y = a.x) : ∀ a ∈ L, a.v ≤ u := by
  obtain ⟨a,ha,pa,_,le⟩ := least_used L p
  have gz : gain u a = 0 := if_pos (by grind)
  have hv := fix a ha
  have ht := adj a ha
  rw [hv,gz] at ht
  have ge := gain_total L u
  have eq : G = 0 := by
    by_cases h : G = 0
    · exact h
    have hp : 0 < G := by grind
    have := OrderedRing.mul_pos hp pa
    grind
  exact gain_zero L u (by grind)

theorem fixed_to_mixed (L : List (Move R)) (p : Prob L Move.x) (u G : R)
    (hu : u = pay L Move.x) (hG : G = total L (gain u))
    (adj : ∀ a ∈ L, (1+G)*a.y = a.x + gain u a)
    (fix : ∀ a ∈ L, a.y = a.x) : ∀ w, Prob L w → pay L w ≤ u := by
  obtain ⟨a,ha,_⟩ := positive_used L p
  obtain ⟨m,hm,_,best⟩ := pure_reply L ⟨a,ha⟩
  have mh := fixed_to_pure L p u G hu hG adj fix m hm
  intro w hw
  have := best w hw
  grind


def Tail (p : Nat → Prop) : Prop := ∃ N, ∀ k, N ≤ k → p k

-- PNAS graph argument for any one fixed player and deviation.
-- d is the deviation payoff minus the reply payoff. Only one side of convergence is needed.
theorem closed_inequality (d : Nat → R) (limit : R)
    (all : ∀ k, d k ≤ 0)
    (converges : ∀ e, 0 < e → Tail (fun n => limit - d n < e)) : limit ≤ 0 := by
  by_cases hp : 0 < limit
  · obtain ⟨n,h⟩ := converges limit hp
    have h1 := h n (by omega)
    have h2 := all n
    grind
  · grind

-- Dissertation. A subsequence of the cutoffs retains the original tail bound.
theorem tail_subseq (sel : Nat → Nat) (inc : ∀ n, sel n < sel (n+1))
    (p : Nat → Prop) (h : Tail p) : Tail (fun n => p (sel n)) := by
  have dom : ∀ n, n ≤ sel n := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      have := inc n
      omega
  obtain ⟨N,hN⟩ := h
  exact ⟨N,fun n hn => hN _ (Nat.le_trans hn (dom n))⟩

-- cutoff k represents 1/(k+1). gap n and weight n refer to a SINGLE action
-- along the selected profiles. e is half of Nash's epsilon. The last two
-- premises describe the positive normalizer and fixed-coordinate identity.
theorem thesis_tail (gap cutoff weight denom : Nat → R) (δ e : R)
    (sel : Nat → Nat) (inc : ∀ n, sel n < sel (n+1)) (margin : e+e < δ)
    (near : Tail (fun n => δ-gap n < e)) (decay : Tail (fun k => cutoff k < e))
    (used : Tail (fun n => 0 < weight n)) (pos : ∀ n, 0 < denom n)
    (fixed : ∀ n, denom n * weight n =
      if cutoff (sel n) ≤ gap n then 0 else cutoff (sel n) - gap n) : False := by
  obtain ⟨a,ha⟩ := tail_subseq sel inc _ decay
  obtain ⟨b,hb⟩ := near
  obtain ⟨c,hc⟩ := used
  let n := a+b+c
  have h1 := ha n (by omega)
  have h2 := hb n (by omega)
  have h3 := hc n (by omega)
  have bound : cutoff (sel n) ≤ gap n := by grind
  have eq := fixed n
  rw [if_pos bound] at eq
  have := OrderedRing.mul_pos (pos n) h3
  grind

#print axioms simultaneous_replies
#print axioms closed_inequality
#print axioms least_used
#print axioms fixed_to_pure
#print axioms fixed_to_mixed
#print axioms thesis_tail

end ProofLogic

