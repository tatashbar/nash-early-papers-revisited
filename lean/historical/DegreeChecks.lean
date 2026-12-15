import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/- A label records a coordinate index and a sign bit. The threshold
   1 / card is uniform on the unit L1 sphere. No unique maximizing
   coordinate and no continuous labeling are required. -/
noncomputable section
namespace DegreeCheck

variable {ι : Type} [Fintype ι] [Nonempty ι]

def significant (r : ℝ) (v : ι → ℝ) (i : ι) (s : Bool) : Prop :=
  if s then r ≤ v i else v i ≤ -r

theorem signed_coordinate (v : ι → ℝ) (unit : ∑ i, |v i| = 1) :
    ∃ i : ι, ∃ s : Bool, significant (1 / (Fintype.card ι : ℝ)) v i s := by
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_max_image Finset.univ (fun j => |v j|) Finset.univ_nonempty
  have h : 1 ≤ (Fintype.card ι : ℝ) * |v i| := by
    calc
      1 = ∑ j, |v j| := unit.symm
      _ ≤ ∑ _j : ι, |v i| := Finset.sum_le_sum hi
      _ = (Fintype.card ι : ℝ) * |v i| := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have bound : 1 / (Fintype.card ι : ℝ) ≤ |v i| := by
    apply (div_le_iff₀ hc).mpr
    rwa [mul_comm]
  rcases le_or_gt 0 (v i) with pos | neg
  · rw [abs_of_nonneg pos] at bound
    exact ⟨i, true, bound⟩
  · rw [abs_of_neg neg] at bound
    exact ⟨i, false, by change v i ≤ -(1 / (Fintype.card ι : ℝ)); linarith⟩


variable {X : Type} [MetricSpace X] [CompactSpace X]

omit [Nonempty ι] in
theorem uniform_label_gap (H : X → ι → ℝ) (hH : Continuous H)
    (r : ℝ) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : X, dist x y < δ →
    ∀ i s t, significant r (H x) i s → significant r (H y) i t → s = t := by
  have uc : UniformContinuous H := CompactSpace.uniformContinuous_of_continuous hH
  obtain ⟨δ, hδ, bound⟩ := Metric.uniformContinuous_iff.mp uc (r+r) (add_pos hr hr)
  refine ⟨δ, hδ, ?_⟩
  intro x y hxy i s t hx hy
  have coord := (dist_le_pi_dist (H x) (H y) i).trans_lt (bound hxy)
  rw [Real.dist_eq, abs_lt] at coord
  cases s <;> cases t <;> simp [significant] at hx hy ⊢ <;> linarith


-- x,y can be vertices of the same simplex at two adjacent times.
-- The two label choices can be independent, including at tied coordinates.
theorem mesh_labeling (H : X → ι → ℝ) (hH : Continuous H)
    (unit : ∀ x, ∑ i, |H x i| = 1) :
    ∃ δ : ℝ, 0 < δ ∧
      (∃ L : X → ι × Bool, ∀ x,
          significant (1 / (Fintype.card ι : ℝ)) (H x) (L x).1 (L x).2) ∧
      ∀ x y : X, dist x y < δ → ∀ i s t,
        significant (1 / (Fintype.card ι : ℝ)) (H x) i s →
        significant (1 / (Fintype.card ι : ℝ)) (H y) i t → s = t := by
  have hc : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨δ, hd, bound⟩ := uniform_label_gap H hH _ (one_div_pos.mpr hc)
  choose i s hi using fun x => signed_coordinate (H x) (unit x)
  exact ⟨δ, hd, ⟨fun x => (i x, s x), hi⟩, bound⟩

-- Even the union of all tied labels in one small cell lies in one
-- target facet. A facet chooses one sign for each coordinate.
omit [Nonempty ι] in
theorem fits_facet (H : X → ι → ℝ) (hH : Continuous H)
    (r : ℝ) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ C : Set X, (∀ x ∈ C, ∀ y ∈ C, dist x y < δ) →
      ∃ b : ι → Bool, ∀ x ∈ C, ∀ i s, significant r (H x) i s → b i = s := by
  classical
  obtain ⟨δ, hd, h⟩ := uniform_label_gap H hH r hr
  refine ⟨δ, hd, ?_⟩
  intro C hC
  let P := fun i => ∃ x ∈ C, significant r (H x) i true
  refine ⟨fun i => if P i then true else false, ?_⟩
  intro x hx i s hs
  change (if P i then true else false) = s
  by_cases hp : P i
  · rw [if_pos hp]
    obtain ⟨y, hy, ht⟩ := hp
    exact h y x (hC y hy x hx) i true s ht hs
  · rw [if_neg hp]
    cases s with
    | false => rfl
    | true => exact (hp ⟨x, hx, hs⟩).elim

#print axioms fits_facet
#print axioms signed_coordinate
#print axioms uniform_label_gap
#print axioms mesh_labeling
end DegreeCheck
end

/- Signed facet counts for the boundary of a cross-polytope.
No continuous degree, topological fixed point, or equilibrium theorem is imported as a premise.
The finite source is assumed to satisfy the boundary cancellation identity specified below. -/
namespace DegreeCheck
open Matrix
variable {I V C : Type} [Fintype I] [DecidableEq I]
set_option linter.unusedSectionVars false

def col (s : I → Bool) (v : I × Bool) (i : I) : ℤ :=
  if i = v.1 ∧ s i = v.2 then 1 else 0

def hit (s : I → Bool) (v : I → I × Bool) : Matrix I I ℤ :=
  Matrix.of (fun i k => col s (v k) i)

def Good (v : I → I × Bool) : Prop :=
  ∀ a b, (v a).1 = (v b).1 → (v a).2 = (v b).2


-- The all-ones row tests an oriented codimension-one face by cofactor expansion.
theorem edge_det (s t : I → Bool) (j : I) (hst : ∀ i, i ≠ j → s i = t i)
    (hne : s j ≠ t j) (v : I → I × Bool) (good : Good v) :
    ((hit s v).updateRow j (fun _ => 1)).det = (hit s v).det + (hit t v).det := by
  have other (i : I) (hi : i ≠ j) (k : I) : hit s v i k = hit t v i k := by
    simp [hit, col, hst i hi]
  by_cases hb : ∃ k, (v k).1 ≠ j ∧ s (v k).1 ≠ (v k).2
  · obtain ⟨k,hk,hbad⟩ := hb
    have z (a : I) : hit s v (v k).1 a = 0 := by
      change col s (v a) (v k).1 = 0
      apply if_neg
      intro h
      exact hbad (h.2.trans (good k a h.1).symm)
    have zt (a : I) : hit t v (v k).1 a = 0 := by rw [← other _ hk, z]
    have zr (a : I) : (hit s v).updateRow j (fun _ => 1) (v k).1 a = 0 := by
      rw [Matrix.updateRow_ne hk, z]
    rw [Matrix.det_eq_zero_of_row_eq_zero _ zr, Matrix.det_eq_zero_of_row_eq_zero _ z,
        Matrix.det_eq_zero_of_row_eq_zero _ zt, add_zero]
  · let R := hit s v
    have same : R.updateRow j (hit t v j) = hit t v := by
      ext i k
      by_cases hi : i = j
      · subst i; simp
      · rw [Matrix.updateRow_ne hi]
        exact other _ hi _
    have all : (fun _ : I => (1:ℤ)) = (∑ i, (1:ℤ) • R i) + hit t v j := by
      funext k
      simp only [Pi.add_apply, one_smul]
      change (1:ℤ) = (∑ i : I, (fun t : I => R i t)) k + hit t v j k
      rw [Finset.sum_apply]
      have single : ∑ i, R i k = R (v k).1 k := by
        apply Finset.sum_eq_single_of_mem (v k).1 (Finset.mem_univ _)
        intro i _ hi
        simp [R, hit, col, hi]
      rw [single]
      by_cases h : (v k).1 = j
      · have e : (v k).2 = s j ∨ (v k).2 = t j := by
          revert hne
          cases (v k).2 <;> cases s j <;> cases t j <;> simp
        rcases e with he | he
        · simp [R, hit, col, h, he, Ne.symm hne]
        · simp [R, hit, col, h, he, hne]
      · have hsk : s (v k).1 = (v k).2 := by
          by_contra hne'
          exact hb ⟨k,h,hne'⟩
        simp [R, hit, col, hsk, Ne.symm h]
    change (R.updateRow j _).det = R.det + _
    rw [all, Matrix.det_updateRow_add, same, Matrix.det_updateRow_sum R j (fun _ => 1),
        one_smul]


variable [Fintype C]

-- Each oriented facet is an ordered list indexed by I. Weight records its
-- orientation. A closed triangulation has cancelling oriented ridges.
structure Source (C V I : Type) where
  vertex : C → I → V
  weight : C → ℤ

def Closed (P : Source C V I) : Prop :=
  ∀ (u : V → I → ℤ) (j : I),
    ∑ c, P.weight c * ((Matrix.of (fun i k => u (P.vertex c k) i)).updateRow j (fun _ => 1)).det = 0

def Legal (P : Source C V I) (L : V → I × Bool) : Prop :=
  ∀ c, Good (L ∘ P.vertex c)

def rawCount (P : Source C V I) (L : V → I × Bool) (s : I → Bool) : ℤ :=
  ∑ c, P.weight c * (hit s (L ∘ P.vertex c)).det

def direction (b : Bool) : ℤ := if b then 1 else -1

def oriented (P : Source C V I) (L : V → I × Bool) (s : I → Bool) : ℤ :=
  (∏ i, direction (s i)) * rawCount P L s

theorem neighbors (P : Source C V I) (boundary : Closed P)
    (L : V → I × Bool) (leg : Legal P L)
    (s t : I → Bool) (j : I) (same : ∀ i, i ≠ j → s i = t i) :
    oriented P L s = oriented P L t := by
  by_cases e : s j = t j
  · have eq : s = t := by
      funext i
      by_cases hi : i = j
      · subst i; exact e
      · exact same i hi
    rw [eq]
  have canc : rawCount P L s + rawCount P L t = 0 := by
    unfold rawCount
    rw [← Finset.sum_add_distrib]
    have h := boundary (fun v => col s (L v)) j
    refine Eq.trans (Finset.sum_congr rfl ?_) h
    intro c _
    rw [← mul_add, ← edge_det s t j same e _ (leg c)]
    rfl
  have neg : direction (s j) = -direction (t j) := by
    revert e
    cases s j <;> cases t j <;> simp [direction]
  have off : (∏ i ∈ Finset.univ.erase j, direction (s i)) =
      (∏ i ∈ Finset.univ.erase j, direction (t i)) :=
    Finset.prod_congr rfl fun i hi => congrArg direction (same i (Finset.mem_erase.mp hi).1)
  unfold oriented
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j),
      ← Finset.prod_erase_mul Finset.univ (fun i => direction (t i)) (Finset.mem_univ j),
      off, neg, eq_neg_of_add_eq_zero_left canc]
  simp

theorem constant_count (P : Source C V I) (boundary : Closed P)
    (L : V → I × Bool) (leg : Legal P L) (s t : I → Bool) :
    oriented P L s = oriented P L t := by
  let paint := fun (U : Finset I) (i : I) => if i ∈ U then t i else s i
  have all (U : Finset I) : oriented P L s = oriented P L (paint U) := by
    induction U using Finset.induction_on with
    | empty => simp [paint]
    | @insert a U _ ih =>
      refine ih.trans (neighbors P boundary L leg _ _ a ?_)
      intro i hi
      simp [paint,hi]
  simpa [paint] using all Finset.univ

-- A common target facet can omit BOTH labels of the changed vertex.
theorem single_change (P : Source C V I) (boundary : Closed P)
    (L M : V → I × Bool) (hL : Legal P L) (hM : Legal P M)
    (v : V) (outside : ∀ u, u ≠ v → L u = M u)
    (compat : (L v).1 = (M v).1 → (L v).2 = (M v).2) (s : I → Bool) :
    oriented P L s = oriented P M s := by
  let t := fun i => if i = (L v).1 then !(L v).2 else !(M v).2
  have colEq (u : V) (i : I) : col t (L u) i = col t (M u) i := by
    by_cases hu : u = v
    · subst u
      have hl : t (L v).1 ≠ (L v).2 := by simp [t]
      have hm : t (M v).1 ≠ (M v).2 := by
        by_cases h : (M v).1 = (L v).1
        · have hh := compat h.symm
          simp [t,h,hh]
        · simp [t,h]
      unfold col
      rw [if_neg, if_neg]
      · intro h; exact hm (h.1 ▸ h.2)
      · intro h; exact hl (h.1 ▸ h.2)
    · rw [outside u hu]
  have mat (c : C) : hit t (L ∘ P.vertex c) = hit t (M ∘ P.vertex c) := by
    ext i k
    exact colEq (P.vertex c k) i
  refine (constant_count P boundary L hL s t).trans (Eq.trans ?_
    (constant_count P boundary M hM t s))
  simp only [oriented, rawCount, mat]

#print axioms edge_det
#print axioms constant_count
#print axioms single_change

-- Choose a uniform smallness threshold from continuity, not from a
-- presumed homotopy-invariance statement. A prism consists of two
-- samples of each source cell. The hypothesis below controls their union.
theorem local_invariance [Nonempty I] [Fintype V]
    {X : Type} [MetricSpace X] [CompactSpace X] (H : X → I → ℝ)
    (hc : Continuous H) (unit : ∀ x, ∑ i, |H x i| = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ L : X → I × Bool,
      (∀ x, significant (1 / (Fintype.card I : ℝ)) (H x) (L x).1 (L x).2) ∧
      ∀ (P : Source C V I), Closed P → ∀ (x y : V → X),
      (∀ v, dist (x v) (y v) < δ) →
      (∀ z : V → X, (∀ v, z v = x v ∨ z v = y v) →
        ∀ c a b, dist (z (P.vertex c a)) (z (P.vertex c b)) < δ) →
      ∀ s, oriented P (L ∘ x) s = oriented P (L ∘ y) s := by
  classical
  obtain ⟨δ,hδ,⟨L,hL⟩,gap⟩ := mesh_labeling H hc unit
  refine ⟨δ,hδ,L,hL,?_⟩
  intro P hp x y hv cell s
  have agree (a b : X) (d : dist a b < δ) (eq : (L a).1 = (L b).1) :
      (L a).2 = (L b).2 := by
    have ha := hL a
    rw [eq] at ha
    exact gap a b d _ _ _ ha (hL b)
  let z := fun (T : Finset V) (v : V) => if v ∈ T then y v else x v
  have hz (T : Finset V) (v : V) : z T v = x v ∨ z T v = y v := by
    by_cases h : v ∈ T <;> simp [z,h]
  have ok (T : Finset V) : Legal P (L ∘ z T) := by
    intro c a b e
    exact agree _ _ (cell (z T) (hz T) c a b) e
  have every (T : Finset V) : oriented P (L ∘ x) s = oriented P (L ∘ z T) s := by
    induction T using Finset.induction_on with
    | empty => simp [z]
    | @insert v T h ih =>
      refine ih.trans (single_change P hp _ _ (ok T) (ok (insert v T)) v ?_ ?_ s)
      · intro u hu
        simp [z,hu]
      · simpa [z,h] using agree (x v) (y v) (hv v)
  simpa [z] using every Finset.univ


-- In the last barycentric subdivision, order the vertices of a flag by
-- dimension. Across a ridge, every slot but the missing rank is identical,
-- and orientations are opposite. This implies the determinant identity.
theorem closed_of_pairs {n : ℕ} (P : Source C V (Fin (n+1)))
    (pair : ∀ k : Fin (n+1), ∃ swap : C ≃ C,
      ∀ c, P.weight (swap c) = -P.weight c ∧
        ∀ j, j ≠ k → P.vertex (swap c) j = P.vertex c j) : Closed P := by
  intro u i
  let A := fun c => (Matrix.of (fun j l => u (P.vertex c l) j)).updateRow i (fun _ => (1:ℤ))
  let val := fun (k : Fin (n+1)) (c : C) => P.weight c *
    ((-1:ℤ) ^ (i.val+k.val) * (A c) i k * ((A c).submatrix i.succAbove k.succAbove).det)
  have zero (k : Fin (n+1)) : ∑ c, val k c = 0 := by
    obtain ⟨swap,p⟩ := pair k
    have neg (c : C) : val k (swap c) = -val k c := by
      have eq : (A (swap c)).submatrix i.succAbove k.succAbove =
          (A c).submatrix i.succAbove k.succAbove := by
        ext j l
        simp only [A, Matrix.submatrix_apply, Matrix.updateRow_ne (Fin.succAbove_ne i j),
          Matrix.of_apply, (p c).2 _ (Fin.succAbove_ne k l)]
      have same (d : C) : A d i k = 1 := by simp [A]
      unfold val
      rw [eq, (p c).1, same, same, neg_mul]
    have sum := Equiv.sum_comp swap (val k)
    simp only [neg, Finset.sum_neg_distrib] at sum
    linarith
  change ∑ c, P.weight c * (A c).det = 0
  calc
    _ = ∑ c, ∑ k, val k c := by
      apply Finset.sum_congr rfl
      intro c _
      rw [Matrix.det_succ_row (A c) i, Finset.mul_sum]
    _ = 0 := by rw [Finset.sum_comm]; exact Finset.sum_eq_zero (fun k _ => zero k)

-- Negating every label gives the dimension-dependent orientation sign.
theorem antipodal_sign (P : Source C V I) (boundary : Closed P)
    (L : V → I × Bool) (leg : Legal P L) (s : I → Bool) :
    oriented P (fun v => ((L v).1, !(L v).2)) s =
      (-1:ℤ) ^ Fintype.card I * oriented P L s := by
  let t := fun i => !(s i)
  have row (u : V) (i : I) :
      col s ((L u).1, !(L u).2) i = col t (L u) i := by
    unfold col t
    cases a : s i <;> cases b : (L u).2 <;> simp
  have mat (c : C) : hit s ((fun v => ((L v).1, !(L v).2)) ∘ P.vertex c) =
      hit t (L ∘ P.vertex c) := by
    ext i k
    exact row (P.vertex c k) i
  have prod : (∏ i, direction (s i)) =
      (-1:ℤ) ^ Fintype.card I * ∏ i, direction (t i) := by
    have flip (i : I) : direction (s i) = (-1:ℤ) * direction (t i) := by
      unfold t; cases s i <;> simp [direction]
    simp_rw [flip]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [constant_count P boundary L leg s t]
  simp only [oriented, rawCount, mat, prod, mul_assoc]

-- A constant labeling omits a target axis when I has at least two members.
theorem constant_zero [Nontrivial I] (P : Source C V I) (v : I × Bool) (s : I → Bool) :
    oriented P (fun _ => v) s = 0 := by
  obtain ⟨j,hj⟩ := exists_ne v.1
  have z (c : C) : (hit s ((fun _ => v) ∘ P.vertex c)).det = 0 := by
    apply Matrix.det_eq_zero_of_row_eq_zero j
    intro k
    simp [hit, col, hj]
  simp [oriented, rawCount, z]

#print axioms closed_of_pairs
#print axioms antipodal_sign
#print axioms constant_zero

#print axioms local_invariance
end DegreeCheck

noncomputable section
open Set
namespace DegreeCheck

section Cap
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]


-- The normal x and the direction v have norm one in the sphere application.
def capReflect (x v : W) : W :=
  v - (2 * inner ℝ v x) • x

theorem capReflect_norm {x v : W} (hx : ‖x‖ = 1) (hv : ‖v‖ = 1) :
    ‖capReflect x v‖ = 1 := by
  have h : ‖capReflect x v‖ ^ 2 = 1 := by
    unfold capReflect
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hx, hv,
      mul_one, sq_abs]
    ring
  nlinarith [norm_nonneg (capReflect x v)]

theorem capReflect_bound {x q v : W} (hx : ‖x‖ = 1) (hq : ‖q‖ = 1) (hv : ‖v‖ = 1) :
    ‖capReflect x v - capReflect q v‖ ≤ 4 * ‖x-q‖ := by
  have he : capReflect x v - capReflect q v =
      - ((2 * inner ℝ v x) • (x - q) + (2 * inner ℝ v (x - q)) • q) := by
    unfold capReflect
    rw [inner_sub_right, mul_sub, sub_smul, smul_sub]
    abel
  have hs (u : W) : ‖2 * inner ℝ v u‖ ≤ 2 * ‖u‖ := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith : (0:ℝ) < 2)]
    have h := abs_real_inner_le_norm v u
    rw [hv, one_mul] at h
    linarith
  rw [he, norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, hq, mul_one]
  have h := hs x
  rw [hx, mul_one] at h
  linarith [mul_le_mul_of_nonneg_right h (norm_nonneg (x-q)), hs (x-q)]


def capBlend (x q v : W) (a : ℝ) : W :=
  capReflect x v + a • (capReflect q v - capReflect x v)

theorem capBlend_ne {x q v : W} {a : ℝ} (hx : ‖x‖ = 1) (hq : ‖q‖ = 1)
    (hv : ‖v‖ = 1) (ha : a ∈ Icc (0:ℝ) 1) (supp : a ≠ 0 → ‖x-q‖ < 1/4) :
    capBlend x q v a ≠ 0 := by
  have h : ‖capBlend x q v a - capReflect x v‖ < 1 := by
    unfold capBlend
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha.1]
    by_cases hz : a = 0
    · rw [hz, zero_mul]
      exact zero_lt_one
    have hb := capReflect_bound hx hq hv
    rw [norm_sub_rev (capReflect q v) (capReflect x v)]
    have hs := mul_le_mul_of_nonneg_right ha.2 (norm_nonneg (capReflect x v - capReflect q v))
    linarith [supp hz]
  intro eq
  rw [eq, zero_sub, norm_neg, capReflect_norm hx hv] at h
  exact (lt_irrefl (1 : ℝ)) h

-- Inner chordal radius 1/16 and outer radius 1/8. The bound is < 1/4
-- wherever the variable and frozen reflections are blended nontrivially.
def capCut (q x : W) : ℝ := min 1 (max 0 (2 - 16 * ‖x-q‖))

omit [InnerProductSpace ℝ W] in
theorem capCut_mem (q x : W) : capCut q x ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

omit [InnerProductSpace ℝ W] in
theorem capCut_in {q x : W} (h : ‖x-q‖ ≤ 1/16) : capCut q x = 1 :=
  min_eq_left ((show (1:ℝ) ≤ 2 - 16 * ‖x-q‖ by linarith).trans (le_max_right _ _))

omit [InnerProductSpace ℝ W] in
theorem capCut_out {q x : W} (h : 1/8 ≤ ‖x-q‖) : capCut q x = 0 := by
  unfold capCut
  rw [max_eq_left (show 2 - 16 * ‖x-q‖ ≤ 0 by linarith), min_eq_right zero_le_one]

abbrev CapUnit (W : Type) [NormedAddCommGroup W] := {x : W // ‖x‖ = 1}
abbrev CapTime := Icc (0:ℝ) 1

def capRaw (q : CapUnit W) (v : CapUnit W → CapUnit W) (p : CapTime × CapUnit W) : W :=
  capBlend p.2.1 q.1 (v p.2).1 (p.1.1 * capCut q.1 p.2.1)

theorem capRaw_ne (q : CapUnit W) (v : CapUnit W → CapUnit W)
    (p : CapTime × CapUnit W) : capRaw q v p ≠ 0 := by
  have h := capCut_mem q.1 p.2.1
  refine capBlend_ne p.2.2 q.2 (v p.2).2
    ⟨mul_nonneg p.1.2.1 h.1, ?_⟩ ?_
  · exact (mul_le_of_le_one_left h.1 p.1.2.2).trans h.2
  · intro hn
    apply lt_of_not_ge
    intro hfar
    exact hn (by rw [capCut_out (show 1/8 ≤ ‖p.2.1-q.1‖ by linarith), mul_zero])

def capHom (q : CapUnit W) (v : CapUnit W → CapUnit W)
    (p : CapTime × CapUnit W) : CapUnit W :=
  ⟨‖capRaw q v p‖⁻¹ • capRaw q v p, by
    have hp := norm_pos_iff.mpr (capRaw_ne q v p)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']⟩

theorem capHom_cont (q : CapUnit W) (v : CapUnit W → CapUnit W) (hv : Continuous v) :
    Continuous (capHom q v) := by
  have ht : Continuous (fun p : CapTime × CapUnit W => p.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have hx : Continuous (fun p : CapTime × CapUnit W => p.2.1) :=
    continuous_subtype_val.comp continuous_snd
  have hy : Continuous (fun p : CapTime × CapUnit W => (v p.2).1) :=
    continuous_subtype_val.comp (hv.comp continuous_snd)
  have hq : Continuous (fun _ : CapTime × CapUnit W => q.1) := continuous_const
  have hcut : Continuous (fun p : CapTime × CapUnit W => capCut q.1 p.2.1) :=
    continuous_const.min (continuous_const.max
      (continuous_const.sub (continuous_const.mul (hx.sub hq).norm)))
  have ha : Continuous (fun p : CapTime × CapUnit W => capReflect p.2.1 (v p.2).1) :=
    hy.sub ((continuous_const.mul (hy.inner hx)).smul hx)
  have hb : Continuous (fun p : CapTime × CapUnit W => capReflect q.1 (v p.2).1) :=
    hy.sub ((continuous_const.mul (hy.inner hq)).smul hq)
  have hr : Continuous (capRaw q v) := ha.add ((ht.mul hcut).smul (hb.sub ha))
  exact ((hr.norm.inv₀ (fun p => norm_ne_zero_iff.mpr (capRaw_ne q v p))).smul hr).subtype_mk _


theorem capHom_start (q : CapUnit W) (v : CapUnit W → CapUnit W) (x : CapUnit W) :
    (capHom q v (⟨0, le_rfl, zero_le_one⟩, x)).1 = capReflect x.1 (v x).1 := by
  simp [capHom, capRaw, capBlend, capReflect_norm x.2 (v x).2]

theorem capHom_frozen (q : CapUnit W) (v : CapUnit W → CapUnit W) (x : CapUnit W)
    (h : ‖x.1-q.1‖ ≤ 1/16) :
    (capHom q v (⟨1, zero_le_one, le_rfl⟩, x)).1 = capReflect q.1 (v x).1 := by
  simp [capHom, capRaw, capBlend, capCut_in h, add_sub_cancel, capReflect_norm q.2 (v x).2]

theorem capHom_unchanged (q : CapUnit W) (v : CapUnit W → CapUnit W) (x : CapUnit W)
    (t : CapTime) (h : 1/8 ≤ ‖x.1-q.1‖) :
    (capHom q v (t, x)).1 = capReflect x.1 (v x).1 := by
  simp [capHom, capRaw, capBlend, capCut_out h, capReflect_norm x.2 (v x).2]


-- The change stays close to the frozen direction. If v is constant in a
-- collar, all the raw interpolated vectors there miss its opposite ray.
theorem capBlend_near {x q v : W} {a : ℝ} (hx : ‖x‖ = 1) (hq : ‖q‖ = 1)
    (hv : ‖v‖ = 1) (ha : a ∈ Icc (0:ℝ) 1) :
    ‖capBlend x q v a - capReflect q v‖ ≤ 4 * ‖x-q‖ := by
  have he : capBlend x q v a - capReflect q v =
      (1-a) • (capReflect x v - capReflect q v) := by
    unfold capBlend
    rw [sub_smul, one_smul, smul_sub, smul_sub]
    abel
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ha.2)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ha.1)).trans
    (capReflect_bound hx hq hv)

#print axioms capBlend_near
#print axioms capReflect_norm
#print axioms capReflect_bound
#print axioms capBlend_ne
#print axioms capHom_cont
#print axioms capHom_start
#print axioms capHom_frozen
#print axioms capHom_unchanged
end Cap
end DegreeCheck
end

