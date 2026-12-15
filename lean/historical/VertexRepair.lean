import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

noncomputable section
namespace Repair
open Finset

variable {I : Type} [Fintype I] {t : ℝ}

def UnitL (u : I → ℝ) : Prop := ∑ i, |u i| = 1

def cut (t x : ℝ) : ℝ :=
  if t < x then x-t else if x < -t then x+t else 0

def mass (t : ℝ) (u : I → ℝ) : ℝ := ∑ i, |cut t (u i)|

def soft (t : ℝ) (u : I → ℝ) (i : I) : ℝ := cut t (u i) / mass t u

def safe (t : ℝ) (u : I → ℝ) : I → ℝ :=
  if ∀ i, t < |u i| then u else soft t u

def Tight (I : Type) [Fintype I] (t : ℝ) : Prop := 0 < t ∧ (Fintype.card I : ℝ)*t < 1/2

/- Clipping cannot remove more than t from each coordinate.
   Its normalization moves mass by at most the same total amount. -/
theorem clip_bounds (ht : 0 < t) (x : ℝ) :
    |x| - t ≤ |cut t x| ∧ |cut t x| ≤ |x| ∧ |cut t x - x| ≤ t := by
  unfold cut
  split
  · rename_i h
    rw [abs_of_pos (ht.trans h), abs_of_pos (sub_pos.mpr h), abs_le]
    constructor
    · exact le_rfl
    · refine ⟨?_, ?_, ?_⟩ <;> linarith
  · split
    · rename_i h
      rw [abs_of_neg (show x < 0 by linarith), abs_of_neg (show x + t < 0 by linarith), abs_le]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · have hx : |x| ≤ t := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [abs_zero, zero_sub, abs_neg]
      exact ⟨sub_nonpos.mpr hx, abs_nonneg x, hx⟩

theorem mass_lower (ht : Tight I t) (u : I → ℝ) (hu : UnitL u) :
    1 - (Fintype.card I : ℝ)*t ≤ mass t u := by
  have h : ∑ i, (|u i| - t) ≤ mass t u :=
    sum_le_sum fun i _ => (clip_bounds ht.1 (u i)).1
  unfold UnitL at hu
  rwa [sum_sub_distrib, hu, sum_const, card_univ, nsmul_eq_mul] at h

theorem mass_half (ht : Tight I t) (u : I → ℝ) (hu : UnitL u) :
    1/2 < mass t u := by
  linarith [ht.2, mass_lower ht u hu]

theorem mass_upper (ht : Tight I t) (u : I → ℝ) (hu : UnitL u) :
    mass t u ≤ 1 := by
  calc
    mass t u ≤ ∑ i, |u i| := sum_le_sum fun i _ => (clip_bounds ht.1 (u i)).2.1
    _ = 1 := hu

theorem soft_unit (ht : Tight I t) (u : I → ℝ) (hu : UnitL u) :
    UnitL (soft t u) := by
  have hp : 0 < mass t u := lt_trans (by norm_num) (mass_half ht u hu)
  simp only [UnitL, soft, abs_div, abs_of_pos hp]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  exact mul_inv_cancel₀ hp.ne'

theorem soft_dist (ht : Tight I t) (u : I → ℝ) (hu : UnitL u) :
    ∑ i, |soft t u i - u i| ≤ 2*(Fintype.card I : ℝ)*t := by
  have hp : 0 < mass t u := lt_trans (by norm_num) (mass_half ht u hu)
  have hsum : ∑ i, |soft t u i| = 1 := soft_unit ht u hu
  have h (i : I) : |soft t u i - u i| ≤ (1 - mass t u)*|soft t u i| + t := by
    have he : soft t u i - cut t (u i) = (1 - mass t u) * soft t u i := by
      rw [sub_mul, one_mul, mul_comm (mass t u)]
      unfold soft
      rw [div_mul_cancel₀ _ hp.ne']
    calc
      _ ≤ |soft t u i - cut t (u i)| + |cut t (u i) - u i| := abs_sub_le _ _ _
      _ ≤ _ := by
        rw [he, abs_mul, abs_of_nonneg (sub_nonneg.mpr (mass_upper ht u hu))]
        exact add_le_add le_rfl (clip_bounds ht.1 (u i)).2.2
  calc
    _ ≤ ∑ i, ((1 - mass t u)*|soft t u i| + t) := sum_le_sum fun i _ => h i
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, hsum, mul_one, sum_const, card_univ, nsmul_eq_mul]
      linarith [mass_lower ht u hu]

theorem soft_pos (ht : Tight I t) (u : I → ℝ) (hu : UnitL u) (i : I) :
    0 < soft t u i ↔ t < u i := by
  have hp : 0 < mass t u := lt_trans (by norm_num) (mass_half ht u hu)
  rw [soft, lt_div_iff₀ hp, zero_mul]
  unfold cut
  split
  · exact sub_pos
  · split <;> constructor <;> intro h <;> linarith [ht.1]

theorem soft_neg (ht : Tight I t) (u : I → ℝ) (hu : UnitL u) (i : I) :
    soft t u i < 0 ↔ u i < -t := by
  have hp : 0 < mass t u := lt_trans (by norm_num) (mass_half ht u hu)
  rw [soft, div_lt_iff₀ hp, zero_mul]
  unfold cut
  split
  · constructor <;> intro h <;> linarith [ht.1]
  · split <;> constructor <;> intro h <;> linarith [ht.1]

/- In the centered chart all rows except the homogeneous row scale
   by the same positive factor. Both orientations and degeneracy survive. -/
section Centered
variable [DecidableEq I]

def chart (r : I) (A : I → I → ℝ) (y : I → ℝ) : Matrix I I ℝ :=
  Matrix.of fun i k => if i = r then 1 else A k i - y i

def orient (r : I) (A : I → I → ℝ) (y : I → ℝ) : ℤ :=
  if 0 < (chart r A y).det then 1 else if (chart r A y).det < 0 then -1 else 0

theorem orient_eq (r : I) {A B : I → I → ℝ} {y z : I → ℝ} {d : ℝ}
    (hd : 0 < d) (he : ∀ a i, A a i - y i = d * (B a i - z i)) :
    orient r A y = orient r B z := by
  let m : I → ℝ := fun i => if i = r then 1 else d
  have hmat : chart r A y = Matrix.diagonal m * chart r B z := by
    ext i k
    rw [Matrix.diagonal_mul]
    by_cases hi : i = r
    · simp [chart, m, hi]
    · simp [chart, m, hi, he]
  have hpos : 0 < ∏ i, m i := by
    apply Finset.prod_pos
    intro i _
    by_cases hi : i = r <;> simp [m, hi, hd]
  have neg (u : ℝ) : (∏ i, m i) * u < 0 ↔ u < 0 := by
    rw [← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left hpos, neg_pos]
  unfold orient
  simp only [hmat, Matrix.det_mul, Matrix.det_diagonal, mul_pos_iff_of_pos_left hpos,
    neg]

end Centered

/- A source simplex is specified by its ordered samples, one per column.
   Both source and target have dimension card I - 1. -/
def Signs (s : I → ℝ) : Prop := ∀ i, s i = 1 ∨ s i = -1

def Valid (A : I → I → ℝ) : Prop := ∀ a, UnitL (A a)

def Fine (t : ℝ) (A : I → I → ℝ) : Prop :=
  ∀ a b i, |A a i - A b i| ≤ t

def Ordinary (A : I → I → ℝ) : Prop :=
  ∀ i, (∀ a, 0 ≤ A a i) ∨ (∀ a, A a i ≤ 0)

def Aligned (t : ℝ) (s : I → ℝ) (A : I → I → ℝ) : Prop :=
  ∀ a i, t < s i * A a i

def Core (t : ℝ) (s y : I → ℝ) : Prop :=
  ∀ i, 4*t < s i * y i

def D (I : Type) [Fintype I] (t : ℝ) := 1 - (Fintype.card I : ℝ)*t

def shift (t : ℝ) (s y : I → ℝ) (i : I) := D I t * y i + t * s i

def AtPoint (A : I → I → ℝ) (y : I → ℝ) (l : stdSimplex ℝ I) : Prop :=
  ∀ i, ∑ k, l k * A k i = y i

theorem D_half (ht : Tight I t) : 1/2 < D I t := by
  unfold D
  linarith [ht.2]

theorem D_pos (ht : Tight I t) : 0 < D I t := by linarith [D_half ht]

omit [Fintype I] in
theorem along {s : I → ℝ} (hs : Signs s) (i : I) (x z : ℝ) (h : |x-z| ≤ t) :
    s i*x ≤ s i*z + t := by
  rcases hs i with hi | hi <;> rw [hi] <;> rcases abs_le.mp h with ⟨h1,h2⟩ <;> linarith

theorem aligned_ord {s : I → ℝ} {A : I → I → ℝ}
    (ht : Tight I t) (hs : Signs s) (ha : Aligned t s A) : Ordinary A := by
  intro i
  rcases hs i with hi | hi
  · left
    intro a
    have h := ha a i
    rw [hi] at h
    linarith [ht.1]
  · right
    intro a
    have h := ha a i
    rw [hi] at h
    linarith [ht.1]

theorem cut_exact {s : I → ℝ} {A : I → I → ℝ}
    (ht : Tight I t) (hs : Signs s) (ha : Aligned t s A) (a i : I) :
    cut t (A a i) = A a i - t * s i ∧ |cut t (A a i)| = |A a i| - t := by
  have h := ha a i
  rcases hs i with hi | hi
  · rw [hi] at h ⊢
    have he : t < A a i := by linarith
    rw [cut, if_pos he, abs_of_pos (sub_pos.mpr he), abs_of_pos (ht.1.trans he),mul_one]
    exact ⟨rfl,rfl⟩
  · rw [hi] at h ⊢
    have he : A a i < -t := by linarith
    rw [cut, if_neg (by linarith [ht.1]), if_pos he, abs_of_neg (by linarith),
      abs_of_neg (by linarith [ht.1] : A a i < 0)]
    constructor <;> ring

theorem mass_exact {s : I → ℝ} {A : I → I → ℝ}
    (ht : Tight I t) (hv : Valid A) (hs : Signs s) (ha : Aligned t s A) (a : I) :
    mass t (A a) = D I t := by
  unfold mass D
  simp only [fun i => (cut_exact ht hs ha a i).2, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul]
  rw [show ∑ i, |A a i| = 1 from hv a]

theorem exact_vertex {s : I → ℝ} {A : I → I → ℝ}
    (ht : Tight I t) (hv : Valid A) (hs : Signs s) (ha : Aligned t s A) (a i : I) :
    D I t * soft t (A a) i = A a i - t * s i := by
  rw [soft, mass_exact ht hv hs ha a, (cut_exact ht hs ha a i).1]
  exact mul_div_cancel₀ _ (D_pos ht).ne'

theorem safe_exact {s : I → ℝ} {A : I → I → ℝ}
    (hs : Signs s) (ha : Aligned t s A) : safe t ∘ A = A := by
  funext a
  refine if_pos ?_
  intro i
  have h := ha a i
  rcases hs i with hi | hi
  · rw [hi,one_mul] at h
    exact h.trans_le (le_abs_self _)
  · rw [hi,neg_one_mul] at h
    exact h.trans_le (neg_le_abs _)

theorem average_le {A : I → I → ℝ} {y : I → ℝ} {l : stdSimplex ℝ I}
    (hp : AtPoint A y l) (i : I) (a b : ℝ) (hb : ∀ k, a * A k i ≤ b) :
    a * y i ≤ b := by
  rw [← hp i, Finset.mul_sum]
  calc
    _ ≤ ∑ k, l k * b := by
      refine sum_le_sum fun k _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hb k) (l.property.1 k)
    _ = b := by rw [← Finset.sum_mul, stdSimplex.sum_eq_one, one_mul]

theorem shift_deep {s y : I → ℝ} (ht : Tight I t) (hs : Signs s) (hy : Core t s y)
    (i : I) : 2*t < s i * shift t s y i := by
  have hi := hy i
  have hh : 0 < s i * y i := by linarith [ht.1]
  have hm := mul_lt_mul_of_pos_right (D_half ht) hh
  have eid : s i * shift t s y i = D I t * (s i*y i) + t := by
    unfold shift
    rcases hs i with h | h <;> rw [h] <;> ring
  rw [eid]
  linarith [ht.1]

theorem old_hit {s y : I → ℝ} {A : I → I → ℝ}
    (hf : Fine t A) (hs : Signs s) (hy : ∀ i, 2*t < s i*y i)
    {l : stdSimplex ℝ I} (hp : AtPoint A y l) : Aligned t s A := by
  intro a i
  by_contra! h
  refine (not_le_of_gt (hy i)) (average_le hp i (s i) (2*t) ?_)
  intro k
  linarith [along hs i _ _ (hf k a i)]

/- The same set of sign implications works for either normalizer.
   The choice is fixed at vertices, never made separately per cell. -/
def Rule (t : ℝ) (R : (I → ℝ) → I → ℝ) : Prop :=
  ∀ u, UnitL u →
    UnitL (R u) ∧ (∑ i, |R u i - u i| ≤ 2*(Fintype.card I : ℝ)*t) ∧
    ∀ i, (0 < R u i → t < u i) ∧ (R u i < 0 → u i < -t) ∧
          (R u i = u i ∨ R u i = soft t u i)

theorem soft_rule (ht : Tight I t) : Rule t (soft (I := I) t) := by
  intro u hu
  exact ⟨soft_unit ht u hu,soft_dist ht u hu,fun i =>
    ⟨(soft_pos ht u hu i).mp,(soft_neg ht u hu i).mp,Or.inr rfl⟩⟩

theorem safe_rule (ht : Tight I t) : Rule t (safe (I := I) t) := by
  classical
  intro u hu
  by_cases h : ∀ i, t < |u i|
  · have eq : safe t u = u := if_pos h
    rw [eq]
    refine ⟨hu,?_,?_⟩
    · simp only [sub_self, abs_zero, sum_const_zero]
      have hp := ht.1
      positivity
    · intro i
      have hh := h i
      refine ⟨?_,?_,Or.inl rfl⟩
      · intro h'
        rwa [abs_of_pos h'] at hh
      · intro h'
        rw [abs_of_neg h'] at hh
        linarith
  · rw [show safe t u = soft t u from if_neg h]
    exact soft_rule ht u hu

theorem ordinary_after {R : (I → ℝ) → I → ℝ} {A : I → I → ℝ}
    (ht : Tight I t) (hr : Rule t R) (hv : Valid A) (hf : Fine t A) :
    Ordinary (R ∘ A) := by
  intro i
  by_cases h : ∀ a, 0 ≤ R (A a) i
  · exact Or.inl h
  · push Not at h
    obtain ⟨a,ha⟩ := h
    right
    intro b
    apply le_of_not_gt
    intro hb
    have ha' := ((hr _ (hv a)).2.2 i).2.1 ha
    have hb' := ((hr _ (hv b)).2.2 i).1 hb
    linarith [(abs_le.mp (hf b a i)).2,ht.1]

theorem interpolation_unit {A : I → I → ℝ} (hv : Valid A) (ho : Ordinary A)
    (l : stdSimplex ℝ I) : UnitL (fun i => ∑ k, l k * A k i) := by
  have aux (i : I) : |∑ k, l k * A k i| = ∑ k, l k * |A k i| := by
    rcases ho i with hp|hn
    · have h : 0 ≤ ∑ k, l k * A k i := sum_nonneg fun k _ =>
        mul_nonneg (l.property.1 k) (hp k)
      simp only [abs_of_nonneg h,fun k => abs_of_nonneg (hp k)]
    · have h : ∑ k, l k * A k i ≤ 0 := sum_nonpos fun k _ =>
        mul_nonpos_of_nonneg_of_nonpos (l.property.1 k) (hn k)
      simp only [abs_of_nonpos h,fun k => abs_of_nonpos (hn k),mul_neg,sum_neg_distrib]
  unfold UnitL
  simp_rw [aux]
  rw [sum_comm]
  simp_rw [← Finset.mul_sum,show ∀ k, ∑ i, |A k i| = 1 from hv,mul_one]
  exact l.property.2

theorem total_after {R : (I → ℝ) → I → ℝ} {A : I → I → ℝ}
    (ht : Tight I t) (hr : Rule t R) (hv : Valid A) (hf : Fine t A) (l : stdSimplex ℝ I) :
    UnitL (fun i => ∑ k, l k * R (A k) i) :=
  interpolation_unit (A := R ∘ A) (fun k => (hr _ (hv k)).1) (ordinary_after ht hr hv hf) l

theorem bound_along {s u : I → ℝ} {R : (I → ℝ) → I → ℝ}
    (ht : Tight I t) (hr : Rule t R) (hu : UnitL u) (hs : Signs s)
    (i : I) (h : s i * u i ≤ 2*t) : s i * R u i ≤ 4*t := by
  rcases ((hr u hu).2.2 i).2.2 with e|e
  · rw [e]
    linarith [ht.1]
  rw [e,soft,← mul_div_assoc]
  have hp := mass_half ht u hu
  apply (div_le_iff₀ (by linarith : 0 < mass t u)).mpr
  have hb : s i * cut t (u i) ≤ 2*t := by
    rcases hs i with hi | hi <;> rw [hi] at h ⊢ <;> unfold cut <;> split_ifs <;> linarith [ht.1]
  nlinarith [ht.1]

theorem new_hit {s y : I → ℝ} {A : I → I → ℝ} {R : (I → ℝ) → I → ℝ}
    (ht : Tight I t) (hr : Rule t R) (hv : Valid A) (hf : Fine t A)
    (hs : Signs s) (hy : Core t s y)
    {l : stdSimplex ℝ I} (hp : AtPoint (R ∘ A) y l) : Aligned t s A := by
  intro a i
  by_contra! h
  refine (not_le_of_gt (hy i)) (average_le hp i (s i) (4*t) ?_)
  intro k
  exact bound_along ht hr (hv k) hs i (by linarith [along hs i _ _ (hf k a i)])

theorem center_eq {s : I → ℝ} {A : I → I → ℝ}
    (ht : Tight I t) (hv : Valid A) (hs : Signs s) (ha : Aligned t s A) (y : I → ℝ)
    (k i : I) : A k i - shift t s y i = D I t * ((soft t ∘ A) k i - y i) := by
  rw [Function.comp_apply, mul_sub,exact_vertex ht hv hs ha,shift]
  ring

theorem raw_iff_soft {s : I → ℝ} {A : I → I → ℝ}
    (ht : Tight I t) (hv : Valid A) (hs : Signs s) (ha : Aligned t s A)
    (y : I → ℝ) (l : stdSimplex ℝ I) :
    AtPoint A (shift t s y) l ↔ AtPoint (soft t ∘ A) y l := by
  unfold AtPoint
  apply forall_congr'
  intro i
  have h : D I t * ∑ k, l k * (soft t ∘ A) k i =
      (∑ k, l k * A k i) - t*s i := by
    rw [Finset.mul_sum]
    simp only [Function.comp_apply, mul_left_comm (D I t) (l _) _, exact_vertex ht hv hs ha]
    simp_rw [mul_sub, sum_sub_distrib]
    rw [← Finset.sum_mul, stdSimplex.sum_eq_one l, one_mul]
  constructor
  · intro he
    rw [he,shift] at h
    exact mul_left_cancel₀ (D_pos ht).ne' (by linarith)
  · intro he
    rw [he] at h
    unfold shift
    linarith

/- A second local check, valid even for arbitrary displacements.
   A prism includes both sets of vertex values. hit uses one convex
   combination of any subset, with zero weights allowed. -/
omit [Fintype I] in
theorem prism_clear {K : Type} [Fintype K] {A : I → I → ℝ} {s y : I → ℝ}
    (X : K → I → ℝ) (a : K → I) (l : stdSimplex ℝ K) (w b : ℝ)
    (hf : Fine w A) (hs : Signs s) (hy : ∀ i, w + 2*b < s i * y i)
    (move : ∀ k i, |X k i - A (a k) i| ≤ b)
    (hit : ∀ i, ∑ k, l k * X k i = y i)
    (v : I → ℝ) (j : I) (close : ∀ i, |v i - A j i| ≤ b) :
    ∀ i, 0 < s i * v i := by
  intro i
  by_contra! h
  have upper (k : K) : s i * X k i ≤ w + 2*b := by
    have h₁ := along hs i _ _ (move k i)
    have h₂ := along hs i _ _ (hf (a k) j i)
    have h₃ := along hs i _ _ (show |A j i - v i| ≤ b from by
      rw [abs_sub_comm]; exact close i)
    linarith
  apply not_le_of_gt (hy i)
  rw [← hit i, Finset.mul_sum]
  calc
    _ ≤ ∑ k, l k * (w + 2*b) := by
      refine sum_le_sum fun k _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (upper k) (l.property.1 k)
    _ = w + 2*b := by rw [← Finset.sum_mul, stdSimplex.sum_eq_one, one_mul]

/- Every point of a repaired cell is close to the original image of
   any query point q in that source cell. -/
theorem cell_bound {R : (I → ℝ) → I → ℝ} {A : I → I → ℝ} {u : I → ℝ}
    (hr : Rule t R) (hv : Valid A) (l : stdSimplex ℝ I)
    (osc : ∀ k, ∑ i, |A k i - u i| ≤ t) :
    ∑ i, |(∑ k, l k * R (A k) i) - u i| ≤ (2 * (Fintype.card I : ℝ) + 1)*t := by
  have term (k : I) : ∑ i, |R (A k) i - u i| ≤ (2 * (Fintype.card I : ℝ) + 1)*t := by
    calc
      _ ≤ ∑ i, (|R (A k) i - A k i| + |A k i - u i|) :=
        sum_le_sum fun i _ => abs_sub_le _ _ _
      _ ≤ _ := by
        rw [sum_add_distrib]
        linarith [(hr _ (hv k)).2.1, osc k]
  have coord (i : I) :
      |(∑ k, l k * R (A k) i) - u i| ≤ ∑ k, l k * |R (A k) i - u i| := by
    have hs : (∑ k, l k * R (A k) i) - u i = ∑ k, l k * (R (A k) i - u i) := by
      simp_rw [mul_sub, sum_sub_distrib]
      rw [← Finset.sum_mul, stdSimplex.sum_eq_one l,one_mul]
    rw [hs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact sum_le_sum fun k _ => by rw [abs_mul,abs_of_nonneg (show 0 ≤ l k from l.property.1 k)]
  refine (sum_le_sum (fun i _ => coord i)).trans ?_
  rw [sum_comm]
  simp_rw [← Finset.mul_sum]
  calc
    _ ≤ ∑ k, l k * ((2 * (Fintype.card I : ℝ) + 1)*t) :=
      sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (term k) (l.property.1 k)
    _ = _ := by rw [← Finset.sum_mul,stdSimplex.sum_eq_one l,one_mul]

theorem excludes_cell {R : (I → ℝ) → I → ℝ} {A : I → I → ℝ} {u q : I → ℝ}
    (hr : Rule t R) (hv : Valid A) (l : stdSimplex ℝ I)
    (osc : ∀ k, ∑ i, |A k i - u i| ≤ t)
    (gap : (2 * (Fintype.card I : ℝ) + 1)*t < ∑ i, |q i - u i|) :
    (fun i => ∑ k, l k * R (A k) i) ≠ q := by
  intro e
  have h := cell_bound hr hv l osc
  apply not_le_of_gt gap
  rw [← e]
  exact h

#print axioms prism_clear
#print axioms cell_bound
#print axioms excludes_cell

theorem shift_unit {s y : I → ℝ} (ht : Tight I t) (hs : Signs s) (hy : Core t s y)
    (hu : UnitL y) : UnitL (shift t s y) := by
  have e (i : I) : |shift t s y i| = D I t * |y i| + t := by
    have h := hy i
    have hg := shift_deep ht hs hy i
    rcases hs i with hi|hi
    · rw [hi] at h hg
      rw [abs_of_pos (by linarith [ht.1] : 0 < shift t s y i),
        abs_of_pos (by linarith [ht.1] : 0 < y i),shift,hi,mul_one]
    · rw [hi] at h hg
      rw [abs_of_neg (by linarith [ht.1] : shift t s y i < 0),
        abs_of_neg (by linarith [ht.1] : y i < 0),shift,hi]
      ring
  unfold UnitL at *
  simp_rw [e]
  rw [sum_add_distrib,← Finset.mul_sum,hu,sum_const,card_univ,nsmul_eq_mul,D]
  ring

/- No global degree or homotopy theorem is needed for these identities.
   The soft rule transports the target. The second rule keeps it fixed. -/
theorem soft_cover {s y : I → ℝ} {A : I → I → ℝ}
    (ht : Tight I t) (hv : Valid A) (hf : Fine t A) (hs : Signs s) (hy : Core t s y)
    (l : stdSimplex ℝ I) :
    (Ordinary A ∧ AtPoint A (shift t s y) l) ↔
      (Ordinary (soft t ∘ A) ∧ AtPoint (soft t ∘ A) y l) := by
  constructor
  · rintro ⟨_,hp⟩
    have ha := old_hit hf hs (shift_deep ht hs hy) hp
    exact ⟨ordinary_after ht (soft_rule ht) hv hf, (raw_iff_soft ht hv hs ha y l).mp hp⟩
  · rintro ⟨_,hp⟩
    have ha := new_hit ht (soft_rule ht) hv hf hs hy hp
    exact ⟨aligned_ord ht hs ha,(raw_iff_soft ht hv hs ha y l).mpr hp⟩

theorem safe_cover {s y : I → ℝ} {A : I → I → ℝ}
    (ht : Tight I t) (hv : Valid A) (hf : Fine t A) (hs : Signs s) (hy : Core t s y)
    (l : stdSimplex ℝ I) :
    (Ordinary A ∧ AtPoint A y l) ↔ (Ordinary (safe t ∘ A) ∧ AtPoint (safe t ∘ A) y l) := by
  constructor
  · intro hp
    have ha := old_hit hf hs (y := y) (fun i => by linarith [ht.1, hy i]) hp.2
    rwa [safe_exact hs ha]
  · intro hp
    have ha := new_hit ht (safe_rule ht) hv hf hs hy hp.2
    rwa [safe_exact hs ha] at hp

section Count
variable [DecidableEq I]

open scoped Classical in
def score (r : I) (A : I → I → ℝ) (y : I → ℝ) : ℤ :=
  if ∃ l, Ordinary A ∧ AtPoint A y l then orient r A y else 0

theorem soft_score (r : I) {s y : I → ℝ} {A : I → I → ℝ}
    (ht : Tight I t) (hv : Valid A) (hf : Fine t A) (hs : Signs s) (hy : Core t s y) :
    score r A (shift t s y) = score r (soft t ∘ A) y := by
  classical
  have e := exists_congr (soft_cover ht hv hf hs hy)
  unfold score
  by_cases h : ∃ l, Ordinary A ∧ AtPoint A (shift t s y) l
  · rw [if_pos h, if_pos (e.mp h)]
    obtain ⟨l,_,hl⟩ := h
    exact orient_eq r (D_pos ht) (center_eq ht hv hs (old_hit hf hs (shift_deep ht hs hy) hl) y)
  · rw [if_neg h, if_neg (mt e.mpr h)]

theorem safe_score (r : I) {s y : I → ℝ} {A : I → I → ℝ}
    (ht : Tight I t) (hv : Valid A) (hf : Fine t A) (hs : Signs s) (hy : Core t s y) :
    score r A y = score r (safe t ∘ A) y := by
  classical
  by_cases h : ∃ l, Ordinary A ∧ AtPoint A y l
  · obtain ⟨l,_,hl⟩ := h
    have ha := old_hit hf hs (y := y) (fun i => by linarith [ht.1, hy i]) hl
    rw [safe_exact hs ha]
  · have e := exists_congr (safe_cover ht hv hf hs hy)
    unfold score
    rw [if_neg h, if_neg (mt e.mpr h)]

theorem signed_counts {C : Type} [Fintype C] (r : I) (weight : C → ℤ)
    (U : C → I → I → ℝ) {s y : I → ℝ} (ht : Tight I t)
    (hv : ∀ c, Valid (U c)) (hf : ∀ c, Fine t (U c)) (hs : Signs s) (hy : Core t s y) :
    (∑ c, weight c * score r (U c) (shift t s y)) =
      (∑ c, weight c * score r (soft t ∘ U c) y) ∧
    (∑ c, weight c * score r (U c) y) =
      (∑ c, weight c * score r (safe t ∘ U c) y) := by
  constructor
  · exact sum_congr rfl fun c _ => congrArg (weight c * ·) (soft_score r ht (hv c) (hf c) hs hy)
  · exact sum_congr rfl fun c _ => congrArg (weight c * ·) (safe_score r ht (hv c) (hf c) hs hy)
end Count

#print axioms soft_rule
#print axioms safe_rule
#print axioms ordinary_after
#print axioms total_after
#print axioms shift_unit
#print axioms soft_cover
#print axioms safe_cover
#print axioms signed_counts
end Repair
end


