import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

noncomputable section
namespace Interior
open Finset Matrix

def sgn (r : ℝ) : ℤ := if 0 < r then 1 else if r < 0 then -1 else 0

def active {T : Type} (x w : T → ℝ) (i : T) : Prop :=
  w i ≠ 0 ∧ ∃ t : ℝ, x i + t*w i = 0 ∧ ∀ j, j ≠ i → 0 < x j + t*w j

def clean {T : Type} (x w : T → ℝ) : Prop :=
  ∀ (t : ℝ) (i : T), w i ≠ 0 → x i + t*w i = 0 →
    (∀ j, 0 ≤ x j + t*w j) → ∀ j, j ≠ i → 0 < x j + t*w j

open scoped Classical in
def endpoint {T : Type} (x w : T → ℝ) (i : T) : ℤ :=
  if active x w i then sgn (w i) else 0

variable {I : Type} [Fintype I] [DecidableEq I]

def hit (A : Matrix I I ℝ) (y : I → ℝ) : Prop :=
  A.det ≠ 0 ∧ ∃ z : I → ℝ, A *ᵥ z = y ∧ ∀ i, 0 < z i

open scoped Classical in
def score (A : Matrix I I ℝ) (y : I → ℝ) : ℤ :=
  if hit A y then sgn A.det else 0

def regular (A : Matrix I I ℝ) (y : I → ℝ) : Prop :=
  A.det ≠ 0 → ∀ z : I → ℝ, A *ᵥ z = y → (∀ i, 0 ≤ z i) → ∀ i, 0 < z i

def affine (A : Matrix I I ℝ) : Prop := ∀ j, ∑ i, A i j = 1

def face (A : Matrix I I ℝ) (p : I → ℝ) : Option I → Matrix I I ℝ
  | none => A
  | some i => A.updateCol i p

def coeff (A : Matrix I I ℝ) (p : I → ℝ) : Option I → ℝ
  | none => -A.det
  | some i => (A.updateCol i p).det

/- A generic affine line in the coefficient simplex has zero or two
   active faces. Orient them by the signs of their crossing speeds. -/
theorem bal_opposite {T : Type} {x w : T → ℝ} {i j : T}
    (hi : active x w i) (hj : active x w j) (hij : i ≠ j) :
    sgn (w j) = -sgn (w i) := by
  obtain ⟨_,s,hs,ha⟩ := hi
  obtain ⟨_,t,ht,hb⟩ := hj
  have u : 0 < (t-s)*w i := by rw [sub_mul]; linarith [hb i hij]
  have v : (t-s)*w j < 0 := by rw [sub_mul]; linarith [ha j hij.symm]
  rcases mul_pos_iff.mp u with ⟨a,b⟩|⟨a,b⟩ <;>
    rcases mul_neg_iff.mp v with ⟨c,d⟩|⟨c,d⟩
  · simp [sgn,b,d,not_lt.mpr d.le]
  · linarith
  · linarith
  · simp [sgn,b,d,not_lt.mpr b.le]

theorem bal_partner {T : Type} [Fintype T] {x w : T → ℝ} {i : T}
    (zero : ∑ k, w k = 0) (hc : clean x w) (hi : active x w i) :
    ∃ j, j ≠ i ∧ active x w j := by
  classical
  obtain ⟨hw,s,he,hpos⟩ := hi
  let speed := fun k => w i * w k
  let height := fun k => x k + s*w k
  have speed_i : 0 < speed i := mul_self_pos.mpr hw
  have height_nonneg (k : T) : 0 ≤ height k := by
    by_cases h : k = i
    · subst k; exact he.ge
    exact (hpos k h).le
  let pool := univ.filter (fun k => speed k < 0)
  have hn : pool.Nonempty := by
    by_contra bad
    have hnn (k : T) (_ : k ∈ (univ : Finset T)) : 0 ≤ speed k :=
      le_of_not_gt (fun e => bad ⟨k,mem_filter.mpr ⟨mem_univ k,e⟩⟩)
    have hp : 0 < ∑ k, speed k := sum_pos' hnn ⟨i,mem_univ _,speed_i⟩
    have hz : ∑ k, speed k = 0 := by rw [show speed = (fun k => w i * w k) from rfl,
      ← Finset.mul_sum,zero,mul_zero]
    exact (ne_of_gt hp) hz
  let time := fun k => height k / (-speed k)
  obtain ⟨j,hj,hmin⟩ := exists_min_image pool time hn
  have down := (mem_filter.mp hj).2
  have hji : j ≠ i := by
    intro e
    rw [e] at down
    exact (not_lt.mpr speed_i.le) down
  have hnz : w j ≠ 0 := by
    intro h
    simp [speed,h] at down
  let t := s + time j*w i
  have eq (k : T) : x k + t*w k = height k + time j*speed k := by
    dsimp only [t,height,speed]
    ring
  have root : x j + t*w j = 0 := by
    rw [eq]
    have h : time j * (-speed j) = height j :=
      div_mul_cancel₀ _ (neg_pos.mpr down).ne'
    rw [mul_neg] at h
    linarith
  have ok (k : T) : 0 ≤ x k + t*w k := by
    rw [eq]
    by_cases hk : speed k < 0
    · have hl := (le_div_iff₀ (neg_pos.mpr hk)).mp (hmin k (mem_filter.mpr ⟨mem_univ _,hk⟩))
      rw [mul_neg] at hl
      linarith
    · have htime : 0 ≤ time j :=
        div_nonneg (height_nonneg j) (neg_pos.mpr down).le
      exact add_nonneg (height_nonneg k) (mul_nonneg htime (le_of_not_gt hk))
  exact ⟨j,hji,hnz,t,root,hc t j hnz root ok⟩

theorem balance {T : Type} [Fintype T] (x w : T → ℝ)
    (zero : ∑ i, w i = 0) (hc : clean x w) :
    ∑ i, endpoint x w i = 0 := by
  classical
  by_cases h : ∃ i, active x w i
  · obtain ⟨i,hi⟩ := h
    obtain ⟨j,hji,hj⟩ := bal_partner zero hc hi
    have opp := bal_opposite hi hj hji.symm
    have ne : sgn (w i) ≠ 0 := by
      rcases lt_or_gt_of_ne hi.1 with h|h
      · simp [sgn,h,not_lt.mpr h.le]
      · simp [sgn,h]
    have others (k : T) (hki : k ≠ i) (hkj : k ≠ j) : ¬active x w k := by
      intro hk
      have e := bal_opposite hi hk hki.symm
      have f := bal_opposite hj hk hkj.symm
      apply ne
      linarith
    rw [← add_sum_erase _ _ (mem_univ i),
      ← add_sum_erase _ _ (mem_erase.mpr ⟨hji,mem_univ j⟩)]
    have rest : ∑ k ∈ (univ.erase i).erase j, endpoint x w k = 0 := by
      refine sum_eq_zero fun k hk => ?_
      have hkj := (mem_erase.mp hk).1
      have hki := (mem_erase.mp (mem_erase.mp hk).2).1
      exact if_neg (others k hki hkj)
    rw [rest]
    simp [endpoint,hi,hj,opp]
  · exact sum_eq_zero fun k _ => if_neg (fun hk => h ⟨k,hk⟩)

omit [DecidableEq I] in
theorem bal_cancel_except {C : Type} [Fintype C] (weight : C → ℤ)
    (f : C → I → ℤ) (p : I)
    (compat : ∀ k, k ≠ p → ∃ e : C ≃ C, ∀ c,
      weight (e c) = -weight c ∧ f (e c) k = f c k) :
    (∑ c, weight c * (∑ k, f c k)) = ∑ c, weight c * f c p := by
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  refine sum_eq_single_of_mem p (mem_univ _) ?_
  intro k _ hkp
  obtain ⟨e,he⟩ := compat k hkp
  have h := Equiv.sum_comp e (fun c => weight c * f c k)
  simp only [fun c => (he c).1, fun c => (he c).2, neg_mul, sum_neg_distrib] at h
  linarith

def mix (A B : I → I → ℝ) (S : Finset I) : Matrix I I ℝ :=
  Matrix.of fun i j => if j ∈ S then B j i else A j i

theorem cancel {C : Type} [Fintype C] (A B : C → I → I → ℝ) (weight : C → ℤ)
    (pair : ∀ k : I, ∃ e : C ≃ C, ∀ c, weight (e c) = -weight c ∧
      ∀ j, j ≠ k → A (e c) j = A c j ∧ B (e c) j = B c j)
    (y : I → ℝ)
    (cone : ∀ (c : C) (S : Finset I) (i : I), score (mix (A c) (B c) S) y =
      ∑ k, score ((mix (A c) (B c) S).updateCol k (B c i)) y) :
    (∑ c, weight c * score (mix (A c) (B c) ∅) y) =
      ∑ c, weight c * score (mix (A c) (B c) univ) y := by
  have step (S : Finset I) (i : I) :
      (∑ c, weight c * score (mix (A c) (B c) S) y) =
      ∑ c, weight c * score (mix (A c) (B c) (insert i S)) y := by
    let f (c : C) (k : I) := score ((mix (A c) (B c) S).updateCol k (B c i)) y
    have compat (k : I) (hki : k ≠ i) : ∃ e : C ≃ C, ∀ c,
        weight (e c) = -weight c ∧ f (e c) k = f c k := by
      obtain ⟨e,he⟩ := pair k
      refine ⟨e,fun c => ⟨(he c).1,?_⟩⟩
      have h := (he c).2
      apply congrArg (fun M => score M y)
      ext a j
      by_cases hj : j = k
      · subst j
        simp only [Matrix.updateCol_self,(h i hki.symm).2]
      · simp only [Matrix.updateCol_ne hj,mix,Matrix.of_apply,(h j hj).1,(h j hj).2]
    have col (c : C) : (mix (A c) (B c) S).updateCol i (B c i) =
        mix (A c) (B c) (insert i S) := by
      ext a j
      by_cases hj : j = i
      · subst j
        simp [mix]
      · simp [mix,hj]
    calc
      _ = ∑ c, weight c * (∑ k, f c k) := sum_congr rfl fun c _ =>
        congrArg (weight c * ·) (cone c S i)
      _ = ∑ c, weight c * f c i := bal_cancel_except weight f i compat
      _ = _ := by simp only [f,col]
  have every (S : Finset I) :
      (∑ c, weight c * score (mix (A c) (B c) ∅) y) =
      ∑ c, weight c * score (mix (A c) (B c) S) y := by
    induction S using Finset.induction_on with
    | empty => rfl
    | @insert i S _ ih => exact ih.trans (step S i)
  exact every univ

/- Columns outside the chosen chart become zero. Even in the auxiliary
   cone matrices, a masked column satisfies the same linear half-space
   inequality. Therefore a convex bound lifts to a conic bound. -/
def mask (u : I → ℝ) : I → ℝ := if (∀ i, 0 ≤ u i) then u else 0

theorem blocked (A : I → I → ℝ) (hn : ∀ j, ∑ i, |A j i| = 1)
    (r : ℝ) (y : I → ℝ) (i : I) (hy : r * (∑ k, y k) < y i)
    (ha : ∀ j, A j i ≤ r) : ¬ hit (Matrix.of (fun k j => mask (A j) k)) y := by
  rintro ⟨_,x,hx,hp⟩
  have col (j : I) : mask (A j) i ≤ r * (∑ k, mask (A j) k) := by
    by_cases h : ∀ k, 0 ≤ A j k
    · have unit : ∑ k, A j k = 1 := by
        simpa only [fun k => abs_of_nonneg (h k)] using hn j
      simpa only [mask,if_pos h,unit,mul_one] using ha j
    · simp [mask,h]
  apply not_le_of_gt hy
  rw [← hx]
  simp only [Matrix.mulVec,dotProduct,Matrix.of_apply]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← Finset.sum_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (col j) (hp j).le

/- Local constancy at a regular ray, and simultaneous regularization
   for a finite list of cells. No global topological degree is assumed. -/
omit [DecidableEq I] in
theorem gen_cont (A : Matrix I I ℝ) :
    Continuous (fun x : I → ℝ => A *ᵥ x) := by
  apply continuous_pi
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

theorem gen_left (A : Matrix I I ℝ) (ha : A.det ≠ 0) (x : I → ℝ) :
    A⁻¹ *ᵥ (A *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, A.nonsing_inv_mul (isUnit_iff_ne_zero.mpr ha), Matrix.one_mulVec]

theorem gen_right (A : Matrix I I ℝ) (ha : A.det ≠ 0) (x : I → ℝ) :
    A *ᵥ (A⁻¹ *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr ha), Matrix.one_mulVec]

theorem gen_pos (A : Matrix I I ℝ) (ha : A.det ≠ 0) (x : I → ℝ)
    (h : ∀ i, 0 < (A⁻¹ *ᵥ x) i) :
    regular A x ∧ score A x = sgn A.det := by
  constructor
  · intro _ z hz _
    rw [← gen_left A ha z, hz]
    exact h
  · have hh : hit A x := ⟨ha,_,gen_right A ha x,h⟩
    simp [score, hh]

theorem gen_neg (A : Matrix I I ℝ) (ha : A.det ≠ 0) (x : I → ℝ)
    (i : I) (h : (A⁻¹ *ᵥ x) i < 0) :
    regular A x ∧ score A x = 0 := by
  have bad (z : I → ℝ) (hz : A *ᵥ z = x) : z i < 0 := by
    rw [← gen_left A ha z,hz]
    exact h
  constructor
  · intro _ z hz hn
    exact False.elim ((bad z hz).not_ge (hn i))
  · have hh : ¬hit A x := by
      rintro ⟨_,z,hz,hp⟩
      exact (bad z hz).not_ge (hp i).le
    simp [score, hh]

theorem gen_local (A : Matrix I I ℝ) (y : I → ℝ) (hy : regular A y) :
    ∃ V : Set (I → ℝ), IsOpen V ∧ y ∈ V ∧ ∀ z ∈ V, regular A z ∧ score A z = score A y := by
  classical
  by_cases ha : A.det ≠ 0
  · have hc (i : I) : Continuous (fun x : I → ℝ => (A⁻¹ *ᵥ x) i) :=
      (continuous_apply i).comp (gen_cont A⁻¹)
    by_cases hn : ∀ i, 0 ≤ (A⁻¹ *ᵥ y) i
    · have hp := hy ha _ (gen_right A ha y) hn
      let V := fun i : I => {x : I → ℝ | 0 < (A⁻¹ *ᵥ x) i}
      have ho (i : I) : IsOpen (V i) := isOpen_lt continuous_const (hc i)
      refine ⟨⋂ i, V i, isOpen_iInter_of_finite ho, Set.mem_iInter.mpr hp, ?_⟩
      intro z hz
      rw [(gen_pos A ha y hp).2]
      exact gen_pos A ha z (Set.mem_iInter.mp hz)
    · push Not at hn
      obtain ⟨i,hi⟩ := hn
      refine ⟨{x : I → ℝ | (A⁻¹ *ᵥ x) i < 0}, isOpen_lt (hc i) continuous_const,hi,?_⟩
      intro z hz
      rw [(gen_neg A ha y i hi).2]
      exact gen_neg A ha z i hz
  · refine ⟨Set.univ, isOpen_univ, Set.mem_univ _,?_⟩
    intro z _
    exact ⟨fun h => False.elim (ha h),by simp [score, hit, ha]⟩

/- A ray already regular needs no change. At a nonregular ray one coefficient
   vanishes and the others are nonnegative. Moving all coefficients into
   the positive cone gives a nearby regular one. -/
theorem gen_one (A : Matrix I I ℝ) (U : Set (I → ℝ)) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ y ∈ U, regular A y := by
  obtain ⟨x,hx⟩ := hne
  by_cases h : regular A x
  · exact ⟨x,hx,h⟩
  · unfold regular at h
    push Not at h
    obtain ⟨ha,z,hz,h0,_⟩ := h
    let f : ℝ → I → ℝ := fun t => A *ᵥ (fun i => z i + t)
    have hc : Continuous f := (gen_cont A).comp
      (show Continuous (fun t : ℝ => fun i => z i + t) from
        continuous_pi fun _ => continuous_const.add continuous_id)
    have hf0 : (0 : ℝ) ∈ f ⁻¹' U := by
      change A *ᵥ (fun i => z i + 0) ∈ U
      simpa only [add_zero, hz] using hx
    obtain ⟨d,hd,hball⟩ := Metric.isOpen_iff.mp (ho.preimage hc) 0 hf0
    have hm : d/2 ∈ Metric.ball (0:ℝ) d := by
      rw [Metric.mem_ball, Real.dist_eq,sub_zero,abs_of_pos (half_pos hd)]
      exact half_lt_self hd
    refine ⟨f (d/2),hball hm,(gen_pos A ha _ ?_).1⟩
    intro i
    dsimp only [f]
    rw [gen_left A ha]
    exact add_pos_of_nonneg_of_pos (h0 i) (half_pos hd)

theorem gen_many {T : Type} (A : T → Matrix I I ℝ) (s : Finset T)
    (U : Set (I → ℝ)) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ y ∈ U, ∀ a ∈ s, regular (A a) y := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty =>
    obtain ⟨x,hx⟩ := hne
    exact ⟨x,hx,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨x,hx,hr⟩ := gen_one (A a) U ho hne
    obtain ⟨V,hV,hm,hh⟩ := gen_local _ x hr
    obtain ⟨y,⟨hy,hv⟩,hys⟩ := ih (U ∩ V) (ho.inter hV) ⟨x,hx,hm⟩
    refine ⟨y,hy,?_⟩
    intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact (hh y hv).1
    · exact hys b hb

theorem perturb {T : Type} [Finite T] (A : T → Matrix I I ℝ) (y : I → ℝ)
    (U : Set (I → ℝ)) (hU : IsOpen U) (hy : y ∈ U) :
    ∃ y' ∈ U, (∀ a, regular (A a) y') ∧
      (∀ a, regular (A a) y → score (A a) y' = score (A a) y) := by
  classical
  let _ := Fintype.ofFinite T
  have h (a : T) : ∃ V : Set (I → ℝ), IsOpen V ∧ y ∈ V ∧ ∀ z ∈ V,
      regular (A a) y → score (A a) z = score (A a) y := by
    by_cases hr : regular (A a) y
    · obtain ⟨V,hV,hm,hf⟩ := gen_local _ _ hr
      exact ⟨V,hV,hm,fun z hz _ => (hf z hz).2⟩
    · exact ⟨Set.univ,isOpen_univ,Set.mem_univ _,fun _ _ hr' => False.elim (hr hr')⟩
  choose V ho hm hv using h
  obtain ⟨x,⟨hx,hx'⟩,hr⟩ := gen_many A univ (U ∩ ⋂ a, V a)
    (hU.inter (isOpen_iInter_of_finite ho)) ⟨y,hy,Set.mem_iInter.mpr hm⟩
  exact ⟨x,hx,fun a => hr a (mem_univ _),fun a => hv a x (Set.mem_iInter.mp hx' a)⟩

/- Linear algebra of the d+1 vertices A_1,...,A_d,p.
   none labels the extra vertex. Deleting it leaves A. Deleting some j
   gives A with column j replaced by p, in that same position. -/
def evaluate (A : Matrix I I ℝ) (p : I → ℝ) (z : Option I → ℝ) : I → ℝ :=
  A *ᵥ (fun i => z (some i)) + z none • p

def pick : Option I → I → Option I
  | none, j => some j
  | some i, j => if j = i then none else some j

def insertZero : Option I → (I → ℝ) → Option I → ℝ
  | none, _, none => 0
  | none, u, some j => u j
  | some i, u, none => u i
  | some i, u, some j => if j = i then 0 else u j

omit [Fintype I] in
theorem pick_ne (a : Option I) (i : I) : pick a i ≠ a := by
  cases a with
  | none => simp [pick]
  | some j => by_cases h : i = j <;> simp [pick,h]

omit [Fintype I] in
theorem pick_onto (a b : Option I) (h : b ≠ a) : ∃ j, pick a j = b := by
  cases a with
  | none =>
    cases b with
    | none => exact (h rfl).elim
    | some i => exact ⟨i,rfl⟩
  | some i =>
    cases b with
    | none => exact ⟨i, by simp [pick]⟩
    | some j =>
      have hn : j ≠ i := by simpa using h
      exact ⟨j, by simp [pick,hn]⟩

omit [Fintype I] in
theorem insert_zero (a : Option I) (u : I → ℝ) : insertZero a u a = 0 := by
  cases a <;> simp [insertZero]

omit [Fintype I] in
theorem pick_insert (a : Option I) (u : I → ℝ) : (fun i => insertZero a u (pick a i)) = u := by
  funext j
  cases a with
  | none => rfl
  | some i => by_cases h : j = i <;> simp [insertZero,pick,h]

theorem eval_face (A : Matrix I I ℝ) (p : I → ℝ) (a : Option I)
    (z : Option I → ℝ) (hz : z a = 0) :
    face A p a *ᵥ (fun j => z (pick a j)) = evaluate A p z := by
  cases a with
  | none => simp [face,pick,evaluate,hz]
  | some i =>
    ext r
    change (∑ j, A.updateCol i p r j * z (pick (some i) j)) =
      (∑ j, A r j * z (some j)) + z none * p r
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ (fun j => A r j * z (some j)) (Finset.mem_univ i)]
    simp only [Matrix.updateCol_self, hz, mul_zero, add_zero, show pick (some i) i = none by
      simp [pick], mul_comm (z none)]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hji := (mem_erase.mp hj).1
    simp [pick,hji]

theorem eval_coeff (A : Matrix I I ℝ) (p : I → ℝ) :
    evaluate A p (coeff A p) = 0 := by
  have he : (fun j => coeff A p (some j)) = A.cramer p := by
    funext j
    simp [coeff,Matrix.cramer_apply]
  rw [evaluate,he,Matrix.mulVec_cramer]
  simp [coeff,neg_smul]

omit [DecidableEq I] in
theorem mass_mul (A : Matrix I I ℝ) (x : I → ℝ) :
    ∑ i, (A *ᵥ x) i = ∑ j, (∑ i, A i j) * x j := by
  simp only [Matrix.mulVec,dotProduct,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem coeff_sum (A : Matrix I I ℝ) (p : I → ℝ) (ha : affine A)
    (hp : ∑ i, p i = 1) : ∑ i, coeff A p i = 0 := by
  have h := mass_mul A (A.cramer p)
  rw [Matrix.mulVec_cramer] at h
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,hp,ha _,one_mul,mul_one] at h
  rw [Fintype.sum_option]
  simp only [coeff,← Matrix.cramer_apply]
  rw [← h,neg_add_cancel]

def slide (A : Matrix I I ℝ) (p : I → ℝ) (x : Option I → ℝ) (t : ℝ) :=
  fun a => x a + t*coeff A p a

theorem eval_slide (A : Matrix I I ℝ) (p : I → ℝ) (x : Option I → ℝ) (t : ℝ) :
    evaluate A p (slide A p x t) = evaluate A p x := by
  have h := eval_coeff A p
  have h1 : (fun i => slide A p x t (some i)) =
      (fun i => x (some i)) + t • (fun i => coeff A p (some i)) := rfl
  unfold evaluate at *
  rw [h1,Matrix.mulVec_add, Matrix.mulVec_smul]
  change _ + (x none + t*coeff A p none) • p = _
  rw [add_smul,mul_smul,add_add_add_comm,← smul_add,h,smul_zero,add_zero]

theorem coef_ne (A : Matrix I I ℝ) (p : I → ℝ) (a : Option I) :
    coeff A p a ≠ 0 ↔ (face A p a).det ≠ 0 := by
  cases a <;> simp [coeff,face]

theorem active_iff (A : Matrix I I ℝ) (p y : I → ℝ) (x : Option I → ℝ)
    (hx : evaluate A p x = y) (a : Option I) :
    active x (coeff A p) a ↔ hit (face A p a) y := by
  constructor
  · rintro ⟨h,t,hz,hp⟩
    refine ⟨(coef_ne A p a).mp h,fun j => slide A p x t (pick a j),?_,
      fun i => hp _ (pick_ne a i)⟩
    rw [eval_face A p a _ hz,eval_slide,hx]
  · rintro ⟨hd,z,hz,hpos⟩
    have hw := (coef_ne A p a).mpr hd
    let t := -x a / coeff A p a
    have ht : slide A p x t a = 0 := by
      unfold slide t
      rw [div_mul_cancel₀ _ hw,add_neg_cancel]
    have hi := Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
    have he : (fun i => slide A p x t (pick a i)) = z := by
      apply hi
      rw [eval_face _ _ _ _ ht,eval_slide,hx,hz]
    refine ⟨hw,t,ht,?_⟩
    intro b hb
    obtain ⟨i,rfl⟩ := pick_onto a b hb
    change 0 < slide A p x t (pick a i)
    exact (congrFun he i).symm ▸ hpos i

theorem clean_of_regular (A : Matrix I I ℝ) (p y : I → ℝ) (x : Option I → ℝ)
    (hx : evaluate A p x = y) (hr : ∀ a, regular (face A p a) y) :
    clean x (coeff A p) := by
  intro t a ha hzero hn b hb
  obtain ⟨i,rfl⟩ := pick_onto a b hb
  have hz : slide A p x t a = 0 := hzero
  have hs := eval_face A p a (slide A p x t) hz
  rw [eval_slide,hx] at hs
  exact hr a ((coef_ne A p a).mp ha) _ hs (fun j => hn _) i

theorem has_witness (A : Matrix I I ℝ) (p y : I → ℝ) (a : Option I)
    (h : hit (face A p a) y) : ∃ x, evaluate A p x = y := by
  obtain ⟨_,z,he,_⟩ := h
  refine ⟨insertZero a z,?_⟩
  rw [← eval_face _ _ _ _ (insert_zero a z),pick_insert,he]

theorem sgn_neg (x : ℝ) : sgn (-x) = -sgn x := by
  unfold sgn
  split_ifs <;> first | rfl | norm_num
  all_goals linarith

theorem cone_regular (A : Matrix I I ℝ) (p y : I → ℝ) (ha : affine A)
    (hp : ∑ i, p i = 1) (hr : ∀ a, regular (face A p a) y) :
    score A y = ∑ j, score (A.updateCol j p) y := by
  classical
  by_cases hex : ∃ a, hit (face A p a) y
  · obtain ⟨a,ha'⟩ := hex
    obtain ⟨x,hx⟩ := has_witness _ _ _ a ha'
    have h := balance x (coeff A p) (coeff_sum A p ha hp) (clean_of_regular A p y x hx hr)
    rw [Fintype.sum_option] at h
    have e (j : I) : endpoint x (coeff A p) (some j) = score (A.updateCol j p) y := by
      simp only [endpoint,score,active_iff A p y x hx,face,coeff]
    have e0 : endpoint x (coeff A p) none = -score A y := by
      simp only [endpoint,score,active_iff A p y x hx,face,coeff,sgn_neg]
      split <;> simp
    simp only [e,e0] at h
    exact (neg_add_eq_zero.mp h)
  · push Not at hex
    have hnone : ¬ hit A y := hex none
    have hsome (i : I) : ¬ hit (A.updateCol i p) y := hex (some i)
    simp [score,hnone,hsome]

/- A cell with both sets of samples inside a single chart uses the
   determinant identity. If even one column leaves this chart, all
   columns have a common small coordinate and no cone can reach y. -/
def thin (r : ℝ) (A B : I → I → ℝ) : Prop :=
  ∀ j k i, ∀ u ∈ ({A j,B j} : Set (I → ℝ)), ∀ v ∈ ({A k,B k} : Set (I → ℝ)),
    |u i - v i| ≤ r

def deep (r : ℝ) (y : I → ℝ) : Prop := ∀ i, r * (∑ k, y k) < y i

def goodChart (A B : I → I → ℝ) : Prop := ∀ j i, 0 ≤ A j i ∧ 0 ≤ B j i

def units (A : I → I → ℝ) : Prop := ∀ j, ∑ i, |A j i| = 1

def sample (A B : I → I → ℝ) (S : Finset I) (j : I) := if j ∈ S then B j else A j

omit [Fintype I] in
theorem sample_mem (A B : I → I → ℝ) (S : Finset I) (j : I) :
    sample A B S j ∈ ({A j,B j} : Set (I → ℝ)) := by
  by_cases h : j ∈ S <;> simp [sample,h]

theorem mix_expr (A B : I → I → ℝ) (S : Finset I) :
    mix (mask ∘ A) (mask ∘ B) S =
      Matrix.of (fun k j => mask (sample A B S j) k) := by
  ext k j
  by_cases h : j ∈ S <;> simp [sample,mix,h]

omit [Fintype I] [DecidableEq I] in
theorem thin_bad {A B : I → I → ℝ} {r : ℝ} (ht : thin r A B)
    (h : ¬ goodChart A B) :
    ∃ i, ∀ j, A j i ≤ r ∧ B j i ≤ r := by
  have bad : ∃ k i, ∃ v ∈ ({A k, B k} : Set (I → ℝ)), v i < 0 := by
    by_contra! he
    apply h
    exact fun k i => ⟨he k i (A k) (by simp),he k i (B k) (by simp)⟩
  obtain ⟨k,i,v,hv,hneg⟩ := bad
  refine ⟨i,?_⟩
  intro j
  have hl := (abs_le.mp (ht j k i (A j) (by simp) v hv)).2
  have hr := (abs_le.mp (ht j k i (B j) (by simp) v hv)).2
  constructor <;> linarith

omit [DecidableEq I] in
theorem mask_mass (u : I → ℝ) (h : ∑ i, |u i| = 1) (hn : ∀ i, 0 ≤ u i) :
    ∑ i, mask u i = 1 := by
  simp only [mask,if_pos hn]
  simpa only [fun i => abs_of_nonneg (hn i)] using h

theorem local_cone (A B : I → I → ℝ) (S : Finset I) (i : I) (y : I → ℝ) {r : ℝ}
    (ha : units A) (hb : units B) (ht : thin r A B) (hy : deep r y)
    (hr : ∀ a, regular (face (mix (mask ∘ A) (mask ∘ B) S) (mask (B i)) a) y) :
    score (mix (mask ∘ A) (mask ∘ B) S) y =
      ∑ k, score ((mix (mask ∘ A) (mask ∘ B) S).updateCol k (mask (B i))) y := by
  have hm : units (sample A B S) := by
    intro j
    unfold sample
    by_cases h : j ∈ S
    · simpa only [if_pos h] using hb j
    · simpa only [if_neg h] using ha j
  by_cases h : goodChart A B
  · apply cone_regular _ _ _ _ _ hr
    · rw [mix_expr]
      intro j
      apply mask_mass _ (hm j)
      intro k
      unfold sample
      split
      · exact (h j k).2
      · exact (h j k).1
    · exact mask_mass _ (hb i) (fun k => (h i k).2)
  obtain ⟨l,hl⟩ := thin_bad ht h
  have hsmall (j : I) : sample A B S j l ≤ r := by
    unfold sample
    split
    · exact (hl j).2
    · exact (hl j).1
  have hzero (W : I → I → ℝ) (hw : units W) (hwl : ∀ j, W j l ≤ r) :
      score (Matrix.of (fun k j => mask (W j) k)) y = 0 := by
    exact if_neg (blocked W hw r y l (hy l) hwl)
  rw [mix_expr,hzero _ hm hsmall]
  symm
  apply sum_eq_zero
  intro k _
  let V := fun j => if j = k then B i else sample A B S j
  have he :
      (Matrix.of (fun a j => mask (sample A B S j) a)).updateCol k (mask (B i)) =
        Matrix.of (fun a j => mask (V j) a) := by
    ext a j
    by_cases hj : j = k <;> simp [V,hj]
  rw [he]
  apply hzero
  · intro j
    by_cases hj : j = k
    · simpa only [V,if_pos hj] using hb i
    · simpa only [V,if_neg hj] using hm j
  · intro j
    unfold V
    split
    · exact (hl i).2
    · exact hsmall j

def original (A : I → I → ℝ) : Matrix I I ℝ :=
  Matrix.of fun k j => mask (A j) k

def signed {C : Type} [Fintype C] (w : C → ℤ) (A : C → I → I → ℝ) (y : I → ℝ) : ℤ :=
  ∑ c, w c * score (original (A c)) y

def matched {C : Type} (w : C → ℤ) (A B : C → I → I → ℝ) : Prop :=
  ∀ k : I, ∃ e : C ≃ C, ∀ c, w (e c) = -w c ∧
    ∀ j, j ≠ k → A (e c) j = A c j ∧ B (e c) j = B c j

omit [DecidableEq I] in
theorem deep_open (r : ℝ) : IsOpen {y : I → ℝ | deep r y} := by
  let U := fun i : I => {y : I → ℝ | r * (∑ k, y k) < y i}
  have he : {y : I → ℝ | deep r y} = ⋂ i, U i := by
    ext y
    simp [U,deep]
  rw [he]
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_lt (continuous_const.mul (continuous_finsetSum _ (fun i _ =>
    continuous_apply i))) (continuous_apply i)

/- The target y is identical on the two sides of the conclusion.
   Auxiliary directions can avoid simultaneous lower-dimensional events.
   The perturbation theorem preserves every endpoint score individually. -/
theorem fixed_interior {C : Type} [Fintype C] [Nonempty I] (w : C → ℤ)
    (A B : C → I → I → ℝ) (hp : matched w A B)
    (ha : ∀ c, units (A c)) (hb : ∀ c, units (B c))
    (y : I → ℝ) (r : ℝ) (ht : ∀ c, thin r (A c) (B c)) (hy : deep r y)
    (ra : ∀ c, regular (original (A c)) y)
    (rb : ∀ c, regular (original (B c)) y) :
    signed w A y = signed w B y := by
  classical
  let M := fun c S => mix (mask ∘ A c) (mask ∘ B c) S
  let X := fun a : C × Finset I × I × Option I =>
    face (M a.1 a.2.1) (mask (B a.1 a.2.2.1)) a.2.2.2
  obtain ⟨z,hz,hr,he⟩ := perturb X y _ (deep_open r) hy
  have hm (c : C) (S : Finset I) (i : I) (a : Option I) :
      regular (face (M c S) (mask (B c i)) a) z := hr (c,S,i,a)
  have step (c : C) (S : Finset I) (i : I) :
      score (M c S) z = ∑ k, score ((M c S).updateCol k (mask (B c i))) z :=
    local_cone _ _ _ _ _ (ha c) (hb c) (ht c) hz (hm c S i)
  have hp' : matched w (fun c => mask ∘ A c) (fun c => mask ∘ B c) := by
    intro k
    obtain ⟨e,h⟩ := hp k
    refine ⟨e,?_⟩
    intro c
    refine ⟨(h c).1,?_⟩
    intro j hj
    exact ⟨congrArg mask ((h c).2 j hj).1,congrArg mask ((h c).2 j hj).2⟩
  have canc := cancel (fun c => mask ∘ A c) (fun c => mask ∘ B c) w hp' z step
  have eq0 (c : C) : M c ∅ = original (A c) := by
    ext i j
    simp [M,mix,original]
  have eq1 (c : C) : M c univ = original (B c) := by
    ext i j
    simp [M,mix,original]
  let i := Classical.choice (inferInstance : Nonempty I)
  have applyEq (c : C) (S : Finset I) : regular (M c S) y →
      score (M c S) z = score (M c S) y := he (c,S,i,none)
  calc
    signed w A y = ∑ c, w c * score (M c ∅) z := by
      apply sum_congr rfl
      intro c _
      have h := applyEq c ∅
      rw [eq0] at h ⊢
      rw [h (ra c)]
    _ = ∑ c, w c * score (M c univ) z := canc
    _ = signed w B y := by
      apply sum_congr rfl
      intro c _
      have h := applyEq c univ
      rw [eq1] at h ⊢
      rw [h (rb c)]

/- The usual criterion: first choose y, then require small displacements
   and a mesh making the sampled oscillation sufficiently small. -/
theorem protected_count {C : Type} [Fintype C] [Nonempty I]
    (w : C → ℤ) (F A B : C → I → I → ℝ)
    (hp : matched w A B) (ha : ∀ c, units (A c)) (hb : ∀ c, units (B c))
    (y : I → ℝ) (hy : ∑ i, y i = 1) (osc b : ℝ)
    (margin : ∀ i, osc + 2*b < y i)
    (var : ∀ c j k i, |F c j i - F c k i| ≤ osc)
    (moveA : ∀ c j i, |A c j i - F c j i| ≤ b)
    (moveB : ∀ c j i, |B c j i - F c j i| ≤ b)
    (ra : ∀ c, regular (original (A c)) y)
    (rb : ∀ c, regular (original (B c)) y) :
    signed w A y = signed w B y := by
  apply fixed_interior w A B hp ha hb y (osc+2*b) _ _ ra rb
  · intro c j k i u hu v hv
    have bound (l : I) (x : I → ℝ) (hx : x ∈ ({A c l,B c l} : Set (I → ℝ))) :
        |x i - F c l i| ≤ b := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl|rfl
      · exact moveA c l i
      · exact moveB c l i
    have hu' := abs_le.mp (bound j u hu)
    have hv' := abs_le.mp (bound k v hv)
    have hf' := abs_le.mp (var c j k i)
    rw [abs_le]
    constructor <;> linarith [hu'.1,hu'.2,hv'.1,hv'.2,hf'.1,hf'.2]
  · intro i
    rw [hy,mul_one]
    exact margin i

#print axioms balance
#print axioms cone_regular
#print axioms blocked
#print axioms cancel
#print axioms perturb
#print axioms fixed_interior
#print axioms protected_count
#check @Interior.protected_count

end Interior
end


