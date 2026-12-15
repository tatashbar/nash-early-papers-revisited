/-
This standalone development proves the fixed point theorem for the probability
simplex and the existence of mixed Nash equilibria for finite games.
The finite argument uses weighted flags, paired facets and determinant sums.
The extra flagCover check reconstructs actual simplex points but the incidence
proof does not depend on invoking coverage. This is an independent verification,
not a transcription of Brouwer's historical degree theory.
-/
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

noncomputable section
namespace Tri
open Finset
abbrev Axis (n : ℕ) := Fin (n+1)

structure Mesh (n : ℕ) (C V : Type) where
  vertex : C → Axis n → V
  weight : C → ℤ
  pt : V → Axis n → ℝ

variable {n : ℕ} {C V : Type}

def Paired (P : Mesh n C V) : Prop :=
  ∀ k : Axis n, ∃ e : C ≃ C, ∀ c : C,
  (e c = c ∧ ∃ i : Axis n, ∀ j, j ≠ k → P.pt (P.vertex c j) i = 0) ∨
  (P.weight (e c) = -P.weight c ∧ ∀ j, j ≠ k → P.vertex (e c) j = P.vertex c j)

def Valid (P : Mesh n C V) : Prop := ∀ v, P.pt v ∈ stdSimplex ℝ (Axis n)

def Small (P : Mesh n C V) (D : ℝ) : Prop :=
  ∀ c j k i, |P.pt (P.vertex c j) i - P.pt (P.vertex c k) i| ≤ D

def rate (n : ℕ) : ℝ := (n:ℝ) / ((n:ℝ)+1)

def pref (s : Equiv.Perm (Axis n)) (k : Axis n) : Finset (Axis n) :=
  univ.filter fun i => s.symm i ≤ k

abbrev Face (n : ℕ) (V : Type) := Finset (Axis n) × (Axis n → V)

def avg (P : Mesh n C V) (d : V) (x : Face n V) (i : Axis n) : ℝ :=
  if x.1.Nonempty then (∑ a ∈ x.1, P.pt (x.2 a) i) / (x.1.card : ℝ) else P.pt d i

def flag (P : Mesh n C V) (d : V) (c : C) (s : Equiv.Perm (Axis n)) (k : Axis n) : Face n V :=
  (pref s k, fun i => if i ∈ pref s k then P.vertex c i else d)

def refineMesh (P : Mesh n C V) (d : V) :
    Mesh n (C × Equiv.Perm (Axis n)) (Face n V) where
  vertex x := flag P d x.1 x.2
  weight x := P.weight x.1 * (↑(Equiv.Perm.sign x.2) : ℤ)
  pt := avg P d

/- Swapping adjacent ranks of a flag changes just one prefix. The
   omitted last rank instead exposes a face of the original cell. -/
theorem pair_pref_swap (s : Equiv.Perm (Axis n)) (k l j : Axis n)
    (hl : l.val = k.val + 1) (hj : j ≠ k) :
    pref (s * Equiv.swap k l) j = pref s j := by
  ext i
  simp only [pref, mem_filter, mem_univ, true_and]
  change (Equiv.swap k l (s.symm i) ≤ j) ↔ s.symm i ≤ j
  have hne : j.val ≠ k.val := fun e => hj (Fin.ext e)
  by_cases h : s.symm i = k
  · rw [h, Equiv.swap_apply_left]
    simp only [Fin.le_def]
    omega
  by_cases g : s.symm i = l
  · rw [g, Equiv.swap_apply_right]
    simp only [Fin.le_def]
    omega
  rw [Equiv.swap_apply_of_ne_of_ne h g]

theorem pair_pref_earlier (s : Equiv.Perm (Axis n)) {j : Axis n}
    (hj : j ≠ Fin.last n) {a : Axis n} (ha : a ∈ pref s j) :
    a ≠ s (Fin.last n) := by
  intro he
  rw [he] at ha
  have hv : Fin.last n ≤ j := by simpa [pref] using ha
  exact hj (le_antisymm (Fin.le_last j) hv)

theorem pair_flag_zero (P : Mesh n C V) (d : V) (c : C) (s : Equiv.Perm (Axis n))
    (i j : Axis n) (hj : j ≠ Fin.last n)
    (hi : ∀ a, a ≠ s (Fin.last n) → P.pt (P.vertex c a) i = 0) :
    avg P d (flag P d c s j) i = 0 := by
  have hne : (pref s j).Nonempty := ⟨s j, by simp [pref]⟩
  rw [avg, if_pos (show (flag P d c s j).1.Nonempty from hne)]
  simp only [flag]
  rw [sum_eq_zero, zero_div]
  intro a ha
  rw [if_pos ha]
  exact hi a (pair_pref_earlier s hj ha)

theorem pair_flag_agree (P : Mesh n C V) (d : V) (c c' : C) (s : Equiv.Perm (Axis n))
    (j : Axis n) (hj : j ≠ Fin.last n)
    (h : ∀ a, a ≠ s (Fin.last n) → P.vertex c' a = P.vertex c a) :
    flag P d c' s j = flag P d c s j := by
  refine Prod.ext rfl ?_
  funext a
  by_cases ha : a ∈ pref s j
  · simp only [flag]
    rw [if_pos ha, if_pos ha, h a (pair_pref_earlier s hj ha)]
  · simp only [flag]
    rw [if_neg ha, if_neg ha]

theorem paired_refine (P : Mesh n C V) (d : V) (hp : Paired P) :
    Paired (refineMesh P d) := by
  intro k
  by_cases hk : k = Fin.last n
  · subst k
    choose e he using hp
    refine ⟨Equiv.prodCongrLeft (fun s : Equiv.Perm (Axis n) => e (s (Fin.last n))), ?_⟩
    rintro ⟨c, s⟩
    rcases he (s (Fin.last n)) c with ⟨hc, i, hi⟩ | ⟨hw, hv⟩
    · left
      refine ⟨?_, i, ?_⟩
      · simp [hc]
      · intro j hj
        exact pair_flag_zero P d c s i j hj hi
    · right
      constructor
      · simp [refineMesh, hw]
      · intro j hj
        exact pair_flag_agree P d c _ s j hj hv
  · have hklt : k.val < n := Fin.lt_last_iff_ne_last.mpr hk
    let l : Axis n := ⟨k.val + 1, Nat.succ_lt_succ hklt⟩
    have hl : l.val = k.val + 1 := rfl
    have hkl : k ≠ l := Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_succ_self _))
    refine ⟨Equiv.prodCongr (Equiv.refl C)
      (Equiv.mulRight (Equiv.swap k l : Equiv.Perm (Axis n))), ?_⟩
    rintro ⟨c, s⟩
    right
    constructor
    · change P.weight c * (↑(Equiv.Perm.sign (s * Equiv.swap k l)) : ℤ) =
        -(P.weight c * (↑(Equiv.Perm.sign s) : ℤ))
      simp [map_mul, Equiv.Perm.sign_swap hkl]
    · intro j hj
      change flag P d c (s * Equiv.swap k l) j = flag P d c s j
      unfold flag
      rw [pair_pref_swap s k l j hl hj]

/- If the maximal slot in each prefix never repeats, the flag must
   list all slots in their original order. -/
theorem peak_id (s : Equiv.Perm (Axis n)) (a : Axis n → Axis n)
    (h : Function.Injective a) (hmem : ∀ k, a k ∈ pref s k)
    (hmax : ∀ k i, i ∈ pref s k → i ≤ a k) : s = 1 := by
  have hm : Monotone a := by
    intro i j hij
    apply hmax
    have hi := hmem i
    simp only [pref, mem_filter, mem_univ, true_and] at hi ⊢
    exact le_trans hi hij
  have ha : a ≤ id := (hm.strictMono_of_injective h).le_id
  have hs : ∀ i : Axis n, s i ≤ i := by
    intro i
    exact le_trans (hmax i (s i) (by simp [pref])) (ha i)
  apply Equiv.ext
  intro i
  change s i = i
  by_contra hi
  have hlt : ∑ j, (s j).val < ∑ j : Axis n, j.val := by
    apply sum_lt_sum
    · intro j _
      exact hs j
    · exact ⟨i, mem_univ _, Fin.lt_def.mp (lt_of_le_of_ne (hs i) hi)⟩
  exact (ne_of_lt hlt) (Equiv.sum_comp s (fun j => j.val))

-- The average of every formal face belongs to the simplex, including
-- the default point used to extend the definition to the empty face.
theorem valid_refine (P : Mesh n C V) (d : V) (hp : Valid P) :
    Valid (refineMesh P d) := by
  intro x
  change avg P d x ∈ stdSimplex ℝ (Axis n)
  by_cases hx : x.1.Nonempty
  · have hc : 0 < (x.1.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hx)
    constructor
    · intro i
      simp only [avg, if_pos hx]
      exact div_nonneg (sum_nonneg fun a _ => (hp (x.2 a)).1 i) hc.le
    · simp only [avg, if_pos hx]
      simp only [div_eq_mul_inv, ← sum_mul]
      rw [sum_comm, ← div_eq_mul_inv]
      have hsum : ∀ a, ∑ i, P.pt (x.2 a) i = 1 := fun a => (hp (x.2 a)).2
      simp only [hsum, sum_const, nsmul_eq_mul, mul_one, div_self hc.ne']
  · have he : avg P d x = P.pt d := by
      funext i
      simp only [avg, if_neg hx]
    rw [he]
    exact hp d

theorem avg_pos (P : Mesh n C V) (d : V) (hp : Valid P) (x : Face n V) (j i : Axis n)
    (h : j ∈ x.1) (hpos : 0 < P.pt (x.2 j) i) : 0 < avg P d x i := by
  have hx : x.1.Nonempty := ⟨j, h⟩
  rw [avg, if_pos hx]
  apply div_pos _ (Nat.cast_pos.mpr (card_pos.mpr hx))
  exact hpos.trans_le (single_le_sum (f := fun a => P.pt (x.2 a) i)
    (fun a _ => (hp (x.2 a)).1 i) h)

theorem geo_pref_ne (s : Equiv.Perm (Axis n)) (j : Axis n) :
    (pref s j).Nonempty := by
  exact ⟨s j, by simp [pref]⟩

theorem geo_flag_avg (P : Mesh n C V) (d : V) (c : C)
    (s : Equiv.Perm (Axis n)) (j i : Axis n) :
    avg P d (flag P d c s j) i =
      (∑ a ∈ pref s j, P.pt (P.vertex c a) i) / ((pref s j).card : ℝ) := by
  have hne : (flag P d c s j).1.Nonempty := geo_pref_ne s j
  rw [avg, if_pos hne]
  simp only [flag]
  congr 1
  apply sum_congr rfl
  intro a ha
  rw [if_pos ha]

-- A single parent coordinate differs from its face mean by at most D.
theorem geo_parent (f : Axis n → ℝ) (S : Finset (Axis n)) (hs : S.Nonempty)
    (D : ℝ) (h : ∀ a b, |f a - f b| ≤ D) (b : Axis n) :
    |(∑ a ∈ S, f a) / (S.card : ℝ) - f b| ≤ D := by
  have hc : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  apply le_of_mul_le_mul_right _ hc
  conv_lhs => rhs; rw [← abs_of_pos hc]
  rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hc.ne',
    mul_comm (f b), mul_comm D]
  have hconst : ∀ z : ℝ, (S.card : ℝ) * z = ∑ _a ∈ S, z := by
    intro z
    rw [sum_const, nsmul_eq_mul]
  rw [hconst (f b), ← sum_sub_distrib, hconst D]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => h a b)

-- Every nonempty S ⊆ T uses at least one of at most n+1 slots.
theorem geo_rate (S T : Finset (Axis n)) (hs : S.Nonempty) (hst : S ⊆ T) :
    ((T \ S).card : ℝ) ≤ rate n * (T.card : ℝ) := by
  have hSu : (1 : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast (show 1 ≤ S.card from card_pos.mpr hs)
  have hTu : (T.card : ℝ) ≤ (n : ℝ) + 1 := by
    have h := card_le_univ T
    simp only [Axis, Fintype.card_fin] at h
    exact_mod_cast h
  rw [card_sdiff_of_subset hst, Nat.cast_sub (card_le_card hst), rate, div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
  linarith [mul_le_mul_of_nonneg_right hSu (show 0 ≤ (n : ℝ) + 1 by positivity)]

-- In the sum of differences from the mean of S, the S terms cancel.
-- Thus the worst possible contraction factor is |T ∖ S| / |T|.
theorem geo_nested (f : Axis n → ℝ) (S T : Finset (Axis n)) (hs : S.Nonempty)
    (hst : S ⊆ T) (D : ℝ) (hD : 0 ≤ D) (h : ∀ a b, |f a - f b| ≤ D) :
    |(∑ a ∈ S, f a) / (S.card : ℝ) - (∑ a ∈ T, f a) / (T.card : ℝ)| ≤ rate n * D := by
  have hS : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hT : 0 < (T.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (hs.mono hst))
  let A := (∑ a ∈ S, f a) / (S.card : ℝ)
  have hcancel : (∑ a ∈ S, (A - f a)) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm, show A =
      (∑ a ∈ S, f a) / (S.card : ℝ) from rfl, div_mul_cancel₀ _ hS.ne', sub_self]
  have hid : |A - (∑ a ∈ T, f a) / (T.card : ℝ)| * (T.card : ℝ)
      = |∑ a ∈ T \ S, (A - f a)| := by
    rw [sum_sdiff_eq_sub hst, hcancel, sub_zero, sum_sub_distrib, sum_const,
      nsmul_eq_mul, mul_comm _ A]
    conv_lhs => rhs; rw [← abs_of_pos hT]
    rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hT.ne']
  apply le_of_mul_le_mul_right _ hT
  calc
    _ = _ := hid
    _ ≤ ∑ _a ∈ T \ S, D :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => geo_parent f S hs D h a)
    _ = ((T \ S).card : ℝ) * D := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (rate n * (T.card : ℝ)) * D :=
      mul_le_mul_of_nonneg_right (geo_rate S T hs hst) hD
    _ = _ := by ring

theorem small_refine (P : Mesh n C V) (d : V) (D : ℝ) (hD : 0 ≤ D) (hp : Small P D) :
    Small (refineMesh P d) (rate n * D) := by
  rintro ⟨c, s⟩ j k i
  change |avg P d (flag P d c s j) i - avg P d (flag P d c s k) i| ≤ _
  rw [geo_flag_avg, geo_flag_avg]
  have hsub : ∀ a b : Axis n, a ≤ b → pref s a ⊆ pref s b := by
    intro a b hab u hu
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2.trans hab⟩
  have h := fun a b => hp c a b i
  rcases le_total j k with hjk | hkj
  · exact geo_nested (fun a => P.pt (P.vertex c a) i) _ _
      (geo_pref_ne s j) (hsub j k hjk) D hD h
  · rw [abs_sub_comm]
    exact geo_nested (fun a => P.pt (P.vertex c a) i) _ _
      (geo_pref_ne s k) (hsub k j hkj) D hD h

-- A point with nonincreasing coordinates is an explicit convex combination
-- of the uniform distributions on its initial segments. The weight at a tie
-- is zero. The construction therefore also treats boundary points.
def sortedNext (x : stdSimplex ℝ (Axis n)) (k : Axis n) : ℝ :=
  Fin.lastCases (motive := fun _ => ℝ) 0 (fun j => x.val j.succ) k

def sortedWeight (x : stdSimplex ℝ (Axis n)) (k : Axis n) : ℝ :=
  ((k.val + 1 : ℕ) : ℝ) * (x.val k - sortedNext x k)

theorem sortedWeight_nonneg (x : stdSimplex ℝ (Axis n)) (hx : Antitone x.val) (k : Axis n) :
    0 ≤ sortedWeight x k := by
  apply mul_nonneg (Nat.cast_nonneg _)
  apply sub_nonneg.mpr
  induction k using Fin.reverseInduction with
  | last =>
    rw [sortedNext, Fin.lastCases_last]
    exact x.property.1 _
  | cast j _ =>
    rw [sortedNext, Fin.lastCases_castSucc]
    exact hx (Fin.castSucc_le_succ j)

theorem sortedWeight_div (x : stdSimplex ℝ (Axis n)) (k : Axis n) :
    sortedWeight x k / ((k.val + 1 : ℕ) : ℝ) = x.val k - sortedNext x k := by
  have hc : (0 : ℝ) < ((k.val + 1 : ℕ) : ℝ) := by positivity
  rw [sortedWeight, mul_div_cancel_left₀ _ hc.ne']

theorem sortedReconstruct (x : stdSimplex ℝ (Axis n)) (i : Axis n) :
    x.val i = ∑ k : Axis n, if i ≤ k then sortedWeight x k / ((k.val + 1 : ℕ) : ℝ) else 0 := by
  let d := fun k : Axis n => sortedWeight x k / ((k.val + 1 : ℕ) : ℝ)
  change x.val i = ∑ k : Axis n, if i ≤ k then d k else 0
  induction i using Fin.reverseInduction with
  | last =>
    rw [sum_eq_single_of_mem (Fin.last n) (mem_univ _), if_pos le_rfl]
    · dsimp only [d]
      rw [sortedWeight_div, sortedNext, Fin.lastCases_last, sub_zero]
    · intro k _ h
      exact if_neg fun hle => h (le_antisymm (Fin.le_last _) hle)
  | cast j ih =>
    have heq (k : Axis n) : (if j.castSucc ≤ k then d k else 0) =
        (if j.castSucc = k then d k else 0) + (if j.succ ≤ k then d k else 0) := by
      by_cases h : j.castSucc = k
      · subst k
        simp [(Fin.castSucc_lt_succ (i := j)).not_ge]
      · have hle : j.castSucc ≤ k ↔ j.succ ≤ k := by
          have hne : j.val ≠ k.val := fun e => h (Fin.ext e)
          change j.val ≤ k.val ↔ j.val + 1 ≤ k.val
          omega
        simp only [if_neg h, zero_add, hle]
    simp_rw [heq]
    rw [sum_add_distrib, sum_ite_eq, if_pos (mem_univ _), ← ih]
    dsimp only [d]
    rw [sortedWeight_div, sortedNext, Fin.lastCases_castSucc, sub_add_cancel]

theorem sortedWeight_sum (x : stdSimplex ℝ (Axis n)) : ∑ k, sortedWeight x k = 1 := by
  have heq : ∑ i, x.val i = ∑ k, sortedWeight x k := by
    calc
      _ = ∑ i : Axis n, ∑ k : Axis n,
          if i ≤ k then sortedWeight x k / ((k.val + 1 : ℕ) : ℝ) else 0 :=
        sum_congr rfl fun i _ => sortedReconstruct x i
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro k _
        have hfilter : univ.filter (fun i => i ≤ k) = Iic k := by ext i; simp
        rw [← sum_filter, hfilter, sum_const, nsmul_eq_mul, Fin.card_Iic,
          mul_comm, div_mul_cancel₀ _ (by positivity)]
  exact heq.symm.trans x.property.2

theorem sortedBarycentric (x : stdSimplex ℝ (Axis n)) (hx : Antitone x.val) :
    (∀ k, 0 ≤ sortedWeight x k) ∧ (∑ k, sortedWeight x k = 1) ∧
    ∀ i, x.val i = ∑ k : Axis n,
      if i ≤ k then sortedWeight x k / ((k.val + 1 : ℕ) : ℝ) else 0 :=
  ⟨sortedWeight_nonneg x hx, sortedWeight_sum x, sortedReconstruct x⟩

-- Sorting gives a flag covering every point. No strict inequalities
-- or general-position hypothesis are imposed on the coordinates.
theorem flagCover (x : stdSimplex ℝ (Axis n)) :
    ∃ s : Equiv.Perm (Axis n), ∃ w : stdSimplex ℝ (Axis n), ∀ i : Axis n,
      x.val i = ∑ k : Axis n, if i ∈ pref s k then w.val k / ((k.val + 1 : ℕ) : ℝ) else 0 := by
  let f := fun i : Axis n => -x.val i
  let s := Tuple.sort f
  let y : stdSimplex ℝ (Axis n) :=
    ⟨x.val ∘ s, fun i => x.property.1 (s i),
      (Equiv.sum_comp s x.val).trans x.property.2⟩
  have hy : Antitone y.val := by
    intro i j hij
    exact neg_le_neg_iff.mp (Tuple.monotone_sort f hij)
  obtain ⟨hn, hs, he⟩ := sortedBarycentric y hy
  refine ⟨s, ⟨sortedWeight y, hn, hs⟩, ?_⟩
  intro i
  have h : y.val (s.symm i) = x.val i := by
    change x.val (s (s.symm i)) = x.val i
    rw [Equiv.apply_symm_apply]
  rw [← h, he]
  simp [pref]

/- The signed count. No assumption about a continuous degree function. -/
def mat (a : Axis n → Axis n) : Matrix (Axis n) (Axis n) ℤ :=
  Matrix.of fun i k => if i = a k then 1 else 0

def countLab [Fintype C] (P : Mesh n C V) (L : V → Axis n) : ℤ :=
  ∑ c, P.weight c * (mat (L ∘ P.vertex c)).det

def Legal (P : Mesh n C V) (L : V → Axis n) : Prop := ∀ v, 0 < P.pt v (L v)

theorem det_ones (a : Axis n → Axis n) (r : Axis n) :
    ((mat a).updateRow r (fun _ => 1)).det = (mat a).det := by
  have ones : (fun _ : Axis n => (1:ℤ)) = ∑ i, (1:ℤ) • mat a i := by
    funext k
    rw [Finset.sum_apply]
    simp [mat]
  rw [ones, Matrix.det_updateRow_sum (mat a) r (fun _ => 1), one_smul]

def minorLab (P : Mesh n C V) (L : V → Axis n) (c : C) (r k : Axis n) :=
  (mat (L ∘ P.vertex c)).submatrix r.succAbove k.succAbove

theorem minor_agrees (P : Mesh n C V) (L M : V → Axis n) (c d : C) (r k : Axis n)
    (h : ∀ j, j ≠ k → L (P.vertex c j) = M (P.vertex d j)) :
    minorLab P L c r k = minorLab P M d r k := by
  ext i j
  simp only [minorLab, Matrix.submatrix_apply, mat, Matrix.of_apply, Function.comp_apply,
    h _ (Fin.succAbove_ne k j)]

theorem minor_zero (P : Mesh n C V) (L : V → Axis n) (ok : Legal P L) (c : C)
    (r k i : Axis n) (hi : i ≠ r) (h : ∀ j, j ≠ k → P.pt (P.vertex c j) i = 0) :
    (minorLab P L c r k).det = 0 := by
  obtain ⟨a,ha⟩ := Fin.exists_succAbove_eq hi
  apply Matrix.det_eq_zero_of_row_eq_zero a
  intro j
  simp only [minorLab, Matrix.submatrix_apply, mat, Matrix.of_apply, Function.comp_apply]
  apply if_neg
  intro e
  have bad := ok (P.vertex c (k.succAbove j))
  rw [← e,ha,h _ (Fin.succAbove_ne k j)] at bad
  exact lt_irrefl _ bad

def co (P : Mesh n C V) (r k : Axis n) (L : V → Axis n) (c : C) : ℤ :=
  P.weight c * ((-1:ℤ) ^ (r.val + k.val) * (minorLab P L c r k).det)

theorem co_sum [Fintype C] (P : Mesh n C V) (L : V → Axis n) (r : Axis n) :
    countLab P L = ∑ k, ∑ c, co P r k L c := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  let A := mat (L ∘ P.vertex c)
  rw [← det_ones _ r, Matrix.det_succ_row _ r, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have minor : (A.updateRow r (fun _ => 1)).submatrix r.succAbove k.succAbove =
      minorLab P L c r k := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.updateRow_ne (Fin.succAbove_ne r i)]
    rfl
  simp only [co, Matrix.updateRow_self, mul_one]
  rw [show ((mat (L ∘ P.vertex c)).updateRow r (fun _ => 1)).submatrix
    r.succAbove k.succAbove = _ from minor]

theorem change_one [Fintype C] (P : Mesh n C V) (hp : Paired P)
    (L M : V → Axis n) (hL : Legal P L) (hM : Legal P M) (v : V)
    (outside : ∀ u, u ≠ v → L u = M u) :
    countLab P L = countLab P M := by
  let r := L v
  rw [co_sum P L r, co_sum P M r]
  apply Finset.sum_congr rfl
  intro k _
  obtain ⟨e,he⟩ := hp k
  let g := fun c => co P r k L c - co P r k M c
  have neg (c : C) : g (e c) = -g c := by
    rcases he c with ⟨hc,i,hi⟩ | ⟨hw,hs⟩
    · have eq : (minorLab P L c r k).det = (minorLab P M c r k).det := by
        by_cases hir : i = r
        · refine congrArg Matrix.det (minor_agrees P L M c c r k ?_)
          intro j hj
          apply outside
          intro hv
          have h := hi j hj
          rw [hv,hir] at h
          exact (ne_of_gt (hL v)) h
        · rw [minor_zero P L hL c r k i hir hi, minor_zero P M hM c r k i hir hi]
      simp [hc,g,co,eq]
    · have same (A : V → Axis n) : minorLab P A (e c) r k = minorLab P A c r k :=
        minor_agrees P A A _ _ r k (fun j hj => congrArg A (hs j hj))
      simp only [g,co,same,hw]
      ring
  have z := Equiv.sum_comp e g
  simp only [neg, Finset.sum_neg_distrib] at z
  have zero : ∑ c, g c = 0 := by linarith
  simpa only [g,Finset.sum_sub_distrib,sub_eq_zero] using zero

theorem count_invariant [Fintype C] [Fintype V] (P : Mesh n C V) (hp : Paired P)
    (L M : V → Axis n) (hL : Legal P L) (hM : Legal P M) :
    countLab P L = countLab P M := by
  classical
  let z := fun (T : Finset V) (v : V) => if v ∈ T then M v else L v
  have ok (T : Finset V) : Legal P (z T) := by
    intro v
    by_cases h : v ∈ T
    · simpa [z,h] using hM v
    · simpa [z,h] using hL v
  have every (T : Finset V) : countLab P L = countLab P (z T) := by
    induction T using Finset.induction_on with
    | empty => simp [z]
    | @insert v T h ih =>
      refine ih.trans (change_one P hp _ _ (ok T) (ok (insert v T)) v ?_)
      intro u hu
      simp [z,hu]
  simpa [z] using every Finset.univ

theorem det_surj {a : Axis n → Axis n} (h : (mat a).det ≠ 0) : Function.Surjective a := by
  intro i
  by_contra bad
  apply h
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  apply if_neg
  intro e
  exact bad ⟨j, e.symm⟩

/- Calibration. On a nonempty flag face use the label of the largest
   parent slot. Extra formal vertices are assigned an arbitrary legal label. -/
def topSlot (u : Finset (Axis n)) : Axis n := if h : u.Nonempty then u.max' h else 0

theorem top_mem {u : Finset (Axis n)} (h : u.Nonempty) : topSlot u ∈ u := by
  rw [topSlot,dif_pos h]
  exact Finset.max'_mem u h

def liftLab (d : V) (L : V → Axis n) (x : Face n V) : Axis n :=
  if x.1.Nonempty then L (x.2 (topSlot x.1)) else L d

theorem lift_legal (P : Mesh n C V) (d : V) (hp : Valid P) (L : V → Axis n)
    (ok : Legal P L) : Legal (refineMesh P d) (liftLab d L) := by
  intro x
  by_cases h : x.1.Nonempty
  · rw [liftLab, if_pos h]
    exact avg_pos P d hp x _ _ (top_mem h) (ok _)
  · simpa [refineMesh,avg,liftLab,h] using ok d

theorem flag_label (P : Mesh n C V) (d : V) (L : V → Axis n) (c : C)
    (s : Equiv.Perm (Axis n)) (k : Axis n) :
    liftLab d L (flag P d c s k) = L (P.vertex c (topSlot (pref s k))) := by
  simp only [liftLab,flag,if_pos (geo_pref_ne s k), if_pos (top_mem (geo_pref_ne s k))]

theorem lift_count [Fintype C] (P : Mesh n C V) (d : V) (L : V → Axis n) :
    countLab (refineMesh P d) (liftLab d L) = countLab P L := by
  classical
  unfold countLab
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro c _
  rw [Finset.sum_eq_single_of_mem (1 : Equiv.Perm (Axis n)) (mem_univ _)]
  · have repr : liftLab d L ∘ (refineMesh P d).vertex (c,1) = L ∘ P.vertex c := by
      funext k
      have h : topSlot (pref (1 : Equiv.Perm (Axis n)) k) = k := by
        apply le_antisymm
        · exact (Finset.mem_filter.mp (top_mem (geo_pref_ne (1 : Equiv.Perm (Axis n)) k))).2
        · rw [topSlot, dif_pos (geo_pref_ne _ _)]
          apply Finset.le_max'
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, show (1 : Equiv.Perm (Axis n)).symm k ≤ k from le_refl k⟩
      change liftLab d L (flag P d c 1 k) = L (P.vertex c k)
      rw [flag_label, h]
    rw [repr]
    simp [refineMesh]
  · intro s _ hs
    apply mul_eq_zero_of_right
    by_contra bad
    have inj := Finite.injective_iff_surjective.mpr (det_surj bad)
    apply hs
    apply peak_id s (fun k => topSlot (pref s k))
    · intro j k e
      apply inj
      change liftLab d L (flag P d c s j) = liftLab d L (flag P d c s k)
      rw [flag_label,flag_label]
      exact congrArg (fun i => L (P.vertex c i)) e
    · exact fun k => top_mem (geo_pref_ne _ _)
    · intro k i h
      rw [topSlot, dif_pos (geo_pref_ne _ _)]
      exact Finset.le_max' _ i h

def base (n : ℕ) : Mesh n Unit (Axis n) where
  vertex _ i := i
  weight _ := 1
  pt j i := if i = j then 1 else 0

theorem base_valid (n : ℕ) : Valid (base n) := by
  intro v
  constructor
  · intro i
    simp only [base]
    split <;> norm_num
  · simp [base]

theorem base_paired (n : ℕ) : Paired (base n) := by
  intro k
  refine ⟨Equiv.refl _, fun c => Or.inl ⟨rfl,k,?_⟩⟩
  intro j h
  exact if_neg (Ne.symm h)

theorem base_count (n : ℕ) : countLab (base n) id = 1 := by
  have e : mat (id : Axis n → Axis n) = 1 := by
    ext i j
    simp [mat,Matrix.one_apply]
  have hh (c : Unit) : id ∘ (base n).vertex c = id := rfl
  simp only [countLab,hh,e,Matrix.det_one,mul_one]
  simp [base]

theorem base_small (n : ℕ) : Small (base n) 1 := by
  intro c j k i
  simp only [base]
  split <;> split <;> norm_num

def Certified [Fintype C] (P : Mesh n C V) (D : ℝ) : Prop :=
  Valid P ∧ Paired P ∧ Small P D ∧ ∃ L : V → Axis n, Legal P L ∧ countLab P L = 1

theorem all_depths (n t : ℕ) :
    ∃ (C V : Type) (_fC : Fintype C) (_fV : Fintype V) (_hV : Nonempty V) (P : Mesh n C V),
      Certified P (rate n ^ t) := by
  classical
  induction t with
  | zero =>
    refine ⟨Unit,Axis n,inferInstance,inferInstance,inferInstance,base n,base_valid n,
      base_paired n,?_,id,?_,base_count n⟩
    · simpa using base_small n
    · intro v
      simp [base]
  | succ t ih =>
    obtain ⟨C,V,fC,fV,hV,P,hp,hb,hs,L,hL,hc⟩ := ih
    let d := Classical.choice hV
    refine ⟨C × Equiv.Perm (Axis n),Face n V,inferInstance,inferInstance,
      inferInstance,refineMesh P d,valid_refine P d hp,paired_refine P d hb,?_,
      liftLab d L,lift_legal P d hp L hL,(lift_count P d L).trans hc⟩
    rw [pow_succ']
    exact small_refine P d _ (by unfold rate; positivity) hs

theorem arbitrarily_fine (n : ℕ) :
    ∀ D : ℝ, 0 < D → ∃ (C V : Type) (P : Mesh n C V), Valid P ∧ Small P D ∧
      (∀ L : V → Axis n, (∀ v, 0 < P.pt v (L v)) → ∃ c, Function.Surjective (L ∘ P.vertex c)) := by
  intro D hD
  have hr : rate n < 1 := by
    unfold rate
    apply (div_lt_one (by positivity : 0 < (n:ℝ)+1)).mpr
    linarith
  obtain ⟨t,ht⟩ := exists_pow_lt_of_lt_one hD hr
  obtain ⟨C,V,fC,fV,hV,P,hp,hb,hs,M,hM,hc⟩ := all_depths n t
  refine ⟨C,V,P,hp,fun c j k i => (hs c j k i).trans ht.le,?_⟩
  intro L hL
  have z : countLab P L ≠ 0 := by
    rw [count_invariant P hb L M hL hM,hc]
    exact one_ne_zero
  obtain ⟨c,_,hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero z
  exact ⟨c,det_surj (right_ne_zero_of_mul hw)⟩

/-- Two different points of a simplex cannot be coordinatewise ordered. -/
theorem final_coordinate {x y : stdSimplex ℝ (Axis n)} (h : x ≠ y) :
    ∃ i, x.val i < y.val i := by
  by_contra h'
  have hle : ∀ i ∈ (univ : Finset (Axis n)), y.val i ≤ x.val i :=
    fun i _ => le_of_not_gt (fun hi => h' ⟨i, hi⟩)
  have heq : ∑ i, y.val i = ∑ i, x.val i := y.property.2.trans x.property.2.symm
  exact h (Subtype.ext (funext fun i =>
    ((Finset.sum_eq_sum_iff_of_le hle).mp heq i (mem_univ i)).symm))

/-- If no fixed point exists, every sufficiently small cell omits a label.
    The open cover permits arbitrary tie breaking among the decreasing coordinates. -/
theorem fixed_from_mesh (n : ℕ)
    (hmesh : ∀ D : ℝ, 0 < D → ∃ (C V : Type) (P : Mesh n C V), Valid P ∧ Small P D ∧
        (∀ L : V → Axis n, (∀ v, 0 < P.pt v (L v)) → ∃ c, Function.Surjective (L ∘ P.vertex c)))
    (f : stdSimplex ℝ (Axis n) → stdSimplex ℝ (Axis n)) (hf : Continuous f) :
    ∃ x, f x = x := by
  classical
  by_contra h
  have hne : ∀ x, f x ≠ x := fun x hx => h ⟨x, hx⟩
  let U : Axis n → Set (stdSimplex ℝ (Axis n)) :=
    fun i => {x | x.val i < (f x).val i}
  have ho : ∀ i, IsOpen (U i) := by
    intro i
    have hcoord : Continuous (fun x : stdSimplex ℝ (Axis n) => x.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    exact isOpen_lt hcoord (hcoord.comp hf)
  have hc : Set.univ ⊆ ⋃ i, U i := by
    intro x _
    exact Set.mem_iUnion.mpr (final_coordinate (hne x).symm)
  obtain ⟨δ, hδ, hb⟩ := lebesgue_number_lemma_of_metric isCompact_univ ho hc
  obtain ⟨C, V, P, hv, hs, hfull⟩ := hmesh (δ / 2) (half_pos hδ)
  let p : V → stdSimplex ℝ (Axis n) := fun v => ⟨P.pt v, hv v⟩
  choose L hL using fun v => final_coordinate (hne (p v))
  obtain ⟨c, hall⟩ := hfull L (fun v => lt_of_le_of_lt ((f (p v)).property.1 _) (hL v))
  obtain ⟨i, hi⟩ := hb (p (P.vertex c 0)) (Set.mem_univ _)
  obtain ⟨j, hj⟩ := hall i
  have hball : p (P.vertex c j) ∈ Metric.ball (p (P.vertex c 0)) δ := by
    change dist (P.pt (P.vertex c j)) (P.pt (P.vertex c 0)) < δ
    apply (dist_pi_lt_iff hδ).mpr
    intro k
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hs c j 0 k) (half_lt_self hδ)
  have hdown := hL (P.vertex c j)
  change L (P.vertex c j) = i at hj
  rw [hj] at hdown
  exact lt_asymm hdown (hi hball)

theorem simplex_fixed (n : ℕ) (f : stdSimplex ℝ (Axis n) → stdSimplex ℝ (Axis n))
    (hf : Continuous f) : ∃ x, f x = x :=
  fixed_from_mesh n (arbitrarily_fine n) f hf
#print axioms simplex_fixed

/-- A finite nonempty index type can be relabeled by the vertices of a standard simplex. -/
theorem fixed_reindex {A : Type} [Fintype A] [Nonempty A]
    (f : stdSimplex ℝ A → stdSimplex ℝ A) (hf : Continuous f) : ∃ x, f x = x := by
  let m := Fintype.card A - 1
  have hm : Fintype.card A = Fintype.card (Axis m) := by
    rw [Fintype.card_fin]
    exact (Nat.sub_add_cancel Fintype.card_pos).symm
  obtain ⟨e⟩ := Fintype.card_eq.mp hm
  let E := stdSimplex.map (S := ℝ) e
  let R := stdSimplex.map (S := ℝ) e.symm
  have hE : Continuous E := stdSimplex.continuous_map _
  have hR : Continuous R := stdSimplex.continuous_map _
  obtain ⟨x, hx⟩ := simplex_fixed m (E ∘ f ∘ R) (hE.comp (hf.comp hR))
  have hleft : ∀ y, R (E y) = y := by
    intro y
    unfold E R
    rw [stdSimplex.map_comp_apply, Equiv.symm_comp_self, stdSimplex.map_id_apply]
  exact ⟨R x, (hleft _).symm.trans (congrArg R hx)⟩

section Profiles
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]

abbrev Profile (A : I → Type) [∀ i, Fintype (A i)] := ∀ i, stdSimplex ℝ (A i)

variable [Nonempty I] [∀ i, Nonempty (A i)]

/-- Give each player's block the same total mass in a single large simplex. -/
def embedProfile (x : Profile A) : stdSimplex ℝ (Sigma A) :=
  ⟨fun z => x z.1 z.2 / Fintype.card I,
    by
      refine ⟨fun z => div_nonneg ((x z.1).property.1 _) (Nat.cast_nonneg _), ?_⟩
      have h : (Fintype.card I : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
      rw [Fintype.sum_sigma]
      have hc : (∑ i, ∑ a, x i a) = (Fintype.card I : ℝ) := by
        calc
          (∑ i, ∑ a, x i a) = ∑ _ : I, (1 : ℝ) :=
            Finset.sum_congr rfl (fun i _ => stdSimplex.sum_eq_one (x i))
          _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      exact (congrArg (fun t => t * (Fintype.card I : ℝ)⁻¹) hc).trans (mul_inv_cancel₀ h)⟩

def mass (y : stdSimplex ℝ (Sigma A)) (i : I) : ℝ :=
  ∑ a : A i, (Fintype.card I : ℝ) * y ⟨i, a⟩

theorem mass_pos (t : ℝ) : 0 < max t 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)

/-- Fill a deficient block with uniform mass and normalize an excessive block.
    This is also defined when the block is empty of mass. -/
def projectProfile (y : stdSimplex ℝ (Sigma A)) : Profile A :=
  fun i =>
    let b : stdSimplex ℝ (A i) := stdSimplex.barycenter
    let d := max (mass y i) 1
    ⟨fun a => ((Fintype.card I : ℝ) * y ⟨i,a⟩ + (d - mass y i) * b a) / d,
      by
        have hd : 0 < d := mass_pos _
        have hs : 0 ≤ d - mass y i := sub_nonneg.mpr (le_max_left _ _)
        refine ⟨fun a => div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (y.property.1 _))
          (mul_nonneg hs (b.property.1 a))) hd.le, ?_⟩
        simp_rw [div_eq_mul_inv]
        have hc : (∑ a, (d - mass y i) * b a) = d - mass y i := by
          rw [← mul_sum, stdSimplex.sum_eq_one b, mul_one]
        rw [← sum_mul, ← div_eq_mul_inv, sum_add_distrib, hc]
        change (mass y i + (d - mass y i)) / d = 1
        rw [add_comm, sub_add_cancel, div_self hd.ne']⟩

omit [∀ i, Nonempty (A i)] in
theorem mass_embedProfile (x : Profile A) (i : I) : mass (embedProfile x) i = 1 := by
  have h : (Fintype.card I : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  unfold mass
  change (∑ a : A i, (Fintype.card I : ℝ) * (x i a / Fintype.card I)) = 1
  simp only [mul_div_cancel₀ _ h, stdSimplex.sum_eq_one]

theorem project_embed_profile (x : Profile A) : projectProfile (embedProfile x) = x := by
  have h : (Fintype.card I : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  funext i
  apply stdSimplex.ext
  funext a
  change ((Fintype.card I : ℝ) * (x i a / Fintype.card I) +
    (max (mass (embedProfile x) i) 1 - mass (embedProfile x) i) *
    (stdSimplex.barycenter : stdSimplex ℝ (A i)) a) / max (mass (embedProfile x) i) 1 = x i a
  simp only [mass_embedProfile, max_self, sub_self, zero_mul, add_zero, div_one, mul_div_cancel₀ _ h]

omit [∀ i, Nonempty (A i)] in
theorem continuous_embedProfile : Continuous (embedProfile (A := A)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro z
  exact ((continuous_apply z.2).comp (continuous_subtype_val.comp
    (continuous_apply z.1))).div_const _

omit [Nonempty I] [∀ i, Nonempty (A i)] in
theorem continuous_mass (i : I) : Continuous (fun y : stdSimplex ℝ (Sigma A) => mass y i) := by
  apply continuous_finsetSum
  intro a _
  exact continuous_const.mul ((continuous_apply (Sigma.mk i a)).comp continuous_subtype_val)

omit [Nonempty I] in
theorem continuous_projectProfile : Continuous (projectProfile (A := A)) := by
  apply continuous_pi
  intro i
  apply Continuous.subtype_mk
  apply continuous_pi
  intro a
  have hm := continuous_mass (A := A) i
  have hd := hm.max (continuous_const (y := (1 : ℝ)))
  have hc : Continuous (fun y : stdSimplex ℝ (Sigma A) => y ⟨i,a⟩) :=
    (continuous_apply (Sigma.mk i a)).comp continuous_subtype_val
  exact ((continuous_const.mul hc).add ((hd.sub hm).mul continuous_const)).div hd
    (fun _ => (mass_pos _).ne')

/-- Fixed points on the product of all players' mixed-strategy simplices. -/
theorem product_fixed (f : Profile A → Profile A) (hf : Continuous f) : ∃ x, f x = x := by
  let _ : Nonempty (Sigma A) := ⟨⟨Classical.arbitrary I, Classical.arbitrary _⟩⟩
  have h : ∃ y, (embedProfile ∘ f ∘ projectProfile) y = y := by
    apply fixed_reindex
    exact continuous_embedProfile.comp (hf.comp continuous_projectProfile)
  obtain ⟨y, hy⟩ := h
  exact ⟨projectProfile y, (project_embed_profile _).symm.trans (congrArg projectProfile hy)⟩

end Profiles

/- The mixed action of one player is independent of the product distribution
   of the opponents. A payoff table is indexed by that player's own action
   and the tuple of opponents' actions. -/
section Game
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]

abbrev Opponents (A : I → Type) (i : I) := ∀ j : {k : I // k ≠ i}, A j.val
abbrev Table (A : I → Type) := ∀ i, A i → Opponents A i → ℝ

variable [DecidableEq I]

def pureValue (u : Table A) (x : Profile A) (i : I) (a : A i) : ℝ :=
  ∑ s : Opponents A i, (∏ j : {k : I // k ≠ i}, x j.val (s j)) * u i a s

def payoff (u : Table A) (x : Profile A) (i : I) (p : stdSimplex ℝ (A i)) : ℝ :=
  ∑ a, p a * pureValue u x i a

def gain (u : Table A) (x : Profile A) (i : I) (a : A i) : ℝ :=
  max 0 (pureValue u x i a - payoff u x i (x i))

def totalGain (u : Table A) (x : Profile A) (i : I) : ℝ := ∑ a, gain u x i a

theorem denom_pos (u : Table A) (x : Profile A) (i : I) : 0 < 1 + totalGain u x i :=
  add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => le_max_left _ _)

def nashMap (u : Table A) (x : Profile A) : Profile A := fun i =>
  ⟨fun a => (x i a + gain u x i a) / (1 + totalGain u x i),
    by
      refine ⟨fun a => div_nonneg (add_nonneg ((x i).property.1 a)
        (le_max_left _ _)) (denom_pos u x i).le, ?_⟩
      simp_rw [div_eq_mul_inv]
      rw [← sum_mul, sum_add_distrib, stdSimplex.sum_eq_one]
      exact mul_inv_cancel₀ (denom_pos u x i).ne'⟩

omit [DecidableEq I] [Fintype I] in
theorem continuous_coord (i : I) (a : A i) : Continuous (fun x : Profile A => x i a) :=
  (continuous_apply a).comp (continuous_subtype_val.comp (continuous_apply i))

theorem continuous_pure (u : Table A) (i : I) (a : A i) :
    Continuous (fun x => pureValue u x i a) := by
  apply continuous_finsetSum
  intro s _
  apply Continuous.mul _ continuous_const
  apply continuous_finsetProd
  intro j _
  exact continuous_coord _ _

theorem continuous_gain (u : Table A) (i : I) (a : A i) :
    Continuous (fun x => gain u x i a) := by
  apply Continuous.max continuous_const
  apply Continuous.sub (continuous_pure u i a)
  apply continuous_finsetSum
  intro b _
  exact (continuous_coord i b).mul (continuous_pure u i b)

theorem continuous_nashMap (u : Table A) : Continuous (nashMap u) := by
  apply continuous_pi
  intro i
  apply Continuous.subtype_mk
  apply continuous_pi
  intro a
  have ht : Continuous (fun x => totalGain u x i) :=
    continuous_finsetSum _ fun b _ => continuous_gain u i b
  exact ((continuous_coord i a).add (continuous_gain u i a)).div
    (continuous_const.add ht) (fun x => (denom_pos u x i).ne')

/-- A player uses at least one action that does no better than their own mixture. -/
theorem support_action (u : Table A) (x : Profile A) (i : I) :
    ∃ a, 0 < x i a ∧ pureValue u x i a ≤ payoff u x i (x i) := by
  let m := payoff u x i (x i)
  have hp : ∃ a, 0 < x i a := by
    by_contra h
    have hle : ∑ a, x i a ≤ 0 := sum_nonpos fun a _ => le_of_not_gt (fun ha => h ⟨a,ha⟩)
    rw [stdSimplex.sum_eq_one (x i)] at hle
    exact not_le_of_gt zero_lt_one hle
  obtain ⟨a, ha⟩ := hp
  by_contra h
  have hb : ∀ b, 0 < x i b → m < pureValue u x i b :=
    fun b hpos => lt_of_not_ge (fun hle => h ⟨b, hpos, hle⟩)
  have hlt : (∑ b, x i b * m) < ∑ b, x i b * pureValue u x i b := by
    refine sum_lt_sum (fun b _ => ?_) ⟨a, mem_univ _, mul_lt_mul_of_pos_left (hb a ha) ha⟩
    rcases ((x i).property.1 b).eq_or_lt with hz | hpos
    · change 0 = x i b at hz
      rw [← hz, zero_mul, zero_mul]
    · exact (mul_lt_mul_of_pos_left (hb b hpos) hpos).le
  rw [← sum_mul, stdSimplex.sum_eq_one (x i), one_mul] at hlt
  exact (lt_irrefl m) hlt

theorem best_pure (u : Table A) (x : Profile A) (hx : nashMap u x = x)
    (i : I) (a : A i) : pureValue u x i a ≤ payoff u x i (x i) := by
  have heq : ∀ b, gain u x i b = x i b * totalGain u x i := by
    intro b
    have h := congrArg (fun y : Profile A => y i b) hx
    change (x i b + gain u x i b) / (1 + totalGain u x i) = x i b at h
    have he := (div_eq_iff (denom_pos u x i).ne').mp h
    rw [mul_add, mul_one] at he
    exact add_left_cancel he
  obtain ⟨b, hb, hle⟩ := support_action u x i
  have hg : gain u x i b = 0 := max_eq_left (sub_nonpos.mpr hle)
  have hzero : totalGain u x i = 0 :=
    (mul_eq_zero.mp ((heq b).symm.trans hg)).resolve_left hb.ne'
  have ha := heq a
  rw [hzero, mul_zero] at ha
  exact sub_nonpos.mp ((le_max_right _ _).trans_eq ha)

variable [Nonempty I] [∀ i, Nonempty (A i)]

/-- For independent randomization in a finite game with real payoffs, there is
    a profile where every player's current strategy weakly beats every deviation. -/
theorem nash_exists (u : Table A) :
    ∃ x : Profile A, ∀ i, ∀ p : stdSimplex ℝ (A i), payoff u x i p ≤ payoff u x i (x i) := by
  obtain ⟨x, hx⟩ := product_fixed (nashMap u) (continuous_nashMap u)
  refine ⟨x, fun i p => ?_⟩
  calc
    payoff u x i p ≤ ∑ a, p a * payoff u x i (x i) :=
      sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (best_pure u x hx i a) (p.property.1 a)
    _ = payoff u x i (x i) := by rw [← sum_mul, stdSimplex.sum_eq_one p, one_mul]

def utility (u : Table A) (x : Profile A) (i : I) : ℝ := payoff u x i (x i)

omit [Nonempty I] [∀ i, Nonempty (A i)] in
theorem unilateral (u : Table A) (x : Profile A) (i : I) (p : stdSimplex ℝ (A i)) :
    utility u (Function.update x i p) i = payoff u x i p := by
  unfold utility
  rw [Function.update_self]
  unfold payoff
  refine sum_congr rfl fun a _ => congrArg (fun r => p a * r) ?_
  unfold pureValue
  refine sum_congr rfl fun s _ => congrArg (fun r => r * u i a s) ?_
  refine prod_congr rfl fun j _ => ?_
  rw [Function.update_of_ne j.property]

/-- The same equilibrium statement using ordinary unilateral profile updates. -/
theorem nash_profile (u : Table A) :
    ∃ x : Profile A, ∀ i, ∀ p : stdSimplex ℝ (A i),
      utility u (Function.update x i p) i ≤ utility u x i := by
  obtain ⟨x, hx⟩ := nash_exists u
  refine ⟨x, fun i p => ?_⟩
  rw [unilateral]
  exact hx i p

end Game

#print axioms flagCover
#print axioms paired_refine
#print axioms small_refine
#print axioms count_invariant
#print axioms lift_count
#print axioms all_depths
#print axioms product_fixed
#print axioms nash_profile
#check @Tri.nash_profile
end Tri
end


