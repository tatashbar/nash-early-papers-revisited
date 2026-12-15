/-
Conditional checks of the original fixed point arguments. The premises are
stated explicitly below; see ../README.md for their scope.
-/
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set Filter Topology
noncomputable section
namespace Original
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {J : Type} [Fintype J]

section Kakutani

-- A fine interpolant, as on pp. 457-458. The input vertices a, weights w
-- and vertex output points b may vary with x. There is no selection of F
-- which is assumed to be continuous.
def Interpolants (J : Type) [Fintype J] (S : Set E) (F : E → Set E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ g : E → E, ContinuousOn g S ∧ MapsTo g S S ∧
    ∀ x ∈ S, ∃ (a : J → E) (w : J → ℝ) (b : J → E),
      w ∈ stdSimplex ℝ J ∧ (∀ j, a j ∈ S ∧ dist (a j) x ≤ ε ∧ b j ∈ F (a j)) ∧
      g x = ∑ j, w j • b j

def BrouwerOn (S : Set E) : Prop :=
  ∀ g : E → E, ContinuousOn g S → MapsTo g S S → ∃ x ∈ S, g x = x

theorem kakutani_limit (S : Set E) (F : E → Set E)
    (cs : IsCompact S) (inside : ∀ x ∈ S, F x ⊆ S)
    (cv : ∀ x ∈ S, Convex ℝ (F x))
    (cg : IsClosed {p : E × E | p.1 ∈ S ∧ p.2 ∈ F p.1})
    (fp : BrouwerOn S) (mesh : Interpolants J S F) : ∃ x ∈ S, x ∈ F x := by
  let e := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have pos (n : ℕ) : 0 < e n :=
    div_pos zero_lt_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
  have zero : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose g hc hm hwit using fun n => mesh (e n) (pos n)
  choose x hx hg using fun n => fp (g n) (hc n) (hm n)
  choose a w b hw hb heq using fun n => hwit n (x n) (hx n)
  let P := fun n => (x n, w n, b n)
  have cp : IsCompact (S ×ˢ (stdSimplex ℝ J ×ˢ {f : J → E | ∀ j, f j ∈ S})) :=
    cs.prod ((isCompact_stdSimplex ℝ J).prod (isCompact_pi_infinite fun _ => cs))
  obtain ⟨⟨z,l,y⟩,⟨hz,hl,_⟩,φ,hφ,hp⟩ := cp.tendsto_subseq
    (x := P) (fun n => ⟨hx n, hw n, fun j => inside _ (hb n j).1 (hb n j).2.2⟩)
  have hX : Tendsto (x ∘ φ) atTop (𝓝 z) := hp.fst_nhds
  have hW (j : J) : Tendsto (fun n => w (φ n) j) atTop (𝓝 (l j)) :=
    tendsto_pi_nhds.mp hp.snd_nhds.fst_nhds j
  have hY (j : J) : Tendsto (fun n => b (φ n) j) atTop (𝓝 (y j)) :=
    tendsto_pi_nhds.mp hp.snd_nhds.snd_nhds j
  have close (j : J) : Tendsto (fun n => a (φ n) j) atTop (𝓝 z) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have bound : Tendsto (fun n => e (φ n) + dist (x (φ n)) z) atTop (𝓝 0) := by
      simpa only [Function.comp_def, add_zero] using
        (zero.comp hφ.tendsto_atTop).add (tendsto_iff_dist_tendsto_zero.mp hX)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds bound
      (fun n => dist_nonneg)
      (fun n => (dist_triangle _ (x (φ n)) _).trans (add_le_add_left (hb (φ n) j).2.1 _))
  have belongs (j : J) : y j ∈ F z := by
    have mem := cg.mem_of_tendsto ((close j).prodMk_nhds (hY j))
      (Eventually.of_forall fun n => ⟨(hb (φ n) j).1, (hb (φ n) j).2.2⟩)
    exact mem.2
  have combo : Tendsto (fun n => ∑ j, w (φ n) j • b (φ n) j) atTop (𝓝 (∑ j, l j • y j)) :=
    tendsto_finsetSum _ (fun j _ => (hW j).smul (hY j))
  have hlim : Tendsto (x ∘ φ) atTop (𝓝 (∑ j, l j • y j)) := by
    refine combo.congr' (Eventually.of_forall ?_)
    intro n
    exact (heq (φ n)).symm.trans (hg (φ n))
  have eq := tendsto_nhds_unique hX hlim
  have sum_mem : (∑ j, l j • y j) ∈ F z :=
    (cv z hz).sum_mem (fun j _ => hl.1 j) hl.2 (fun j _ => belongs j)
  exact ⟨z, hz, eq.symm ▸ sum_mem⟩

#print axioms kakutani_limit
end Kakutani

section Count
-- In one dimension a signed crossing counts entry above the test level
-- as +1 and exit as -1. Regular levels avoid the listed vertex heights.
def above (p u : ℝ) : ℤ := if p < u then 1 else 0

def signed (p a b : ℝ) : ℤ :=
  if a < p ∧ p < b then 1 else if b < p ∧ p < a then -1 else 0

theorem sign_diff (p a b : ℝ) (ha : a ≠ p) (hb : b ≠ p) :
    signed p a b = above p b - above p a := by
  rcases lt_or_gt_of_ne ha with h|h <;> rcases lt_or_gt_of_ne hb with k|k <;>
    simp [signed, above, h, k, not_lt_of_ge h.le, not_lt_of_ge k.le]

def count (p a : ℝ) (xs : List ℝ) (b : ℝ) : ℤ :=
  match xs with
  | [] => signed p a b
  | t :: ts => signed p a t + count p t ts b

theorem telescope (p a b : ℝ) (xs : List ℝ)
    (ha : a ≠ p) (hb : b ≠ p) (h : ∀ z ∈ xs, z ≠ p) :
    count p a xs b = above p b - above p a := by
  induction xs generalizing a with
  | nil => exact sign_diff p a b ha hb
  | cons t ts ih =>
    have ht := h t (by simp)
    have hs := ih t ht (fun z hz => h z (by simp [hz]))
    simp only [count, sign_diff p a t ha ht, hs]
    ring

#print axioms telescope
end Count




section Sphere
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

abbrev UnitOrb (W : Type) [NormedAddCommGroup W] := {x : W // ‖x‖ = 1}
abbrev Time := Set.Icc (0:ℝ) 1

def antiOrb (x : UnitOrb W) : UnitOrb W := ⟨-x.1, by rw [norm_neg, x.2]⟩

def chord (f : UnitOrb W → UnitOrb W) (p : Time × UnitOrb W) : W :=
  (1 - p.1.1) • (f p.2).1 - p.1.1 • p.2.1

theorem chord_ne_zero {f : UnitOrb W → UnitOrb W} (free : ∀ x, f x ≠ x)
    (p : Time × UnitOrb W) : chord f p ≠ 0 := by
  intro h
  unfold chord at h
  have he := sub_eq_zero.mp h
  have hn := congrArg norm he
  have h₀ : 0 ≤ p.1.1 := p.1.2.1
  have h₁ : 0 ≤ 1 - p.1.1 := sub_nonneg.mpr p.1.2.2
  rw [norm_smul, norm_smul, (f p.2).2, p.2.2, mul_one, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg h₁, abs_of_nonneg h₀] at hn
  have ht : p.1.1 ≠ 0 := by linarith
  rw [hn] at he
  have e := congrArg (fun z : W => p.1.1⁻¹ • z) he
  simp only [inv_smul_smul₀ ht] at e
  exact free p.2 (Subtype.ext e)

def toAnti {f : UnitOrb W → UnitOrb W} (free : ∀ x, f x ≠ x)
    (p : Time × UnitOrb W) : UnitOrb W :=
  ⟨‖chord f p‖⁻¹ • chord f p, by
    have hp := norm_pos_iff.mpr (chord_ne_zero free p)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']⟩

theorem toAnti_cont {f : UnitOrb W → UnitOrb W} (hc : Continuous f)
    (free : ∀ x, f x ≠ x) : Continuous (toAnti free) := by
  have ht : Continuous (fun p : Time × UnitOrb W => p.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have hu : Continuous (fun p : Time × UnitOrb W => (f p.2).1) :=
    continuous_subtype_val.comp (hc.comp continuous_snd)
  have hv : Continuous (fun p : Time × UnitOrb W => p.2.1) :=
    continuous_subtype_val.comp continuous_snd
  have hg : Continuous (chord f) := ((continuous_const.sub ht).smul hu).sub (ht.smul hv)
  exact ((hg.norm.inv₀ (fun p => norm_ne_zero_iff.mpr (chord_ne_zero free p))).smul hg).subtype_mk _

def startTime : Time := ⟨0, le_rfl, zero_le_one⟩
def endTime : Time := ⟨1, zero_le_one, le_rfl⟩

theorem toAnti_left {f : UnitOrb W → UnitOrb W} (free : ∀ x, f x ≠ x)
    (x : UnitOrb W) : toAnti free (startTime,x) = f x := by
  apply Subtype.ext
  simp [toAnti, chord, startTime, (f x).2]

theorem toAnti_right {f : UnitOrb W → UnitOrb W} (free : ∀ x, f x ≠ x)
    (x : UnitOrb W) : toAnti free (endTime,x) = antiOrb x := by
  apply Subtype.ext
  simp [toAnti, chord, endTime, antiOrb, x.2]

-- Explicit premises abstract only the sphere degree results used here.
def DegreeFacts (degree : (UnitOrb W → UnitOrb W) → ℤ) : Prop :=
  (∀ (f g : UnitOrb W → UnitOrb W) (H : Time × UnitOrb W → UnitOrb W),
    Continuous H → (∀ x, H (startTime,x) = f x) → (∀ x, H (endTime,x) = g x) →
    degree f = degree g) ∧
  (∀ (f : UnitOrb W → UnitOrb W), Continuous f → (∃ y, ∀ x, f x ≠ y) → degree f = 0) ∧
  degree antiOrb ≠ 0

theorem fixed_of_omission {degree : (UnitOrb W → UnitOrb W) → ℤ}
    (facts : DegreeFacts degree) (f : UnitOrb W → UnitOrb W) (hc : Continuous f)
    (miss : ∃ y, ∀ x, f x ≠ y) : ∃ x, f x = x := by
  by_contra h
  have free : ∀ x, f x ≠ x := fun x hx => h ⟨x,hx⟩
  have he := facts.1 f antiOrb (toAnti free) (toAnti_cont hc free)
    (toAnti_left free) (toAnti_right free)
  exact facts.2.2 (he.symm.trans (facts.2.1 f hc miss))

-- Brouwer, p. 115. The reflected component has height |h| in the pole direction u.
def poleHeight (u x : UnitOrb W) : ℝ := inner ℝ x.1 u.1

abbrev UpperHalf (u : UnitOrb W) := {x : UnitOrb W // 0 ≤ poleHeight u x}

def foldVec (u x : UnitOrb W) : W :=
  x.1 + (|poleHeight u x| - poleHeight u x) • u.1

theorem foldVec_norm (u x : UnitOrb W) : ‖foldVec u x‖ = 1 := by
  have h : ‖foldVec u x‖ ^ 2 = 1 := by
    unfold foldVec poleHeight
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, u.2, x.2,
      mul_one, sq_abs]
    linarith only [sq_abs (inner ℝ x.1 u.1)]
  nlinarith [norm_nonneg (foldVec u x)]

def foldHalf (u x : UnitOrb W) : UpperHalf u :=
  ⟨⟨foldVec u x, foldVec_norm u x⟩, by
    change 0 ≤ inner ℝ (foldVec u x) u.1
    unfold foldVec poleHeight
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, u.2, one_pow, mul_one]
    exact le_of_le_of_eq (abs_nonneg _) (by ring)⟩

theorem foldHalf_cont (u : UnitOrb W) : Continuous (foldHalf u) := by
  have hh : Continuous (poleHeight u) := continuous_subtype_val.inner continuous_const
  have hv : Continuous (foldVec u) :=
    continuous_subtype_val.add ((hh.abs.sub hh).smul continuous_const)
  exact (hv.subtype_mk (foldVec_norm u)).subtype_mk _

theorem foldHalf_fixes (u : UnitOrb W) (x : UpperHalf u) : foldHalf u x.1 = x := by
  apply Subtype.ext
  apply Subtype.ext
  change foldVec u x.1 = x.1.1
  unfold foldVec
  rw [abs_of_nonneg x.2, sub_self, zero_smul, add_zero]

theorem upper_omits (u : UnitOrb W) (x : UpperHalf u) : x.1 ≠ antiOrb u := by
  intro h
  have hh := x.2
  rw [h] at hh
  change 0 ≤ inner ℝ (-u.1) u.1 at hh
  rw [inner_neg_left, real_inner_self_eq_norm_sq, u.2, one_pow] at hh
  linarith

theorem hemisphere_fixed {degree : (UnitOrb W → UnitOrb W) → ℤ}
    (facts : DegreeFacts degree) (u : UnitOrb W)
    (f : UpperHalf u → UpperHalf u) (hc : Continuous f) : ∃ x, f x = x := by
  let g : UnitOrb W → UnitOrb W := fun x => (f (foldHalf u x)).1
  have hg : Continuous g := (hc.comp (foldHalf_cont u)).subtype_val
  obtain ⟨x,hx⟩ := fixed_of_omission facts g hg
    ⟨antiOrb u,fun x => upper_omits u (f (foldHalf u x))⟩
  refine ⟨foldHalf u x, ?_⟩
  calc
    f (foldHalf u x) = foldHalf u (g x) := (foldHalf_fixes u (f (foldHalf u x))).symm
    _ = foldHalf u x := congrArg (foldHalf u) hx


theorem cell_fixed {Y : Type} [TopologicalSpace Y]
    {degree : (UnitOrb W → UnitOrb W) → ℤ}
    (facts : DegreeFacts degree) (u : UnitOrb W) (e : Y ≃ₜ UpperHalf u)
    (f : Y → Y) (hc : Continuous f) : ∃ y, f y = y := by
  have h : Continuous (fun x => e (f (e.symm x))) :=
    e.continuous.comp (hc.comp e.symm.continuous)
  obtain ⟨x,hx⟩ := hemisphere_fixed facts u _ h
  exact ⟨e.symm x, by simpa using congrArg e.symm hx⟩

#print axioms cell_fixed
#print axioms chord_ne_zero
#print axioms toAnti_cont
#print axioms fixed_of_omission
#print axioms hemisphere_fixed
end Sphere


-- Compose the two verified reductions. DegreeFacts, a homeomorphism of S
-- with the hemisphere, and the existence of local interpolants are inputs.
theorem from_degree_to_kakutani {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {degree : (UnitOrb W → UnitOrb W) → ℤ} (facts : DegreeFacts degree)
    (pole : UnitOrb W) (S : Set E) (equiv : S ≃ₜ UpperHalf pole)
    (F : E → Set E) (cs : IsCompact S) (inside : ∀ x ∈ S, F x ⊆ S)
    (cv : ∀ x ∈ S, Convex ℝ (F x))
    (cg : IsClosed {p : E × E | p.1 ∈ S ∧ p.2 ∈ F p.1})
    (mesh : Interpolants J S F) : ∃ x ∈ S, x ∈ F x := by
  refine kakutani_limit S F cs inside cv cg ?_ mesh
  intro g hc hm
  let f : S → S := fun x => ⟨g x.1, hm x.2⟩
  have cont : Continuous (S.domRestrict g) := continuousOn_iff_continuous_domRestrict.mp hc
  have h : Continuous f := cont.subtype_mk (fun x => hm x.2)
  obtain ⟨x, hx⟩ := cell_fixed facts pole equiv f h
  exact ⟨x.1, x.2, congrArg Subtype.val hx⟩

#print axioms from_degree_to_kakutani
end Original
end

