/-
Nash 1950-51. Reductions to explicit finite-dimensional fixed-point hypotheses.
Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
The conclusions quantify over arbitrary real payoff tables. See ../README.md.
-/
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Order.Lattice
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Sequences
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

noncomputable section
open Set Filter Topology
namespace FPReduction
variable {I : Type} (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
abbrev E := ∀ i, A i → ℝ
def X : Set (E A) := Set.univ.pi (fun i => stdSimplex ℝ (A i))
abbrev V := ∀ i, A i → E A → ℝ
variable {A}
set_option linter.unusedSectionVars false


theorem compact_X : IsCompact (X A) :=
  isCompact_univ_pi (fun i => isCompact_stdSimplex ℝ (A i))

theorem convex_X : Convex ℝ (X A) :=
  convex_pi (fun i _ => convex_stdSimplex ℝ (A i))

theorem nonempty_X : (X A).Nonempty := by
  classical
  let c := fun i => Classical.arbitrary (A i)
  exact ⟨fun i => Pi.single (c i) 1, fun i _ => single_mem_stdSimplex ℝ (c i)⟩

theorem cube_X : X A ⊆ Icc 0 1 := by
  intro x hx
  exact ⟨fun i => (stdSimplex_subset_Icc ℝ (hx i trivial)).1,
         fun i => (stdSimplex_subset_Icc ℝ (hx i trivial)).2⟩

-- v_i,a is a finite sum of products of opponents' probabilities.
-- Each term in this version enumerates a full pure profile. Mask out terms
-- whose i-th action is different from a. Omit i from the product.
section Payoffs
variable [DecidableEq I] [∀ i, DecidableEq (A i)]

def purePay (u : I → (∀ i, A i) → ℝ) : V A :=
  fun i a x => ∑ s : (∀ j, A j), (if s i = a then u i s else 0) *
    ∏ j ∈ (Finset.univ.erase i), x j (s j)

theorem pure_cont (u : I → (∀ i, A i) → ℝ) (i : I) (a : A i) :
    Continuous (purePay u i a) := by
  unfold purePay
  apply continuous_finsetSum
  intro s _
  apply continuous_const.mul
  apply continuous_finsetProd
  intro j _
  exact (continuous_apply (s j)).comp (continuous_apply j)
end Payoffs

section Retract
variable {J : Type} [Fintype J] [Nonempty J]
def massPos (f : J → ℝ) := ∑ a, max 0 (f a)
def pad (f : J → ℝ) (a : J) := max 0 (f a) + max 0 (1 - massPos f)
def retractBlock (f : J → ℝ) (a : J) := pad f a / ∑ b, pad f b

theorem pad_nn (f : J → ℝ) (a : J) : 0 ≤ pad f a :=
  add_nonneg (le_max_left _ _) (le_max_left _ _)

theorem pad_pos (f : J → ℝ) : 0 < ∑ b, pad f b := by
  by_cases h : 0 < massPos f
  · exact lt_of_lt_of_le h (Finset.sum_le_sum fun i _ => le_add_of_nonneg_right (le_max_left _ _))
  · obtain ⟨j⟩ := (inferInstance : Nonempty J)
    have hd : 0 < 1 - massPos f := sub_pos.mpr (lt_of_le_of_lt (le_of_not_gt h) zero_lt_one)
    have hj : 0 < pad f j :=
      add_pos_of_nonneg_of_pos (le_max_left _ _) (lt_of_lt_of_le hd (le_max_right _ _))
    exact lt_of_lt_of_le hj (Finset.single_le_sum (fun i _ => pad_nn f i) (Finset.mem_univ j))

theorem pad_cont (a : J) : Continuous (fun f : J → ℝ => pad f a) := by
  unfold pad massPos
  exact (continuous_const.max (continuous_apply a)).add
    (continuous_const.max (continuous_const.sub
      (continuous_finsetSum _ (fun b _ => continuous_const.max (continuous_apply b)))))

theorem cont_block : Continuous (retractBlock (J := J)) := by
  apply continuous_pi
  intro a
  exact (pad_cont a).div (continuous_finsetSum _ fun b _ => pad_cont b)
    (fun f => (pad_pos f).ne')

theorem block_into (f : J → ℝ) : retractBlock f ∈ stdSimplex ℝ J := by
  constructor
  · exact fun a => div_nonneg (pad_nn f a) (pad_pos f).le
  · unfold retractBlock
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv, div_self (pad_pos f).ne']

theorem block_fixes (f : J → ℝ) (hf : f ∈ stdSimplex ℝ J) : retractBlock f = f := by
  have m : massPos f = 1 := by
    unfold massPos
    exact (Finset.sum_congr rfl (fun i _ => max_eq_right (hf.1 i))).trans hf.2
  have hp : pad f = f := by
    funext i
    simp [pad, max_eq_right (hf.1 i), m]
  funext i
  unfold retractBlock
  rw [hp, hf.2, div_one]

def retr (x : E A) : E A := fun i => retractBlock (x i)
theorem cont_retr : Continuous (retr (A := A)) :=
  continuous_pi (fun i => cont_block.comp (continuous_apply i))
theorem into_retr (x : E A) : retr x ∈ X A := fun i _ => block_into (x i)
theorem fixes_retr {x : E A} (hx : x ∈ X A) : retr x = x :=
  funext (fun i => block_fixes (x i) (hx i trivial))
end Retract

def B (v : V A) (x : E A) : Set (E A) :=
  {y | y ∈ X A ∧ ∀ i a b, 0 < y i a → v i b x ≤ v i a x}

theorem B_subset (v : V A) (x : E A) : B v x ⊆ X A := fun _ h => h.1

theorem B_nonempty (v : V A) (x : E A) : (B v x).Nonempty := by
  classical
  have h : ∀ i, ∃ a : A i, ∀ b : A i, v i b x ≤ v i a x := by
    intro i
    obtain ⟨a, _, h⟩ := Finset.exists_max_image Finset.univ (fun a : A i => v i a x)
      Finset.univ_nonempty
    exact ⟨a, fun b => h b (Finset.mem_univ b)⟩
  choose m hm using h
  refine ⟨fun i a => if m i = a then 1 else 0, ?_, ?_⟩
  · intro i _
    exact ite_eq_mem_stdSimplex ℝ (m i)
  · intro i a b hp
    by_cases e : m i = a
    · rw [← e]
      exact hm i b
    · simp [e] at hp

theorem B_convex (v : V A) (x : E A) : Convex ℝ (B v x) := by
  intro y hy z hz c d hc hd hcd
  constructor
  · intro i hi
    exact convex_stdSimplex ℝ (A i) (hy.1 i hi) (hz.1 i hi) hc hd hcd
  · intro i a b hp
    by_cases h : 0 < y i a
    · exact hy.2 i a b h
    by_cases h' : 0 < z i a
    · exact hz.2 i a b h'
    exact False.elim ((not_lt.mpr (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hc (le_of_not_gt h))
      (mul_nonpos_of_nonneg_of_nonpos hd (le_of_not_gt h')))) hp)

theorem B_closedGraph (v : V A) (hv : ∀ i a, Continuous (v i a)) (hX : IsClosed (X A)) :
    IsClosed {p : E A × E A | p.2 ∈ B v p.1} := by
  let S (i : I) (a b : A i) : Set (E A × E A) :=
    {p | p.2 i a ≤ 0} ∪ {p | v i b p.1 ≤ v i a p.1}
  have eq : {p : E A × E A | p.2 ∈ B v p.1} =
      Prod.snd ⁻¹' (X A) ∩ (⋂ i, ⋂ a, ⋂ b, S i a b) := by
    ext p
    simp only [B, S, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter, mem_union,
      imp_iff_not_or, not_lt]
  rw [eq]
  refine (hX.preimage continuous_snd).inter (isClosed_iInter fun i =>
    isClosed_iInter fun a => isClosed_iInter fun b => ?_)
  exact (isClosed_le ((continuous_apply a).comp ((continuous_apply i).comp continuous_snd))
    continuous_const).union (isClosed_le ((hv i b).comp continuous_fst) ((hv i a).comp continuous_fst))

theorem B_eventually_subset (v : V A) (hv : ∀ i a, Continuous (v i a)) (x : E A) :
    ∀ᶠ z in 𝓝 x, B v z ⊆ B v x := by
  have h : ∀ᶠ z in 𝓝 x, ∀ i a b, v i a x < v i b x → v i a z < v i b z := by
    simp only [Filter.eventually_all]
    intro i a b hlt
    exact (isOpen_lt (hv i a) (hv i b)).eventually_mem hlt
  filter_upwards [h] with z hz
  intro y hy
  refine ⟨hy.1, ?_⟩
  intro i a b hp
  exact le_of_not_gt (fun hlt => (not_lt.mpr (hy.2 i a b hp)) (hz i a b hlt))
def avg (v : V A) (x : E A) (i : I) : ℝ :=
  ∑ a, x i a * v i a x

def excess (v : V A) (x : E A) (i : I) (a : A i) : ℝ :=
  max 0 (v i a x - avg v x i)

def annDen (v : V A) (x : E A) (i : I) : ℝ :=
  1 + ∑ a, excess v x i a

def annals (v : V A) (x : E A) : E A :=
  fun i a => (x i a + excess v x i a) / annDen v x i

theorem annDen_pos (v : V A) (x : E A) (i : I) : 0 < annDen v x i :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun _ _ => le_max_left _ _))

theorem annals_maps (v : V A) : MapsTo (annals v) (X A) (X A) := by
  intro x hx i _
  have hi : x i ∈ stdSimplex ℝ (A i) := hx i (mem_univ i)
  have hd := annDen_pos v x i
  change (∀ a, 0 ≤ (x i a + excess v x i a) / annDen v x i) ∧
    (∑ a, (x i a + excess v x i a) / annDen v x i) = 1
  refine ⟨fun a => div_nonneg (add_nonneg (hi.1 a) (le_max_left _ _)) hd.le, ?_⟩
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv, Finset.sum_add_distrib, hi.2]
  exact div_self hd.ne'

theorem annals_cont (v : V A) (hv : ∀ i a, Continuous (v i a)) :
    ContinuousOn (annals v) (X A) := by
  have hx (i : I) (a : A i) : Continuous (fun x : E A => x i a) :=
    (continuous_apply a).comp (continuous_apply i)
  have ha (i : I) : Continuous (fun x => avg v x i) := by
    unfold avg
    exact continuous_finsetSum _ (fun a _ => (hx i a).mul (hv i a))
  have he (i : I) (a : A i) : Continuous (fun x => excess v x i a) :=
    continuous_const.max ((hv i a).sub (ha i))
  have hd (i : I) : Continuous (fun x => annDen v x i) := by
    unfold annDen
    exact continuous_const.add (continuous_finsetSum _ (fun a _ => he i a))
  apply Continuous.continuousOn
  refine continuous_pi (fun i => continuous_pi (fun a => ?_))
  exact ((hx i a).add (he i a)).div (hd i) (fun x => (annDen_pos v x i).ne')

def topPay (v : V A) (x : E A) (i : I) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun a => v i a x)

def raw (v : V A) (t : ℝ) (x : E A) (i : I) (a : A i) : ℝ :=
  max 0 (v i a x - topPay v x i + t)

def thDen (v : V A) (t : ℝ) (x : E A) (i : I) : ℝ :=
  ∑ a, raw v t x i a

def thesis (v : V A) (t : ℝ) (x : E A) : E A :=
  fun i a => raw v t x i a / thDen v t x i

theorem thDen_lower (v : V A) (t : ℝ) (x : E A) (i : I) : t ≤ thDen v t x i := by
  obtain ⟨a,ha,he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a => v i a x)
  have hm : topPay v x i = v i a x := he
  have lo : t ≤ raw v t x i a := by
    unfold raw
    rw [hm, sub_self, zero_add]
    exact le_max_right _ _
  exact lo.trans (Finset.single_le_sum (f := fun b => raw v t x i b)
    (fun _ _ => le_max_left _ _) ha)

theorem thesis_maps (v : V A) (t : ℝ) (ht : 0 < t) : MapsTo (thesis v t) (X A) (X A) := by
  intro x _ i _
  have hd := ht.trans_le (thDen_lower v t x i)
  change (∀ a, 0 ≤ raw v t x i a / thDen v t x i) ∧
    (∑ a, raw v t x i a / thDen v t x i) = 1
  refine ⟨fun a => div_nonneg (le_max_left _ _) hd.le, ?_⟩
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv]
  exact div_self hd.ne'

theorem thesis_cont (v : V A) (hv : ∀ i a, Continuous (v i a)) (t : ℝ) (ht : 0 < t) :
    ContinuousOn (thesis v t) (X A) := by
  have hq (i : I) : Continuous (fun x => topPay v x i) := by
    unfold topPay
    exact Continuous.finset_sup'_apply (f := v i) Finset.univ_nonempty (fun a _ => hv i a)
  have hr (i : I) (a : A i) : Continuous (fun x => raw v t x i a) :=
    continuous_const.max (((hv i a).sub (hq i)).add continuous_const)
  have hd (i : I) : Continuous (fun x => thDen v t x i) := by
    unfold thDen
    exact continuous_finsetSum _ (fun a _ => hr i a)
  apply Continuous.continuousOn
  refine continuous_pi (fun i => continuous_pi (fun a => ?_))
  exact (hr i a).div (hd i) (fun x => (ht.trans_le (thDen_lower v t x i)).ne')

-- The two fixed-point principles are explicit inputs. D may be X itself
-- or a larger, closed enclosing domain. No equilibrium oracle is used.
def BrouwerOn (D : Set (E A)) : Prop :=
  ∀ f : E A → E A, ContinuousOn f D → MapsTo f D D → ∃ x ∈ D, f x = x

def KakutaniOn (D : Set (E A)) : Prop :=
  ∀ F : E A → Set (E A),
    (∀ x ∈ D, F x ⊆ D) → (∀ x ∈ D, (F x).Nonempty) →
    (∀ x ∈ D, Convex ℝ (F x)) →
    IsClosed {p : E A × E A | p.1 ∈ D ∧ p.2 ∈ F p.1} → ∃ x ∈ D, x ∈ F x

theorem restrict_brouwer {D : Set (E A)} (incl : X A ⊆ D)
    (fp : BrouwerOn D) : BrouwerOn (X A) := by
  intro f hc hm
  have h : Continuous (f ∘ retr) := hc.comp_continuous cont_retr into_retr
  obtain ⟨x, _, hx⟩ := fp (f ∘ retr) h.continuousOn (fun z _ => incl (hm (into_retr z)))
  change f (retr x) = x at hx
  have hxX : x ∈ X A := hx ▸ hm (into_retr x)
  exact ⟨x, hxX, by rwa [fixes_retr hxX] at hx⟩

-- Direct application to Nash's correspondence on X, before any enlargement.
theorem pnas_direct (fp : KakutaniOn (X A)) (v : V A) (hv : ∀ i a, Continuous (v i a)) :
    ∃ x ∈ X A, x ∈ B v x := by
  have hc : IsClosed (X A) := compact_X.isClosed
  exact fp (B v) (fun x _ => B_subset v x) (fun x _ => B_nonempty v x)
    (fun x _ => B_convex v x)
    ((hc.preimage continuous_fst).inter (B_closedGraph v hv hc))

-- Separate stress test even if the principle is granted only on a larger D.
theorem pnas {D : Set (E A)} (incl : X A ⊆ D) (closedD : IsClosed D)
    (fp : KakutaniOn D) (v : V A) (hv : ∀ i a, Continuous (v i a)) :
    ∃ x ∈ X A, x ∈ B v x := by
  let F : E A → Set (E A) := fun z => B v (retr z)
  have graph : IsClosed {p : E A × E A | p.1 ∈ D ∧ p.2 ∈ F p.1} := by
    have gr := B_closedGraph v hv compact_X.isClosed
    have hc : Continuous (fun p : E A × E A => (retr p.1, p.2)) :=
      (cont_retr.comp continuous_fst).prodMk continuous_snd
    exact (closedD.preimage continuous_fst).inter (gr.preimage hc)
  obtain ⟨x, _, hx⟩ := fp F (fun z _ => (B_subset v (retr z)).trans incl)
    (fun z _ => B_nonempty v (retr z)) (fun z _ => B_convex v (retr z)) graph
  change x ∈ B v (retr x) at hx
  have hxX := hx.1
  exact ⟨x, hxX, by rwa [fixes_retr hxX] at hx⟩

theorem annals_fixed (fp : BrouwerOn (X A)) (v : V A) (hv : ∀ i a, Continuous (v i a)) :
    ∃ x ∈ X A, annals v x = x := fp (annals v) (annals_cont v hv) (annals_maps v)

theorem thesis_fixed (fp : BrouwerOn (X A)) (v : V A) (hv : ∀ i a, Continuous (v i a))
    (t : ℝ) (ht : 0 < t) : ∃ x ∈ X A, thesis v t x = x :=
  fp (thesis v t) (thesis_cont v hv t ht) (thesis_maps v t ht)

-- Unilateral optimality for every mixed deviation, with the opponents unchanged.
def Optimal (v : V A) (x : E A) : Prop :=
  x ∈ X A ∧ ∀ i (z : A i → ℝ), z ∈ stdSimplex ℝ (A i) →
    ∑ a, z a * v i a x ≤ avg v x i

theorem best_optimal (v : V A) {x : E A} (hx : x ∈ B v x) : Optimal v x := by
  refine ⟨hx.1, ?_⟩
  intro i z hz
  have hi : x i ∈ stdSimplex ℝ (A i) := hx.1 i trivial
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ (fun b => v i b x)
    Finset.univ_nonempty
  calc
    _ ≤ ∑ b, z b * v i a x :=
      Finset.sum_le_sum (fun b hb => mul_le_mul_of_nonneg_left (ha b hb) (hz.1 b))
    _ = ∑ b, x i b * v i a x := by rw [← Finset.sum_mul, ← Finset.sum_mul, hz.2, hi.2]
    _ ≤ avg v x i := by
      apply Finset.sum_le_sum
      intro b _
      rcases (hi.1 b).eq_or_lt with h|h
      · rw [← h, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hx.2 i b a h) h.le


-- Choose a minimum *among positively weighted actions*, as on p. 288.
theorem low_used (v : V A) {x : E A} (hx : x ∈ X A) (i : I) :
    ∃ a : A i, 0 < x i a ∧ v i a x ≤ avg v x i := by
  classical
  have hi : x i ∈ stdSimplex ℝ (A i) := hx i trivial
  let U := Finset.univ.filter (fun a => 0 < x i a)
  have ne : U.Nonempty := by
    by_contra h
    have z : ∑ a, x i a = 0 := by
      refine Finset.sum_eq_zero fun a ha => le_antisymm (le_of_not_gt ?_) (hi.1 a)
      intro hp
      exact h ⟨a, Finset.mem_filter.mpr ⟨ha, hp⟩⟩
    exact one_ne_zero (hi.2.symm.trans z)
  obtain ⟨a, ha, least⟩ := Finset.exists_min_image U (fun b => v i b x) ne
  refine ⟨a, (Finset.mem_filter.mp ha).2, ?_⟩
  calc
    v i a x = ∑ b, x i b * v i a x := by rw [← Finset.sum_mul, hi.2, one_mul]
    _ ≤ avg v x i := by
      apply Finset.sum_le_sum
      intro b hb
      rcases (hi.1 b).eq_or_lt with h|h
      · rw [← h, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (least b (Finset.mem_filter.mpr ⟨hb,h⟩)) h.le

theorem annals_optimal (v : V A) {x : E A} (hx : x ∈ X A)
    (fix : annals v x = x) : Optimal v x := by
  refine ⟨hx, ?_⟩
  intro i z hz
  obtain ⟨a, pa, low⟩ := low_used v hx i
  have ge : excess v x i a = 0 := max_eq_left (sub_nonpos.mpr low)
  have eq : (x i a + excess v x i a) / annDen v x i = x i a :=
    congrFun (congrFun fix i) a
  rw [ge, add_zero, div_eq_iff (annDen_pos v x i).ne'] at eq
  have den : annDen v x i = 1 :=
    mul_left_cancel₀ pa.ne' (eq.symm.trans (mul_one _).symm)
  have zero : ∑ b, excess v x i b = 0 := by
    exact add_left_cancel (den.trans (add_zero _).symm)
  have ub (b : A i) : v i b x ≤ avg v x i := by
    have h := Finset.single_le_sum (f := excess v x i) (fun j _ => le_max_left _ _)
      (Finset.mem_univ b)
    rw [zero] at h
    exact sub_nonpos.mp ((le_max_right _ _).trans h)
  calc
    _ ≤ ∑ b, z b * avg v x i :=
      Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (ub b) (hz.1 b)
    _ = avg v x i := by rw [← Finset.sum_mul, hz.2, one_mul]

-- Compactness supplies a convergent subsequence of the approximating fixed points.
-- A positively weighted action cannot trail another pure action at the limit.
theorem thesis_optimal (fp : BrouwerOn (X A)) (v : V A) (hv : ∀ i a, Continuous (v i a)) :
    ∃ x, Optimal v x := by
  let t := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have tpos (n : ℕ) : 0 < t n :=
    div_pos zero_lt_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
  have td : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose y hy hfix using fun n => thesis_fixed fp v hv (t n) (tpos n)
  obtain ⟨x,hx,φ,mono,lim⟩ := (compact_X (A := A)).tendsto_subseq hy
  refine ⟨x, best_optimal v ⟨hx, ?_⟩⟩
  intro i a b hp
  apply le_of_not_gt
  intro gap
  have wt : Continuous (fun z : E A => z i a) :=
    (continuous_apply a).comp (continuous_apply i)
  have pos : ∀ᶠ n in atTop, 0 < y (φ n) i a :=
    tendsto_const_nhds.eventually_lt ((wt.tendsto x).comp lim) hp
  have upper : Tendsto (fun n => v i a (y (φ n)) + t (φ n)) atTop (𝓝 (v i a x)) := by
    simpa only [add_zero, Function.comp_def] using
      (((hv i a).tendsto x).comp lim).add (td.comp mono.tendsto_atTop)
  have dom : ∀ᶠ n in atTop, v i a (y (φ n)) + t (φ n) < v i b (y (φ n)) :=
    upper.eventually_lt (((hv i b).tendsto x).comp lim) gap
  obtain ⟨n, pn, dn⟩ := (pos.and dom).exists
  have best : v i b (y (φ n)) ≤ topPay v (y (φ n)) i :=
    Finset.le_sup' (fun j => v i j (y (φ n))) (Finset.mem_univ b)
  have z : raw v (t (φ n)) (y (φ n)) i a = 0 := by
    apply max_eq_left
    linarith
  have ft : raw v (t (φ n)) (y (φ n)) i a / thDen v (t (φ n)) (y (φ n)) i =
      y (φ n) i a := congrFun (congrFun (hfix (φ n)) i) a
  rw [z,zero_div] at ft
  exact pn.ne ft

-- Fixed-point theorem forms for arbitrary compact convex subsets of this
-- finite-dimensional ambient space. Inputs are explicit, not new axioms.
theorem ambient_finite : FiniteDimensional ℝ (E A) := by infer_instance

def KakutaniForm (A : I → Type) : Prop :=
  ∀ D : Set (E A), D.Nonempty → IsCompact D → Convex ℝ D → KakutaniOn D
def BrouwerForm (A : I → Type) : Prop :=
  ∀ D : Set (E A), D.Nonempty → IsCompact D → Convex ℝ D → BrouwerOn D

section Conclusions
variable [DecidableEq I] [∀ i, DecidableEq (A i)]
variable (u : I → (∀ i, A i) → ℝ)

theorem by_PNAS (K : KakutaniForm A) : ∃ x, Optimal (purePay u) x := by
  obtain ⟨x, _, h⟩ := pnas_direct
    (K _ nonempty_X compact_X convex_X) (purePay u) (pure_cont u)
  exact ⟨x, best_optimal _ h⟩

theorem by_Annals (H : BrouwerForm A) : ∃ x, Optimal (purePay u) x := by
  obtain ⟨x, hx, h⟩ := annals_fixed (H _ nonempty_X compact_X convex_X)
    (purePay u) (pure_cont u)
  exact ⟨x, annals_optimal _ hx h⟩

theorem by_dissertation (H : BrouwerForm A) : ∃ x, Optimal (purePay u) x :=
  thesis_optimal (H _ nonempty_X compact_X convex_X) (purePay u) (pure_cont u)

theorem on_enclosing_set {D : Set (E A)} (incl : X A ⊆ D) (cl : IsClosed D)
    (H : KakutaniOn D ∨ BrouwerOn D) : ∃ x, Optimal (purePay u) x := by
  rcases H with K|Br
  · obtain ⟨x, _, h⟩ := pnas incl cl K (purePay u) (pure_cont u)
    exact ⟨x, best_optimal _ h⟩
  · obtain ⟨x, hx, h⟩ := annals_fixed (restrict_brouwer incl Br) (purePay u) (pure_cont u)
    exact ⟨x, annals_optimal _ hx h⟩

theorem on_cube (H : KakutaniOn (A := A) (Icc 0 1) ∨ BrouwerOn (A := A) (Icc 0 1)) :
    ∃ x, Optimal (purePay u) x :=
  on_enclosing_set u cube_X isClosed_Icc H
end Conclusions

#print axioms compact_X
#print axioms convex_X
#print axioms nonempty_X
#print axioms pure_cont
#print axioms ambient_finite
#print axioms pnas_direct
#print axioms annals_fixed
#print axioms thesis_fixed
#print axioms B_eventually_subset
#print axioms by_PNAS
#print axioms by_Annals
#print axioms by_dissertation
#print axioms on_cube
#print axioms on_enclosing_set

end FPReduction
end

