import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- A three-action game and the role of calibrated beliefs.
   H and T give row a unit for matching binary actions, column a unit
   for mismatching. A binary action pays zero against S. S pays 1
   against S and 1/2 + d otherwise. -/
noncomputable section
namespace SafeGame

structure Mix where
  h : ℝ
  t : ℝ
  s : ℝ
  nh : 0 ≤ h
  nt : 0 ≤ t
  ns : 0 ≤ s
  total : h + t + s = 1

def S : Mix := ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num⟩

theorem isS (x : Mix) (h : x.h = 0) (t : x.t = 0) : x = S := by
  have hs : x.s = 1 := by linarith [x.total]
  cases x
  simp only at h t hs
  subst_vars
  rfl

def safe (d : ℝ) (x : Mix) := (1/2 + d) * (x.h + x.t) + x.s

theorem safe_floor (x : Mix) {d : ℝ} (dsmall : d < 1/5) :
    1/2 + d ≤ safe d x := by
  unfold safe
  rw [show x.h + x.t = 1 - x.s by linarith [x.total]]
  linarith [mul_nonneg (show 0 ≤ 1/2 - d by linarith) x.ns]

def tv (b x : Mix) :=
  (|b.h - x.h| + |b.t - x.t| + |b.s - x.s|) / 2

theorem tv_same (x : Mix) : tv x x = 0 := by simp [tv]

theorem tv_h (b x : Mix) : b.h - x.h ≤ tv b x := by
  unfold tv
  linarith [b.total, x.total, le_abs_self (b.h - x.h),
    neg_le_abs (b.t - x.t), neg_le_abs (b.s - x.s)]

theorem tv_t (b x : Mix) : b.t - x.t ≤ tv b x := by
  unfold tv
  linarith [b.total, x.total, neg_le_abs (b.h - x.h),
    le_abs_self (b.t - x.t), neg_le_abs (b.s - x.s)]

/- Each binary action used with positive probability must have a
   witnessing belief. It must be at least as good as S, or strictly
   better in the strict version. This necessary condition allows the
   witnessing belief to vary across actions and across players. -/
def justified (strict : Bool) (d η freq : ℝ) (other : Mix)
    (win : Mix → ℝ) : Prop :=
  0 < freq → ∃ b : Mix, tv b other ≤ η ∧ safe d b ≤ win b ∧
                               (strict = true → safe d b < win b)

def calibrated (strict : Bool) (d η : ℝ) (x y : Mix) : Prop :=
  justified strict d η x.h y Mix.h ∧
  justified strict d η x.t y Mix.t ∧
  justified strict d η y.h x Mix.t ∧
  justified strict d η y.t x Mix.h

theorem majority {strict : Bool} {d η freq : ℝ} {other : Mix}
    {win : Mix → ℝ} (small : d < 1/5) (bound : η ≤ d)
    (edge : η < d ∨ strict = true)
    (tv_bound : ∀ b x, win b - win x ≤ tv b x)
    (j : justified strict d η freq other win) (pos : 0 < freq) :
    1/2 < win other := by
  obtain ⟨b, err, weak, strong⟩ := j pos
  have floor := safe_floor b small
  have near := tv_bound b other
  rcases edge with lt | st
  · linarith
  · linarith [strong st]

theorem threshold {strict : Bool} {d η : ℝ} {x y : Mix}
    (small : d < 1/5) (bound : η ≤ d) (edge : η < d ∨ strict = true)
    (hj : calibrated strict d η x y) : x = S ∧ y = S := by
  obtain ⟨xh, xt, yh, yt⟩ := hj
  have p := majority small bound edge tv_h xh
  have q := majority small bound edge tv_t yh
  have r := majority small bound edge tv_t xt
  have s := majority small bound edge tv_h yt
  have noxh : x.h = 0 := by
    apply le_antisymm _ x.nh
    apply le_of_not_gt
    intro z
    have a := p z
    have b := q (by linarith)
    have c := r (by linarith)
    linarith [y.total, y.ns]
  have noyt : y.t = 0 := by
    apply le_antisymm _ y.nt
    exact le_of_not_gt (fun z => by linarith [s z])
  have noxt : x.t = 0 := by
    apply le_antisymm _ x.nt
    exact le_of_not_gt (fun z => by linarith [r z])
  have noyh : y.h = 0 := by
    apply le_antisymm _ y.nh
    exact le_of_not_gt (fun z => by linarith [q z])
  exact ⟨isS _ noxh noxt, isS _ noyh noyt⟩

def pay (h t s : ℝ) (x : Mix) := x.h * h + x.t * t + x.s * s

def row (d : ℝ) (x y : Mix) := pay y.h y.t (safe d y) x
def col (d : ℝ) (x y : Mix) := pay x.t x.h (safe d x) y

def NE (d : ℝ) (x y : Mix) : Prop :=
  (∀ a, row d a y ≤ row d x y) ∧ (∀ b, col d x b ≤ col d x y)

def dropH (x : Mix) : Mix :=
  ⟨0, x.t, x.s+x.h, le_rfl, x.nt, add_nonneg x.ns x.nh, by linarith [x.total]⟩
def dropT (x : Mix) : Mix :=
  ⟨x.h, 0, x.s+x.t, x.nh, le_rfl, add_nonneg x.ns x.nt, by linarith [x.total]⟩

theorem support {h t s : ℝ} {x : Mix}
    (br : ∀ a, pay h t s a ≤ pay h t s x) :
    (0 < x.h → s ≤ h) ∧ (0 < x.t → s ≤ t) := by
  constructor
  · intro pos
    have drop := br (dropH x)
    simp only [pay, dropH] at drop
    exact le_of_not_gt (fun lt => by linarith [mul_pos pos (sub_pos.mpr lt)])
  · intro pos
    have drop := br (dropT x)
    simp only [pay, dropT] at drop
    exact le_of_not_gt (fun lt => by linarith [mul_pos pos (sub_pos.mpr lt)])

theorem exact_justified {d freq : ℝ} {other : Mix} {win : Mix → ℝ}
    (br : 0 < freq → safe d other ≤ win other) :
    justified false d 0 freq other win := by
  intro pos
  exact ⟨other, le_of_eq (tv_same _), br pos, by simp⟩

theorem ne_calibrated {d : ℝ} {x y : Mix} (hne : NE d x y) :
    calibrated false d 0 x y := by
  rcases hne with ⟨hr, hc⟩
  unfold row at hr
  unfold col at hc
  have r := support hr
  have c := support hc
  exact ⟨exact_justified r.1, exact_justified r.2,
         exact_justified c.1, exact_justified c.2⟩

theorem payoff_at_S (d : ℝ) (x : Mix) : row d x S = x.s ∧ col d S x = x.s := by
  simp [row, col, S, pay, safe]

theorem strict_equilibrium (d : ℝ) (x : Mix) (diff : x ≠ S) :
    row d x S < row d S S ∧ col d S x < col d S S := by
  have lt : x.s < 1 := by
    apply lt_of_not_ge
    intro h
    exact diff (isS _ (by linarith [x.total,x.nh,x.nt]) (by linarith [x.total,x.nh,x.nt]))
  rw [(payoff_at_S d x).1, (payoff_at_S d x).2, (payoff_at_S d S).1,
      (payoff_at_S d S).2]
  exact ⟨lt, lt⟩

theorem unique_NE {d : ℝ} (pos : 0 < d) (small : d < 1/5) (x y : Mix) :
    NE d x y ↔ x = S ∧ y = S := by
  constructor
  · intro h
    exact threshold small (le_of_lt pos) (Or.inl pos) (ne_calibrated h)
  · rintro ⟨rfl,rfl⟩
    constructor
    · intro a
      rw [(payoff_at_S d a).1, (payoff_at_S d S).1]
      change a.s ≤ 1
      linarith [a.total,a.nh,a.nt]
    · intro b
      rw [(payoff_at_S d b).2, (payoff_at_S d S).2]
      change b.s ≤ 1
      linarith [b.total,b.nh,b.nt]

/- Sharp witnesses. The actual marginals are fair binary coins.
   The belief favoring a given binary action tilts the opponent's
   binary coin by e, just enough to tie S at e=d, or beat S above d.
   This checks rationality and distances in the finite payoff table.
   There is no assumption of correct beliefs or a common prior here. -/
def fair : Mix := ⟨1/2, 1/2, 0, by norm_num, by norm_num, le_rfl, by norm_num⟩

theorem fair_not_safe : fair ≠ S := by
  intro h
  have eq := congrArg Mix.s h
  norm_num [fair, S] at eq

theorem fair_regret (d : ℝ) :
    row d S fair - row d fair fair = d ∧
    col d fair S - col d fair fair = d := by
  unfold row col pay fair S safe
  constructor <;> ring

theorem sharp_witness {strict : Bool} {d η e : ℝ}
    (hd : 0 < d) (hd₁ : d ≤ e) (hd₂ : strict = true → d < e)
    (he : e < 1/2) (heη : e ≤ η) :
    ∃ bH bT : Mix,
      tv bH fair = e ∧ tv bT fair = e ∧
      bH.t < bH.h ∧ bT.h < bT.t ∧
      safe d bH ≤ bH.h ∧ safe d bT ≤ bT.t ∧
      (strict = true → safe d bH < bH.h ∧ safe d bT < bT.t) ∧
      calibrated strict d η fair fair := by
  let bH : Mix := ⟨1/2+e, 1/2-e, 0, by linarith, by linarith, le_rfl, by ring⟩
  let bT : Mix := ⟨1/2-e, 1/2+e, 0, by linarith, by linarith, le_rfl, by ring⟩
  have pos : 0 < e := by linarith
  have a : |(1/2+e)-1/2| = e := by rw [abs_of_pos (by linarith)]; ring
  have b : |(1/2-e)-1/2| = e := by rw [abs_of_neg (by linarith)]; ring
  have eh : tv bH fair = e := by
    simp only [tv, bH, fair, a, b, sub_self, abs_zero]
    ring
  have et : tv bT fair = e := by
    simp only [tv, bT, fair, a, b, sub_self, abs_zero]
    ring
  have wh : safe d bH ≤ bH.h := by
    simp only [safe, bH]
    linarith
  have wt : safe d bT ≤ bT.t := by
    simp only [safe, bT]
    linarith
  have st : strict = true → safe d bH < bH.h ∧ safe d bT < bT.t := by
    intro h
    simp only [safe, bH, bT]
    constructor <;> linarith [hd₂ h]
  have jh : ∀ f, justified strict d η f fair Mix.h := by
    intro f _
    exact ⟨bH, by rw [eh]; exact heη, wh, fun h => (st h).1⟩
  have jt : ∀ f, justified strict d η f fair Mix.t := by
    intro f _
    exact ⟨bT, by rw [et]; exact heη, wt, fun h => (st h).2⟩
  exact ⟨bH, bT, eh, et, by dsimp [bH]; linarith, by dsimp [bT]; linarith,
         wh, wt, st, jh _, jt _, jt _, jh _⟩

theorem sharp_weak {d : ℝ} (hd : 0 < d) (small : d < 1/5) :
    calibrated false d d fair fair ∧ ¬ NE d fair fair := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ :=
    sharp_witness (strict := false) hd (le_refl d) (by simp) (by linarith) (le_refl d)
  exact ⟨h, fun ne => fair_not_safe (((unique_NE hd small _ _).mp ne).1)⟩

theorem sharp_strict {d η : ℝ} (hd : 0 < d) (small : d < 1/5) (hη : d < η) :
    calibrated true d η fair fair ∧ ¬ NE d fair fair := by
  let e := (d + min η (1/2))/2
  have low : d < min η (1/2) := lt_min hη (by linarith)
  have dl : d < e := by dsimp [e]; linarith
  have eh : e < 1/2 := by
    dsimp [e]
    linarith [min_le_right η (1/2)]
  have et : e ≤ η := by
    dsimp [e]
    linarith [min_le_left η (1/2)]
  obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ :=
    sharp_witness (strict := true) hd dl.le (fun _ => dl) eh et
  exact ⟨h, fun ne => fair_not_safe (((unique_NE hd small _ _).mp ne).1)⟩

#print axioms fair_regret
#print axioms sharp_witness
#print axioms sharp_weak
#print axioms sharp_strict

#print axioms safe_floor
#print axioms tv_h
#print axioms tv_t
#print axioms majority
#print axioms threshold
#print axioms ne_calibrated
#print axioms strict_equilibrium
#print axioms unique_NE
end SafeGame
end

