import MHDFourCusp.TiltedChartSheet
import MHDFourCusp.TiltedChartFlat
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A periodic graph of contact times, without continuous choices of clocks

For each target choose a single maximizing slope. The supporting
inequalities between the resulting charts control the time function
even if the choice of slope is discontinuous. The times below are
delays from the common entrance; the impacts use absolute physical time.
-/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 7500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set
open FullBoundary (Problem Development)
open PressureRows (Chart)
open FullCover (Angles Slope qCos vSin rate)
open History (speed)

variable {P : Problem 2 State} {u : Development P}
  {a b : Strip.Point 2} {q₀ : Chart} {i : Family} {t₀ ε κ μ η hi : ℝ}

private theorem speed_shift {d : Angles} (per : ∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = d j)
    (p : Slope) (z : Angles) : speed κ p (d+z) = speed κ p z := by
  have cos (j) : Real.cos (d j) = 1 := (Real.cos_eq_one_iff _).mpr (per j)
  have sin (j) : Real.sin (d j) = 0 := by
    nlinarith only [Real.sin_sq_add_cos_sq (d j),cos j]
  simp [speed,rate,qCos,FullCover.dot,Real.sin_add,Real.cos_add,cos,sin]

private theorem unit_speed {d : Angles} (per : ∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = d j)
    (p : Slope) : speed κ p d = 1 := by
  simpa [speed,rate,qCos,FullCover.dot] using speed_shift (κ := κ) per p 0

private theorem speed_loss {p : Slope} (hp : ‖p‖ ≤ κ) (d : Angles) :
    1 - speed κ p d ≤ 4*κ*‖d‖ := by
  have hk := (norm_nonneg p).trans hp
  have coord (j) : |d j| ≤ ‖d‖ := by simpa using norm_le_pi_norm d j
  have one (j) : 1-Real.cos (d j) ≤ ‖d‖ := by
    have bound := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
      (f := Real.cos) (C := 1) (fun x _ => Real.differentiableAt_cos)
      (fun x _ => by rw [Real.deriv_cos,norm_neg,Real.norm_eq_abs]
                     exact Real.abs_sin_le_one x)
      (mem_univ (0:ℝ)) (mem_univ (d j))
    simp only [Real.cos_zero,one_mul,sub_zero,Real.norm_eq_abs] at bound
    rw [abs_sub_comm] at bound
    exact (le_abs_self _).trans (bound.trans (coord j))
  have term (j) : -(κ*‖d‖) ≤ p j * Real.sin (d j) := by
    apply neg_le.mp
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul ((PiLp.norm_apply_le p j).trans hp)
      (Real.abs_sin_le_abs.trans (coord j)) (abs_nonneg _) hk
  simp only [speed,rate,qCos,FullCover.dot,FullCover.vSin_apply]
  linarith only [term 0,term 1,mul_le_mul_of_nonneg_left (one 0) hk,
    mul_le_mul_of_nonneg_left (one 1) hk]

/-- A supporting clock at each transverse target. No upper bound on a
time difference or regularity of the chosen slopes occurs in the data. -/
structure Supports (κ : ℝ) (T : Angles → ℝ) (p : Angles → Slope) : Prop where
  size : ∀ y, ‖p y‖ ≤ κ
  below : ∀ y z, T y * speed κ (p y) (z-y) ≤ T z

theorem Supports.periodic {T : Angles → ℝ} {p : Angles → Slope}
    (h : Supports κ T p) (j : Fin 2) :
    Function.Periodic T ((2*Real.pi) • (Pi.single j 1 : Angles)) := by
  let d := (2*Real.pi) • (Pi.single j 1 : Angles)
  have per (k) : ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = d k := by
    by_cases eq : k = j
    · exact ⟨1,by simp [d,eq]⟩
    · exact ⟨0,by simp [d,Pi.single_apply,eq]⟩
  have back (k) : ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = (-d) k := by
    obtain ⟨n,hn⟩ := per k
    exact ⟨-n,by simp [hn]⟩
  intro y
  have h₁ := h.below y (y+d)
  have h₂ := h.below (y+d) y
  rw [add_sub_cancel_left,unit_speed per,mul_one] at h₁
  rw [show y-(y+d) = -d by abel,unit_speed back,mul_one] at h₂
  exact le_antisymm h₂ h₁

theorem Supports.bound {T : Angles → ℝ} {p : Angles → Slope}
    (h : Supports κ T p) (pos : ∀ y, 0 < T y) (cap : ∀ y, T y ≤ hi) (y z : Angles) :
    |T y - T z| ≤ 4*κ*hi*‖y-z‖ := by
  have step (v w : Angles) : T v - T w ≤ 4*κ*hi*‖w-v‖ := by
    have hk := (norm_nonneg _).trans (h.size v)
    have d := mul_le_mul_of_nonneg_left (speed_loss (h.size v) (w-v)) (pos v).le
    have u := mul_le_mul_of_nonneg_right (cap v) (show 0 ≤ 4*κ*‖w-v‖ by positivity)
    linarith only [d,u,h.below v w]
  rw [abs_sub_le_iff]
  exact ⟨by rw [norm_sub_rev]; exact step y z,step z y⟩

/-- Contact on every fibre of the torus, with a periodic time graph.
This does not assert that there are no other parts of the boundary. -/
structure ContactGraph (u : Development P) (q₀ : Chart) (t₀ κ lo hi : ℝ)
    (T : Angles → ℝ) (X : Angles → Point) : Prop where
  bounds : ∀ y, T y ∈ Icc lo hi
  periodic : ∀ j : Fin 2, Function.Periodic T ((2*Real.pi) • (Pi.single j 1 : Angles))
  slope : ∀ y z, |T y - T z| ≤ 4*κ*hi*‖y-z‖
  touch : ∀ y, Impact u q₀ y (t₀+T y) (X y)

/-- The slope parameter is restricted to the closed disk. There is no
requirement to construct charts for arbitrary (possibly negative) lapses. -/
abbrev Pencil (u : Development P) (q₀ : Chart) (t₀ : ℝ) (i : Family) (ε κ : ℝ)
    (a b : Strip.Point 2) :=
  ∀ (z : Angles) (p : Slope), ‖p‖ ≤ κ →
    Sheet u q₀ t₀ i ε (fun y : Icc a b => speed κ p (offset z y))

theorem envelope (he : 0 < ε) (hk : 0 < κ) (hκ : κ ≤ 1/12)
    (lo : ∀ j : Fin 2, a j.succ = 0) (up : ∀ j : Fin 2, b j.succ = 2*Real.pi)
    (flat : Sheet u q₀ t₀ i ε (fun _ : Icc a b => 1))
    (H : Pencil u q₀ t₀ i ε κ a b)
    (order : flat.T ≤ hi) (narrow : hi < flat.T*(1+κ/20))
    (thin : ∃ x ∈ Icc (a 0) (b 0), ∀ y : Icc a b, y.val 0 = x →
      flat.G y ≤ clockFactor i*ε/2*(hi-flat.T))
    (hμ : 0 < μ) (small : η < μ * (flat.T/2) * κ)
    (test : ∀ z p hp, (H z p hp).history.WellTest (offset z) κ μ η p) :
    ∃ T X, ContactGraph u q₀ t₀ κ flat.T hi T X := by
  choose p hp _peak contact point using fun z =>
    hit z he hk hκ lo up flat (H z) order narrow thin hμ small (test z)
  choose c zero phase using contact
  choose X hx using point
  let h := fun z => H z (p z) (hp z).le
  let T := fun z => (h z).T
  have lower (z) (y : Icc a b) : 1/2 ≤ speed κ (p z) (offset z y) :=
    (FullCover.torus_rate hk hκ (hp z).le _).1
  have pos (z) (y : Icc a b) := (by norm_num : (0:ℝ) < 1/2).trans_le (lower z y)
  have support : Supports κ T p := by
    refine ⟨fun z => (hp z).le,?_⟩
    intro z w
    have cmp := (((h z).agree (h w) (c w) (pos z _) (pos w _)).at_contact
      he (pos z _) (lower w _) (zero w)).1
    have sub : offset z (c w) = offset w (c w) + (w-z) := by
      funext j
      simp only [offset,Pi.add_apply,Pi.sub_apply]
      ring
    change T z * speed κ (p z) (offset z (c w)) ≤ T w * speed κ (p w) (offset w (c w)) at cmp
    rw [unit_speed (phase w),mul_one,sub,speed_shift (phase w)] at cmp
    exact cmp
  have bounds (z) : T z ∈ Icc flat.T hi := by
    have first := ((flat.agree (h z) (c z) zero_lt_one (pos z _)).at_contact
      he zero_lt_one (lower z _) (zero z)).1
    change flat.T * 1 ≤ T z * speed κ (p z) (offset z (c z)) at first
    rw [unit_speed (phase z),mul_one,mul_one] at first
    obtain ⟨l,hl,value⟩ := thin
    obtain ⟨y,hy,eq⟩ := torus_label lo up hl z 0
    have cap := (flat.agree (h z) y zero_lt_one (pos z y)).flat_upper he (pos z y)
      (FullCover.torus_rate hk hκ (hp z).le _).2 order (value y hy)
    change T z * speed κ (p z) (offset z y) ≤ hi at cap
    have one : speed κ (p z) (offset z y) = 1 := (eq κ (p z)).trans
      (by simp [rate,qCos,FullCover.dot])
    rw [one,mul_one] at cap
    exact ⟨first,cap⟩
  exact ⟨T,X,bounds,support.periodic,
    support.bound (fun z => (h z).pos) (fun z => (bounds z).2),hx⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
