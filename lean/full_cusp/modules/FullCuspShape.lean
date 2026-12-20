import FullCuspLift
import FullCuspStrip

/-!
# Uniform shape of all tilted cuts

The same longitudinal annulus separates every possible first contact
from the boundary of its label chart. Comparing both endpoints of the
inner strip to the center gives the signs of the first derivative by
convexity. The time derivative uses the clock rate once.
-/
namespace Cusp.FullClock
open Set Cartesian SimpleWave Strip StripNorm Branch FullCurrent
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ}
  {g : Setup A D B Ω f w x₀ ℓ} {N : ℕ} {center radius τ δ : ℝ}
  {b : FrameData g N center radius τ} {J : Init E} {i : Parameter δ}

/-- This tolerance depends only on the reference profile and chart. -/
def Setup.shapeTol (g : Setup A D B Ω f w x₀ ℓ) :=
  min (g.win.r/2) (g.ref.lower*(g.win.r/2)^2/(10*g.ref.c))

theorem Setup.shapeTol_pos (g : Setup A D B Ω f w x₀ ℓ) : 0 < g.shapeTol := by
  have hr := g.win.radius
  have hl := g.ref.low
  have hc := g.ref.positive
  unfold shapeTol
  positivity

private theorem edge_signs {r : ℝ} {p q s : ℝ → ℝ} (hr : 0 < r)
    (hp : ∀ z ∈ Icc (-r) r, HasDerivAt p (q z) z)
    (hq : ∀ z ∈ Icc (-r) r, HasDerivAt q (s z) z)
    (hs : ∀ z ∈ Icc (-r) r, 0 < s z)
    (left : p 0 < p (-r)) (right : p 0 < p r) :
    q (-r) < 0 ∧ 0 < q r := by
  have hl : -r ∈ Icc (-r) r := ⟨le_rfl, by linarith⟩
  have hu : r ∈ Icc (-r) r := ⟨hl.2, le_rfl⟩
  have h₀ : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  have mono := (FromGraph.branch_strict hq hs).monotoneOn
  obtain ⟨l,h₁,e₁⟩ := FromGraph.branch_secant hp hl h₀ (neg_lt_zero.mpr hr)
  obtain ⟨u,h₂,e₂⟩ := FromGraph.branch_secant hp h₀ hu hr
  constructor
  · apply (mono hl h₁ h₁.1).trans_lt
    by_contra! h
    linarith [mul_nonneg h (sub_nonneg.mpr h₀.1)]
  · apply lt_of_lt_of_le _ (mono h₂ hu h₂.2)
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr hr.le)]

namespace Cut
variable (c : Cut b J i) (m : c.graph.Graph)

private theorem window (hτ : 0 < τ) (hT : τ < Plane.T w x₀)
    (narrow : 160*Plane.T w x₀ *δ ≤ τ) (y : Plane) (t : ℝ)
    (ht : t ∈ Icc (baseTime w x₀ τ) (c.H y)) :
    |t/(1+i.d y)-Plane.T w x₀| ≤ τ := by
  have h := (c.frame_time hτ hT narrow y).2 t ht
  exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2,c.cap_time.2]⟩

/-- The cost of replacing the clock time by the unperturbed shock time
is absorbed on the whole reference chart. -/
theorem compare_terminal (hτ : 0 < τ) (hT : τ < Plane.T w x₀)
    (narrow : 160*Plane.T w x₀ *δ ≤ τ) (tight : τ ≤ g.shapeTol)
    (small : b.ξ J i ≤ min τ 1)
    (y : Plane) (t : ℝ) (ht : t ∈ Icc (baseTime w x₀ τ) (c.H y))
    (a : ℝ) (ha : a ∈ Icc (-g.ref.r) g.ref.r) :
    |c.P m 1 t y a - (deriv g.ref.ξ a + Plane.T w x₀ * deriv (w ∘ g.ref.ξ) a)| ≤
      g.ref.lower*(g.win.r/2)^2/4 := by
  have hc := g.ref.positive
  have band := g.ref.band a ((abs_le.mpr ha).trans_lt (by linarith [g.ref.width]))
  have speed : |deriv (w ∘ g.ref.ξ) a| ≤ 2*g.ref.c :=
    abs_le.mpr ⟨by linarith [band.2],by linarith [band.1]⟩
  have err : |(t/(1+i.d y)-Plane.T w x₀)*deriv (w ∘ g.ref.ξ) a| ≤ τ*(2*g.ref.c) := by
    rw [abs_mul]
    exact mul_le_mul (c.window hτ hT narrow y t ht) speed (abs_nonneg _) hτ.le
  have step := (le_div_iff₀ (show 0 < 10*g.ref.c by positivity)).mp (le_min_iff.mp tight).2
  have size := mul_le_mul_of_nonneg_right (le_min_iff.mp small).1 hc.le
  have comparison := c.spacing_error m hτ hT narrow y t ht a ha
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp err).1,(abs_le.mp comparison).1,
      step,size,mul_pos hτ hc],
    by linarith only [(abs_le.mp err).2,(abs_le.mp comparison).2,step,size,mul_pos hτ hc]⟩

/-- Every zero of the spacing, for any clock and any transverse point,
lies strictly inside the common strip. -/
theorem annulus (hτ : 0 < τ) (hT : τ < Plane.T w x₀)
    (narrow : 160*Plane.T w x₀ *δ ≤ τ) (tight : τ ≤ g.shapeTol)
    (small : b.ξ J i ≤ min τ 1)
    (y : Plane) (t : ℝ) (ht : t ∈ Icc (baseTime w x₀ τ) (c.H y))
    (a : ℝ) (ha : a ∈ Icc (-g.ref.r) g.ref.r) (out : g.win.r/2 ≤ |a|) :
    g.ref.lower*(g.win.r/2)^2/2 ≤ c.P m 1 t y a := by
  have h := (abs_le.mp (c.compare_terminal m hτ hT narrow tight small y t ht a ha)).1
  have q := (g.ref.quadratic a ((abs_le.mpr ha).trans_lt (by linarith [g.ref.width]))).1
  have hs := pow_le_pow_left₀ (show 0 ≤ g.win.r/2 by linarith [g.win.radius]) out 2
  rw [sq_abs] at hs
  linarith only [h,q,mul_le_mul_of_nonneg_left hs g.ref.low.le,
    mul_nonneg g.ref.low.le (sq_nonneg (g.win.r/2))]

theorem center_spacing (hτ : 0 < τ) (hT : τ < Plane.T w x₀)
    (narrow : 160*Plane.T w x₀ *δ ≤ τ) (tight : τ ≤ g.shapeTol)
    (small : b.ξ J i ≤ min τ 1)
    (y : Plane) (t : ℝ) (ht : t ∈ Icc (baseTime w x₀ τ) (c.H y)) :
    c.P m 1 t y 0 < g.ref.lower*(g.win.r/2)^2/2 := by
  have hr := g.ref.width
  have h := (abs_le.mp (c.compare_terminal m hτ hT narrow tight small y t ht 0
    ⟨by linarith,hr.le⟩)).2
  have q := (g.ref.quadratic 0 (by rw [abs_zero]; positivity)).2
  have hl := g.ref.low
  have hw := g.win.radius
  linarith only [h,q,show 0 < g.ref.lower*(g.win.r/2)^2 by positivity]

/-- Convexity holds on the full working interval, including its edges. -/
theorem curvature (hτ : 0 < τ) (hT : τ < Plane.T w x₀)
    (narrow : 160*Plane.T w x₀ *δ ≤ τ) (tight : τ ≤ g.shapeTol)
    (y : Plane) (t : ℝ) (ht : t ∈ Icc (baseTime w x₀ τ) (c.H y))
    (a : ℝ) (ha : a ∈ Icc (-g.win.r) g.win.r) :
    g.win.m/2 ≤ c.P m 3 t y a ∧ c.P m 3 t y a ≤ g.win.M+g.win.m/2 := by
  have hw := (c.window hτ hT narrow y t ht).trans_lt
    ((le_min_iff.mp tight).1.trans_lt (half_lt_self g.win.radius))
  have within := Icc_subset_Icc (neg_le_neg g.win.small.le) g.win.small.le ha
  have budget := (g.win.admissible _ c.graph.hn c.graph.htol).2.2
  have close := abs_le.mp ((c.second_error m hτ hT narrow y t ht a within).trans budget)
  have bnd := g.win.convex _ hw a (abs_le.mpr ha)
  exact ⟨by linarith only [close.1,bnd.1],by linarith only [close.2,bnd.2]⟩

/-- The rate bound is expressed in physical time. -/
theorem compression (hτ : 0 < τ) (hT : τ < Plane.T w x₀)
    (narrow : 160*Plane.T w x₀ *δ ≤ τ) (small : b.ξ J i ≤ 1)
    (y : Plane) (t : ℝ) (ht : t ∈ Ioo (baseTime w x₀ τ) (c.H y))
    (a : ℝ) (ha : a ∈ Icc (-g.ref.r) g.ref.r) :
    DifferentiableAt ℝ (fun s => c.P m 1 s y a) t ∧
      g.ref.c/2 ≤ -deriv (fun s => c.P m 1 s y a) t ∧
      -deriv (fun s => c.P m 1 s y a) t ≤ 4*g.ref.c := by
  have hc := g.ref.positive
  obtain ⟨r,hd,err⟩ := c.rate_error m hτ hT narrow y t ht a ha
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.deriv]
  have band := g.ref.band a ((abs_le.mpr ha).trans_lt (by linarith [g.ref.width]))
  have low := (initial_margin (i := i) hτ hT narrow y).1
  have high : 1+i.d y ≤ 3/2 := by
    have sm : δ ≤ 1/100 := by apply le_of_mul_le_mul_left _ (hτ.trans hT); linarith
    have d : |i.d y| ≤ 10*δ := (modes_bounds i.slope i.z y).1.trans (by linarith [i.radius])
    linarith [(abs_le.mp d).2]
  have pos : 0 < 1+i.d y := by linarith only [low]
  have close := abs_le.mp (err.trans
    (mul_le_mul_of_nonneg_right small (show 0 ≤ g.ref.c/100 by positivity)))
  constructor
  · apply le_of_mul_le_mul_left _ pos
    linarith only [hc,close.2,band.1,mul_le_mul_of_nonneg_right high hc.le]
  · apply le_of_mul_le_mul_left _ pos
    linarith only [hc,close.1,band.2,mul_le_mul_of_nonneg_right low hc.le]

end Cut

/-- One shape estimate for the whole family of clocks. The radius is
fixed by the background, independently of the data and of the choice of
solution in each cut. -/
def mkGeometry (hτ : 0 < τ) (hT : τ < Plane.T w x₀)
    (narrow : 160*Plane.T w x₀ *δ ≤ τ) (tight : τ ≤ g.shapeTol)
    (small : ∀ i : Parameter δ, b.ξ J i ≤ min τ 1)
    (c : ∀ i : Parameter δ, Cut b J i) (m : ∀ i, (c i).graph.Graph)
    (G : FullAtlas.Cuts (Parameter δ) 2 E)
    (radius : G.R = g.win.r) (base : G.b = baseTime w x₀ τ)
    (top : G.H = (fun i => (c i).H))
    (pos : G.P = (fun i => (c i).P (m i))) : G.Geometry where
  r := g.win.r/2
  k := g.win.m/2
  K := g.win.M+g.win.m/2
  a := g.ref.c/2
  B := 4*g.ref.c
  rad := half_pos g.win.radius
  inner := by rw [radius]; exact half_lt_self g.win.radius
  convex := half_pos g.win.lower
  slow := half_pos g.ref.positive
  fast := mul_pos (by norm_num) g.ref.positive
  ends := by
    intro i y t ht
    have ht' : t ∈ Icc (baseTime w x₀ τ) ((c i).H y) := by rw [base,top] at ht; exact ht
    have within (a) (ha : a ∈ Icc (-(g.win.r/2)) (g.win.r/2)) : a ∈ Ioo (-G.R) G.R := by
      rw [radius]
      exact ⟨(neg_lt_neg (half_lt_self g.win.radius)).trans_le ha.1,
        ha.2.trans_lt (half_lt_self g.win.radius)⟩
    have sep (a) (ha : |a| = g.win.r/2) : G.P i 1 t y 0 < G.P i 1 t y a := by
      have in_ref : a ∈ Icc (-g.ref.r) g.ref.r := abs_le.mp
        (ha.le.trans ((half_lt_self g.win.radius).trans g.win.small).le)
      rw [pos]
      exact ((c i).center_spacing (m i) hτ hT narrow tight (small i) y t ht').trans_le
        ((c i).annulus (m i) hτ hT narrow tight (small i) y t ht' a in_ref ha.ge)
    refine edge_signs (p := G.P i 1 t y) (q := G.P i 2 t y) (s := G.P i 3 t y)
      (half_pos g.win.radius)
      (fun a ha => G.pjet i 1 (by decide) y t ht a (within a ha))
      (fun a ha => G.pjet i 2 (by decide) y t ht a (within a ha)) ?_
      (sep _ (by rw [abs_neg,abs_of_pos (half_pos g.win.radius)]))
      (sep _ (abs_of_pos (half_pos g.win.radius)))
    intro a ha
    have in_win := Ioo_subset_Icc_self (within a ha)
    rw [radius] at in_win
    rw [pos]
    exact (half_pos g.win.lower).trans_le
      ((c i).curvature (m i) hτ hT narrow tight y t ht' a in_win).1
  bend := by
    intro i y t ht a ha
    rw [base,top] at ht
    rw [pos]
    have sub := (half_lt_self g.win.radius).le
    exact (c i).curvature (m i) hτ hT narrow tight y t ht a
      (Icc_subset_Icc (neg_le_neg sub) sub ha)
  compress := by
    intro i y t ht a ha
    rw [base,top] at ht
    rw [pos]
    have sub := ((half_lt_self g.win.radius).trans g.win.small).le
    exact (c i).compression (m i) hτ hT narrow (le_min_iff.mp (small i)).2 y t ht a
      (Icc_subset_Icc (neg_le_neg sub) sub ha)

#print axioms Cut.annulus
#print axioms Cut.curvature
#print axioms mkGeometry

end
end Cusp.FullClock
