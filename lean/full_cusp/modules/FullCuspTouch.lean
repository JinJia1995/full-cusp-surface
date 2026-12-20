import FullCuspSelect
import FullCuspShape

/-!
# The terminal zero and the untilted comparison

The first contact obtained on a periodic cell supplies a contact relative
to any chosen center. At zero slope and zero curvature the same estimates
are proportional to the norm of the original perturbation.
-/

namespace Cusp.FullClock
open Set Cartesian Filter FullCover FullCurrent FullAtlas.Cuts FullBoundary SimpleWave
open scoped Real Topology
noncomputable section

variable {δ : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ}
  {g : Setup A D B Ω f w x₀ ℓ} {N : ℕ} {center radius τ : ℝ}
  {b : FrameData g N center radius τ} {J : Init E} {i : Parameter δ}

open FullMixed FullAtlas

theorem Cut.terminal (c : Cut b J i) (m : c.graph.Graph)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (narrow : 160*Plane.T w x₀*δ ≤ τ)
    (tight : τ ≤ g.shapeTol) (small : b.ξ J i ≤ min τ 1) (y : Plane) :
    ∃ z : Plane, (∀ j, |z j| ≤ π) ∧
    ∃ a ∈ Ioo (-g.win.r) g.win.r, c.P m 1 (c.H (y+z)) (y+z) a = 0 := by
  obtain ⟨v,hv⟩ := m.terminal_contact
  let a := v.val 0
  let u := fun j : Fin 2 => v.val j.succ
  have live : c.S ∈ Icc (Plane.T w x₀-τ) c.S := ⟨c.graph.hts.le,le_rfl⟩
  have root := (m.spacing live v).2.2.trans hv
  have cellEq := liftJet_cell m (α := [some 0]) (by decide) live v
  obtain ⟨z,hz,eq⟩ := centered (fun q => liftJet m [some 0] (c.S,q,a))
    (liftJet_periodic m [some 0] c.S a) y u
  have t := hτ.trans hT
  have bound : δ ≤ 1/12 := by
    apply le_of_mul_le_mul_left _ t
    linarith
  have hc : c.coord (c.H (y+z)) (y+z) a = (c.S,y+z,a) := by
    have ht : c.H (y+z)/(1+i.d (y+z)) = c.S := mul_div_cancel_right₀ _
      (i.positive bound _).ne'
    exact (c.coord_eq _ _ _ (ht ▸ live : c.H (y+z)/(1+i.d (y+z)) ∈
      Icc (Plane.T w x₀-τ) c.S)).trans (by rw [ht])
  have zero : c.P m 1 (c.H (y+z)) (y+z) a = 0 := by
    change (liftJet m [some 0] (c.coord _ _ _)).2 = _
    rw [hc]
    exact (congrArg Prod.snd (eq.trans cellEq)).trans root
  refine ⟨z,hz,a,?_,zero⟩
  have hl := g.ref.low
  have hr := g.win.radius
  have base : c.H (y+z) ∈ Icc (baseTime w x₀ τ) (c.H (y+z)) :=
    ⟨by linarith [(c.frame_time hτ hT narrow (y+z)).1],le_rfl⟩
  apply abs_lt.mp
  by_contra! out
  have ha : a ∈ Icc (-g.ref.r) g.ref.r := ⟨v.prop.1 0,v.prop.2 0⟩
  have cmp := c.annulus m hτ hT narrow tight small (y+z) _ base a ha (by linarith)
  rw [zero] at cmp
  exact (not_le.mpr (show 0 < g.ref.lower*(g.win.r/2)^2/2 by positivity)) cmp

variable [FiniteDimensional ℝ E]

theorem Cut.flat_spacing (hδ : 0 < δ) (c : Cut b J (flat hδ)) (m : c.graph.Graph)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (narrow : 160*Plane.T w x₀*δ ≤ τ)
    (orig : WeakPerturbation N per center radius J) (y : Plane) :
    |c.P m 1 c.S y 0 - deriv (w ∘ g.ref.ξ) 0*(c.S-Plane.T w x₀)| ≤
      b.C*g.ref.c * size N center radius J := by
  have top : c.S ∈ Icc (baseTime w x₀ τ) (c.H y) := by
    have h := (c.frame_time hτ hT narrow y).1
    rw [flat_height hδ c y] at *
    exact ⟨by linarith,le_rfl⟩
  have hw := g.ref.width
  have h := c.spacing_error m hτ hT narrow y c.S top 0 ⟨by linarith,hw.le⟩
  simp only [flat_d,add_zero,div_one] at h
  have q := g.ref.quadratic 0 (by rw [abs_zero];linarith)
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero] at q
  have equal : deriv g.ref.ξ 0 + c.S * deriv (w ∘ g.ref.ξ) 0 =
      deriv (w ∘ g.ref.ξ) 0*(c.S-Plane.T w x₀) := by linarith [q.1,q.2]
  rw [equal] at h
  have rate := mul_le_mul_of_nonneg_right (b.flat_bound orig hδ) g.ref.positive.le
  linarith only [h,rate]

def baseline (hδ : 0 < δ) (c : ∀ i : Parameter δ, Cut b J i)
    (m : ∀ i, (c i).graph.Graph)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (narrow : 160*Plane.T w x₀*δ ≤ τ)
    (orig : WeakPerturbation N per center radius J)
    {k : Cuts (Parameter δ) 2 E} (G : Geometry k)
    (top : k.H = fun i => (c i).H) (pos : k.P = fun i => (c i).P (m i)) :
    PlaneControl G where
  base := flat hδ
  Tf := (c (flat hδ)).S
  Tstar := Plane.T w x₀
  speed := deriv (w ∘ g.ref.ξ) 0
  ε := size N center radius J
  C := b.C*g.ref.c
  D := b.C
  size := Real.sqrt_nonneg _
  coefficient := mul_nonneg b.pos.le g.ref.positive.le
  shift := b.pos.le
  flat := by rw [top]; exact flat_height hδ _
  prediction := initial_time_error hδ _ orig
  spacing := by rw [pos]; exact Cut.flat_spacing hδ _ _ hτ hT narrow orig

end
end Cusp.FullClock
