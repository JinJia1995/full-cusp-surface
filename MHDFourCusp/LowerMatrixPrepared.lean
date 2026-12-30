import MHDFourCusp.LowerMatrixPlan

/-!
# Changing the multiplier on a regular pressure strip

No variable in the solution or in the pressure coordinates depends
on the multiplier. In particular the minimum spacing and its rate
stay unchanged. We verify all the multiplier hypotheses again for
the new primitive.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.LowerMatrix
open Cusp Filter Topology Set
open PressureRows (Chart Eigen)
open PressureEnergy (Fields partialD Graph line along_line CoefficientBounds)
open PressureEnergy.Solution (graph)
open LocalEnergy (Form sliceDeriv)


variable {q : Chart} {x : Point} {cut : ℝ → ℝ} {ν L : ℝ}


open PressureEnergy (Box)
open PressureEnergy.Solution (Bounds)
open Top (Tube)

variable {G H κ Λ ν₀ Δ ε c η S δ j₀ T : ℝ} {b : Box} {u : State}
    {r R D c₀ : ℝ} {ω : ℝ → ℝ}

structure Prepared (b : Box) (q : Chart) (cut : ℝ → ℝ) (ν G L H c Λ j₀ T : ℝ) : Prop where
  threshold : b.On (fun x => Threshold G L H c j₀ T ((graph q cut ν).fields.m x)
    ((graph q cut ν).fields.m' x) (q.J x))
  extra : b.On (fun x => Λ ≤ c * (graph q cut ν).fields.m' x ∨ j₀ ≤ q.J x)
  tiny : b.On (fun x => |(graph q cut ν).fields.m x| ≤ 1/2)
  monotone : b.On (fun x => 0 ≤ (graph q cut ν).fields.m' x)

theorem swap_tube (h : Tube b q cut u r R D c₀) (f : Profile ω δ) :
    Tube b q ω u r R D c₀ :=
  ⟨⟨h.smooth,fun _ _ _ _ => f.smooth.contDiffAt,h.solution,h.coordinate⟩,
    h.rate,h.close,h.bounded,h.derivative,h.upper,h.falls,h.narrow⟩

theorem swap_bounds (a : Bounds b q cut ν δ c S) {n l : ℝ}
    (hn : 0 ≤ n) (hs : n*l ≤ 1/48) (f : Profile ω l) :
    Bounds b q ω n l c S := by
  refine ⟨hn,hs,a.positive,a.speed,a.slope,fun _ _ _ _ => f.bound _,
    fun _ _ _ _ => f.lower _,?_⟩
  intro t ht z hz
  have h := a.compression t ht z hz
  exact ⟨h.sign,h.side,h.gradient,h.normal,h.transverse⟩

def Exterior (b : Box) (q : Chart) (l j₀ : ℝ) :=
  b.On (fun x => l < |x (some 0)| → j₀ ≤ q.J x)

theorem Plan.prepare (p : Plan G L H κ Λ ν₀ Δ)
    (h : Tube b q cut u r R D c₀) (a : Bounds b q cut ν δ c S)
    (hL : 1 ≤ L) (hH : 1 ≤ H) (he : 0 < ε) (hu : ε ≤ 1)
    (hc : κ*ε ≤ c) (hη : 0 < η) (hj : Exterior b q (Δ*ε^2) (η*ε^4)) :
    ∃ ω, Profile ω (Δ*ε^2) ∧ Tube b q ω u r R D c₀ ∧
      Bounds b q ω (ν₀/ε) (Δ*ε^2) c S ∧
      Prepared b q ω (ν₀/ε) G L H c Λ (η*ε^4) (ν₀/ε) := by
  obtain ⟨v,hv⟩ := profile (mul_pos p.width (pow_pos he 2))
  have hn := (div_pos p.strength he).le
  refine ⟨v,hv,swap_tube h hv,swap_bounds a hn (p.scale_small he hu) hv,?_⟩
  exact ⟨fun t ht z hz => (p.threshold he hL hH hc hv hη (hj t ht z hz)).1,
    fun t ht z hz => (p.threshold he hL hH hc hv hη (hj t ht z hz)).2,
    fun _ _ _ _ => p.tiny_m he hu hv _,
    fun _ _ _ _ => mul_nonneg hn (hv.lower _)⟩

end MHDFourCusp.MHD.PressureWord.LowerMatrix
end
