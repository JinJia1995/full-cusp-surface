import MHDFourCusp.LowerMatrixUnits

/-!
# Normal matrix estimate with constants fixed before ε

Two state ranges are checked. The original residual coordinates
enter the longitudinal column. Their versions divided by ε enter
the speed shift. Both are tested against the same compact set K
with the same unscaled branch e. No bound on ε⁻¹ times the pressure
row enters the constant.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.LowerMatrix
open Cusp Filter Topology Set
open PressureRows (Chart Eigen)
open PressureEnergy (Fields partialD Graph line along_line CoefficientBounds)
open PressureEnergy.Solution (graph)
open LocalEnergy (Form sliceDeriv)
open scoped ContDiff

variable {q : Chart} {x : Point} {cut : ℝ → ℝ} {ν L : ℝ}


open PressureEnergy (Box)
open PressureEnergy.Solution (Bounds)
open Top (Tube)

variable {K W : Set Q} {e : Eigen} {b : Box} {ε G M H D S κ Λ ν₀ Δ δ c η μ : ℝ}

/-- The numerical inputs for one family. The identity of the
unscaled pressure row is part of the data. -/
structure Constants (e : Eigen) (K : Set Q)
    (D S κ Λ M H G L ν₀ Δ : ℝ) : Prop where
  test : StripNorm.UniformTest (symbols e) Top.form K M H
  cross : Separation e K G
  coeff : UniformFirst e K D S L
  plan : Plan G L H κ Λ ν₀ Δ

theorem constants (s : NormalRows.Region (symbols e) K W) (hu : ∀ z ∈ K, z.1 ∈ Ω)
    (D S Λ : ℝ) (hκ : 0 < κ) :
    ∃ M H G L ν₀ Δ, Constants e K D S κ Λ M H G L ν₀ Δ := by
  obtain ⟨M,H,hg⟩ := StripNorm.uniform_test (S := Top.form) s
    (fun z hz => (Top.form_smooth (hu z hz)).continuousAt.continuousWithinAt)
    (fun z hz => metric_pos (hu z hz)) (fun z _ => metric_comm z.1)
  obtain ⟨G,hG⟩ := separation s
  obtain ⟨L,hL⟩ := uniform_first s hu D S
  obtain ⟨ν₀,Δ,hp⟩ := plan G Λ hL.large hg.metric hκ
  exact ⟨M,H,G,L,ν₀,Δ,hg,hG,hL,hp⟩

def Normalized (b : Box) (q : Chart) (K : Set Q) (D ε : ℝ) :=
  b.On (fun x => state q x ∈ K ∧ normalized ε (state q x) ∈ K ∧
    ∀ j, ‖gradient (normalized ε ∘ state q) x j‖ ≤ D)

def UniformBound (b : Box) (q : Chart) (cut : ℝ → ℝ) (ν c C ε : ℝ) :=
  ∀ (N : ℕ) (α : Word), b.On (fun x => ∀ μ : ℝ, 0 < μ → μ ≤ q.J x →
    |defect (graph q cut ν).fields x (Top.Z q α x)| ≤
      1/4 * (graph q cut ν).damping (field q α) c x +
        C / ε^4 * μ ^ (-(1:ℝ)/2) * Hierarchy.raw q N α x)

namespace Constants
variable (f : Constants e K D S κ Λ M H G L ν₀ Δ)
include f

theorem uniform_bound (h : Strip b q cut) (a : Bounds b q cut ν δ c S)
    (he : q.e = e.scaled ε) (he₀ : 0 < ε) (he₁ : ε ≤ 1)
    (hu : b.On (fun x => q.J x ≤ 1)) (hd : Normalized b q K D ε)
    (hc : κ*ε ≤ c) (hη : 0 < η)
    (p : Prepared b q cut ν G L H c Λ (η*ε^4) (ν₀/ε)) :
    UniformBound b q cut ν c (cost M L η ν₀) ε := by
  have hs : Separation q.e K G := he.symm ▸ f.cross.scale he₀.ne'
  have hg := f.test
  have hi := (mul_pos f.plan.compression he₀).trans_le hc
  intro N α t ht z hz μ hp hm
  obtain ⟨hk,hk',hd'⟩ := hd t ht z hz
  have hx := h.smooth t ht z hz
  have hb : CoefficientBounds (graph q cut ν).fields (PressureEnergy.event t z) L :=
    f.coeff.scale he hx hk' hd' (a.compression t ht z hz).gradient
  have hv := estimate_of_column hx (hu t ht z hz) hs hk hg.metric
    (fun v => (hg.form _ hk v).reverse) hb hi hp hm
    ((p.tiny t ht z hz).trans (by norm_num)) (p.monotone t ht z hz) (p.threshold t ht z hz)
    N α (raw_scaled hx (hu t ht z hz) he he₀.ne' hg hk N α)
  refine hv.trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (cost_scaled he₀ he₁ f.coeff.large hη f.plan.strength.le hg.major)
    (Real.rpow_pos_of_pos hp _).le) (Hierarchy.raw_pos hx N α)

theorem prepare {u : State} {r R D₀ c₀ : ℝ}
    (h : Tube b q cut u r R D₀ c₀) (a : Bounds b q cut ν δ c S)
    (he : q.e = e.scaled ε) (he₀ : 0 < ε) (he₁ : ε ≤ 1)
    (hd : Normalized b q K D ε) (hc : κ*ε ≤ c) (hη : 0 < η)
    (hj : Exterior b q (Δ*ε^2) (η*ε^4)) :
    ∃ v, Profile v (Δ*ε^2) ∧ Tube b q v u r R D₀ c₀ ∧
      Bounds b q v (ν₀/ε) (Δ*ε^2) c S ∧
      Prepared b q v (ν₀/ε) G L H c Λ (η*ε^4) (ν₀/ε) ∧
      UniformBound b q v (ν₀/ε) c (cost M L η ν₀) ε := by
  obtain ⟨v,hv,ht,ha,hp⟩ := f.plan.prepare h a f.coeff.large f.test.metric he₀ he₁ hc hη hj
  exact ⟨v,hv,ht,ha,hp,f.uniform_bound ht.toStrip ha he he₀ he₁ h.upper hd hc hη hp⟩

end Constants

end MHDFourCusp.MHD.PressureWord.LowerMatrix
end
