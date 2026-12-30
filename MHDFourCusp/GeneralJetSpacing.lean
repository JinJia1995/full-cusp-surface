import MHDFourCusp.GeneralJetLinear
import MHDFourCusp.GeneralMixedShort

/-!
# Small label derivatives of the true spacing on the bounded interval

The coarse mixed bounds on J are of order one. The spacing rate
has weight ε including both label derivatives. Integrating this rate
on the original chart gives order ε for J−1, Jₐ and Jₐₐ.
-/

set_option autoImplicit false
set_option maxHeartbeats 420000
noncomputable section
namespace MHDFourCusp.MHD.General
open Filter Topology Set Triple
open PlaneEquations (Point)
open PlaneFlow (Below)
open PlaneRays (Profile X α Background event)
open Interaction (spacing)
open scoped ContDiff

variable {K : Set State} {T : ℝ → ℝ} {U : Profile} {b τ C ε : ℝ}
    {N : ℕ} {z : Point}

theorem spacing_initial (bg : Background T U b K) (hp : ∀ x, 0 < T x) (i : Family) (a : ℝ) :
    lift (0,1) (spacing (X U i)) (0,a) = (1,0,0) := by
  have h₀ (x) := bg.initial i (hp x)
  have hx : ContDiffAt ℝ ∞ (X U i) (0,a) := by
    have ht := ((bg.velocity i).travel (p := (0,a)) ⟨le_rfl,hp a⟩).smooth
    change ContDiffAt ℝ ∞ (X U i) (0,α U i (0,a)) at ht
    rwa [(h₀ a).2.1] at ht
  have hj : ContDiffAt ℝ ∞ (spacing (X U i)) (0,a) := dir_smooth (0,1) hx
  have he : (fun x => spacing (X U i) (0,x)) = fun _ => 1 :=
    funext fun x => (h₀ x).2.2
  rw [lift_trace hj,he]
  simp [Triple.trace,deriv_const']

theorem spacing_jet (bg : Background T U b K) (hp : ∀ x, 0 < T x)
    (hz : Below T z) (i : Family) (hn : 2 ≤ N)
    (hb : ∀ s ∈ Icc 0 z.1, Mixed.Bounds i U (X U i)
      (Bootstrap.q (α U) i (event U i z s)) N 1 C ε) :
    ‖lift (0,1) (spacing (X U i)) (Bootstrap.q (α U) i z) - ((1,0,0) : Triple ℝ)‖ ≤
      C*ε*z.1 := by
  have hs (s) (ht : s ∈ Icc 0 z.1) :
      ∀ᶠ y in 𝓝 (s,α U i z), ContDiffAt ℝ ∞ (spacing (X U i)) y :=
    ((bg.velocity i).on_ray hz ht).2.near.mono fun _ h => dir_smooth (0,1) h.smooth
  rw [← spacing_initial bg hp i (α U i z)]
  refine time_bound hz.1 hs ?_
  intro s ht
  have he : Bootstrap.q (α U) i (event U i z s) = (s,α U i z) :=
    Prod.ext rfl (bg.own_label i hz ht)
  have h := hb s ht
  rw [he] at h
  exact label_le fun k hk => h .spacingTime k 0 (hk.trans hn)

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.spacing_jet
