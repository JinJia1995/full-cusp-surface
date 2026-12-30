import MHDFourCusp.TiltedRowSplit
import MHDFourCusp.TiltedCurlSigns

/-!
# The normal curl in the remaining lower row

The spacing and the two slopes are fixed projections of one packed
word. Project after differentiating that word so that only the native
packed derivative, already used in the row equation, is required.
The time hit in the normal curl falls on the spacing alone.
-/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2300000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureRows (Chart D Axis dy db clockChange)
open Divergence (dt)
open PressureEnergy (Graph Col)
open Recovery.Product
open scoped ContDiff

private theorem slot_step {z : Point → Q} {x : Point} (hz : ContDiffAt ℝ ∞ z x)
    (π : Q →L[ℝ] ℝ) (α : Word) (j : Index) :
    π (step j (jet α z) x) = step j (jet α (π ∘ z)) x := by
  have hp : ContDiffAt ℝ ∞ (π ∘ z) x := (contDiffAt_const (c := π)).clm_apply hz
  rw [← commute hz, ← commute hp, ← jet_cons, ← jet_cons]
  exact (jet_linear hz π _).symm

/-- The actual normal curl is a scalar clock commutator. There is no
need to estimate a transverse residual or any derivative of order N+1. -/
theorem entrance_normal_curl_eq (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) (α : Word) (i : Axis)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hg : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ g z ∧ D dt g z = 0 ∧
      D db g z = 0 ∧ g z ≠ 0)
    (hv : ∀ᶠ z in 𝓝 x, q.Valid (affineClock t d₀ g z))
    (hi : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (hl : ContDiffAt ℝ ∞ (entranceClockSlope t g i) x)
    (hz : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hd : DifferentiableAt ℝ (nativeAffineWord t d₀ g α (state q)) (affineClock t d₀ g x)) :
    let F := affineClock t d₀ g
    let W := entranceWordColumn q t d₀ g α
    normalCurl (Graph.diff W (F x)) i =
      -lowerClock (entranceClockSlope t g i) α (step none (q.J ∘ F)) x := by
  intro F W
  let H := nativeAffineWord t d₀ g α (state q)
  let j := (ContinuousLinearMap.fst ℝ ℝ PressureRows.Slopes).comp (Frame.G (Fin 2) State)
  let k := ((ContinuousLinearMap.proj i : PressureRows.Slopes →L[ℝ] ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ PressureRows.Slopes)).comp (Frame.G (Fin 2) State)
  have hj : ContDiffAt ℝ ∞ (q.J ∘ F) x := (contDiffAt_const (c := j)).clm_apply hz
  have hk : ContDiffAt ℝ ∞ (q.K i ∘ F) x := (contDiffAt_const (c := k)).clm_apply hz
  have hφ := (affine_clock_native_curl_germs q t d₀ g x ht hb hy hg hv).1 i
  obtain ⟨hg₁,hg₂,hg₃,_⟩ := hg.self_of_nhds
  obtain ⟨_,hn,hs⟩ := native_affine_word_steps t d₀ g α x (state q) i
    ht hb (hy i) hg₁ hg₂ hg₃ hi hd
  have hX (e : PressureEnergy.Dir) :
      Graph.diff W (F x) e = StripNorm.column (gradient H (F x) (index e)) :=
    column_diff hd e
  rw [normalCurl, hX, hX]
  change k (D db H (F x)) - j (D (dy i) H (F x)) = _
  rw [hn, hs]
  unfold dividedClockStep
  rw [map_sub, map_smul, slot_step hz k, slot_step hz j, slot_step hz j]
  exact divided_normal_curl _ _ _ _ _ α hl hj hk hφ

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
