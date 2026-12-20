import LowZFlux
import TransportFlux

/-!
# The lower order balance at a common point

Time and label in a multiplier jet are absolute coordinates. The
coordinate curves use displacement from the point instead. Translating
the two Z fluxes puts all the derivatives at zero. Only the Y fluxes
are differentiated in the transverse directions.
-/

namespace Cusp.LowTest.Jet

open Coercive LocalEnergy Column
noncomputable section

variable {K V ι : Type*} [TopologicalSpace K] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Fintype ι] {f : Family K V} (j : Jet f) (ν : ℝ)

/-- The time component is the tested density. The normal component
includes the M term with no J factor. -/
def lowFlux (c : Coeff ι V) (u : Data ι V) (b : Dir ι → Curve ι V)
    (S : Dir ι → ℝ → Form V) : Dir ι → ℝ → ℝ
  | .t => fun r => j.zTime ν (j.zLines c u b) (r + j.t) + TransportFlux.flux b S .t r
  | .a => fun r => j.zFlux ν (j.zLines c u b) (r + j.a) + TransportFlux.flux b S .a r
  | .y i => TransportFlux.flux b S (.y i)

/-- The two compression coefficients are kept outside this expression.
The signed transverse derivative of Z is retained here in both equations. -/
def lowSources (c : Coeff ι V) (u : Data ι V) (e : Errors ι V)
    (δ : Dir ι → Change ι V) (b : Dir ι → Curve ι V) (S : Dir ι → ℝ → Form V) :=
  -(2 * c.J * (∑ i, j.test ν j.t j.a (c.Z u) (c.D i (deriv (b (.y i)).Z 0)))) +
    2 * c.J * j.test ν j.t j.a (c.Z u) (c.Q₀ e u δ) +
    2 * j.test ν j.t j.a (c.Z u) (c.M (c.Q e u δ)) +
    TransportFlux.error c u S +
    TransportFlux.paired c u (f.A j.k) (TransportFlux.source c u e δ b)

variable {x : Dir ι → Data ι V} {e : Errors ι V}

/-- On the time line, Z is exactly the original state curve. -/
theorem lowFlux_time (c : Coeff ι V) (u : Data ι V) (b : Dir ι → Curve ι V)
    (S : Dir ι → ℝ → Form V) {δ : Dir ι → Change ι V}
    (hb : ∀ d, (b d).Realizes c u (x d) (δ d)) (r : ℝ) :
    j.lowFlux ν c u b S .t r =
      j.J (r + j.t) j.a * j.test ν (r + j.t) j.a ((b .t).Z r) ((b .t).Z r) +
        TransportFlux.flux b S .t r := by
  have h₀ : (b .a).Z 0 = c.Z u := by rw [Curve.Z, (hb .a).coeff, (hb .a).data]
  simp only [lowFlux, zTime, zLines, add_sub_cancel_right, sub_self, h₀]

theorem lowDensity (c : Coeff ι V) (u : Data ι V) (b : Dir ι → Curve ι V)
    (S : Dir ι → ℝ → Form V) {δ : Dir ι → Change ι V}
    (hb : ∀ d, (b d).Realizes c u (x d) (δ d)) (hJ : j.J j.t j.a = c.J)
    (hs : TransportFlux.Frame c b (f.A j.k) S) :
    j.lowFlux ν c u b S .t 0 = c.J * (j.test ν j.t j.a (c.Z u) (c.Z u) +
      TransportFlux.square c u (f.A j.k)) := by
  have h₀ : (b .t).Z 0 = c.Z u := by rw [Curve.Z, (hb .t).coeff, (hb .t).data]
  rw [j.lowFlux_time ν c u b S hb, zero_add, hJ, h₀, TransportFlux.density hb hs, mul_add]

theorem low_shift {g h : ℝ → ℝ} {s : ℝ} (hg : DifferentiableAt ℝ g s)
    (hh : DifferentiableAt ℝ h 0) :
    HasDerivAt (fun r => g (r + s) + h r) (deriv (fun r => g r + h (r - s)) s) 0 := by
  rw [TransportFlux.add_shifted hg hh]
  have hd := hg.hasDerivAt.comp_of_eq (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).add_const s)
    (zero_add s).symm
  rw [mul_one] at hd
  exact hd.add hh.hasDerivAt

set_option maxHeartbeats 800000 in
/-- The signed local identity for a full lower order column. The
coefficient of the Z quadratic form is the actual production derivative
of the multiplier jet. The Y coefficient is the scalar divergence. -/
theorem lowCurves {c : Coeff ι V} (h : Raw c x e) (hR : c.M c.R = 0)
    (hRi : ∀ i, c.M (c.Ri i) = c.C i c.R)
    (u : Data ι V) (δ : Dir ι → Change ι V) (b : Dir ι → Curve ι V)
    (S : Dir ι → ℝ → Form V) (hb : ∀ d, (b d).Realizes c u (x d) (δ d))
    (hJ : j.J j.t j.a = c.J) (hσ : j.σ j.t j.a = c.σ) (hM : f.M j.k = c.M)
    (hv : c.ℓ c.V = 0) (hw : ∀ i l, c.ℓ ((x (.y i)).w l) = 0)
    (hs : TransportFlux.Frame c b (f.A j.k) S) :
    (∀ d, DifferentiableAt ℝ (j.lowFlux ν c u b S d) 0) ∧
    ColumnFlux.divergence (j.lowFlux ν c u b S) =
      j.production ν (c.Z u) (c.Z u) + TransportFlux.dy b * TransportFlux.square c u (f.A j.k) +
        j.lowSources ν c u e δ b S := by
  obtain ⟨ht, ha, hz⟩ := j.zCurves ν h hR hRi u δ b hb hJ hσ hM
  have dt := low_shift ht (TransportFlux.flux_diff hb hs .t)
  have da := low_shift ha (TransportFlux.flux_diff hb hs .a)
  constructor
  · intro d
    cases d with
    | t => exact dt.differentiableAt
    | a => exact da.differentiableAt
    | y i => exact TransportFlux.flux_diff hb hs (.y i)
  · simp only [ColumnFlux.divergence, lowFlux, dt.deriv, da.deriv]
    rw [TransportFlux.combine h hv hw hb hs ht ha hz, lowSources]
    abel

end
end Cusp.LowTest.Jet
