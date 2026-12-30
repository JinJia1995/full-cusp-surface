import MHDFourCusp.TiltedColumnBalance
import MHDFourCusp.TiltedInverseArray

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureRows
open Filter Topology

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem hasFDerivAt_translate_add (d x : X) :
    HasFDerivAt (fun z : X => z+d) (ContinuousLinearMap.id ℝ X) x :=
  (hasFDerivAt_id x).add_const d

theorem D_translate_add (d v x : X) (f : X → Y)
    (hf : DifferentiableAt ℝ f (x+d)) :
    D v (fun z => f (z+d)) x = D v f (x+d) := by
  have h := hf.hasFDerivAt.comp x (hasFDerivAt_translate_add d x)
  change fderiv ℝ (f ∘ fun z => z+d) x v = fderiv ℝ f (x+d) v
  rw [h.fderiv]
  rfl

/-- Pull exactly the chosen auxiliary word back through the inverse,
keeping the native chart and entrance time separate. -/
theorem entrance_clock_germ (t : X →L[ℝ] ℝ) (v d : X)
    (g : X → ℝ) (L : X → Y) (x : X) (ht : t v = 1)
    (hg : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t v g z) = g z) :
    (fun z => L (clockChange t v (fun u => (g u)⁻¹) (z-d))) ∘
      (fun z => clockChange t v g z + d) =ᶠ[𝓝 x] L := by
  exact hg.mono fun z hz => by
    simp only [Function.comp_apply, add_sub_cancel_right]
    rw [clock_inverse_at t v g z ht hz.1 hz.2]

/-- Recover the spatial and time slots of the same native field from the
entrance-relative pulled field. Only the lapse is inverted. -/
theorem entrance_clock_native_gradient (t : X →L[ℝ] ℝ) (s b i d : X)
    (g : X → ℝ) (x : X) (H L : X → Y)
    (ht : t s = 1) (hb : t b = 0) (hi : t i = 0)
    (hg : DifferentiableAt ℝ g x) (hg0 : D s g x = 0) (hgb : D b g x = 0)
    (hn : g x ≠ 0) (hH : DifferentiableAt ℝ H (clockChange t s g x+d))
    (hL : H ∘ (fun z => clockChange t s g z+d) =ᶠ[𝓝 x] L) :
    D s H (clockChange t s g x+d) = (g x)⁻¹ • D s L x ∧
      D b H (clockChange t s g x+d) = D b L x ∧
      D i H (clockChange t s g x+d) =
        D i L x - (t x * D i g x / g x) • D s L x := by
  let p := clockChange t s g x
  have htD := (hasFDerivAt_translate_add d p).differentiableAt
  have hD : DifferentiableAt ℝ (fun z => H (z+d)) p := hH.comp p htD
  have out := clock_native_gradient t s b i g x (fun z => H (z+d)) L
    ht hb hi hg hg0 hgb hn hD hL
  exact ⟨(D_translate_add d s p H hH).symm.trans out.1,
    (D_translate_add d b p H hH).symm.trans out.2.1,
    (D_translate_add d i p H hH).symm.trans out.2.2⟩

end MHDFourCusp.MHD.PressureRows

namespace MHDFourCusp.MHD.PressureWord
open Cusp Filter Topology
open PressureRows (D Axis dy clockChange D_translate_add hasFDerivAt_translate_add)
open Divergence (dt)

theorem actual_entrance_clock_divergence
    (t : Point →L[ℝ] ℝ) (b d : Point) (g : Point → ℝ) (x : Point)
    (Ft Fb : Point → ℝ) (Fy : Axis → Point → ℝ)
    (ht : t dt = 1) (hb : t b = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : ContDiffAt ℝ 2 g x) (h0 : ∀ᶠ z in 𝓝 x, D dt g z = 0)
    (hgb : D b g x = 0)
    (hFt : DifferentiableAt ℝ Ft (clockChange t dt g x+d))
    (hFb : DifferentiableAt ℝ Fb (clockChange t dt g x+d))
    (hFy : ∀ i : Axis, DifferentiableAt ℝ (Fy i) (clockChange t dt g x+d)) :
    D dt (fun z => Ft (clockChange t dt g z+d) -
      ∑ i, (t z * D (dy i) g z) * Fy i (clockChange t dt g z+d)) x +
    D b (fun z => g z * Fb (clockChange t dt g z+d)) x +
    (∑ i : Axis, D (dy i) (fun z => g z * Fy i (clockChange t dt g z+d)) x) =
      g x * (D dt Ft (clockChange t dt g x+d) + D b Fb (clockChange t dt g x+d) +
        ∑ i, D (dy i) (Fy i) (clockChange t dt g x+d)) := by
  let p := clockChange t dt g x
  have htrans := (hasFDerivAt_translate_add d p).differentiableAt
  have hf (F : Point → ℝ) (hF : DifferentiableAt ℝ F (p+d)) :
      DifferentiableAt ℝ (fun z => F (z+d)) p := hF.comp p htrans
  have hd := actual_clock_divergence t b g x
    (fun z => Ft (z+d)) (fun z => Fb (z+d)) (fun i z => Fy i (z+d))
    ht hb hy hg h0 hgb (hf Ft hFt) (hf Fb hFb) (fun i => hf (Fy i) (hFy i))
  have hyD : (fun i : Axis => D (dy i) (fun z => Fy i (z+d)) p) =
      (fun i : Axis => D (dy i) (Fy i) (p+d)) :=
    funext fun i => D_translate_add d (dy i) p (Fy i) (hFy i)
  refine hd.trans ?_
  exact congrArg (g x * ·) (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (D_translate_add d dt p Ft hFt) (D_translate_add d b p Fb hFb))
    (congrArg (fun f : Axis → ℝ => ∑ i, f i) hyD))

/-- The uncommuted physical compatibility relations are identities of
the chart and state. They are used only before the tilted word. -/
theorem native_spatial_compatibility (q : PressureRows.Chart) (z : Point)
    (h : q.Valid z) :
    (∀ i : Axis, D PressureRows.db (q.K i) z = D (dy i) q.J z) ∧
    (∀ i j : Axis, D (dy i) (q.K j) z = D (dy j) (q.K i) z) ∧
    (∀ i j : Axis, D (dy i) (q.W j) z = D (dy j) (q.W i) z) :=
  ⟨fun i => PressureRows.HasD.commute h.graph PressureRows.db (dy i),
    fun i j => PressureRows.HasD.commute h.graph (dy i) (dy j),
    fun i j => PressureRows.HasD.commute h.state_smooth (dy i) (dy j)⟩

end MHDFourCusp.MHD.PressureWord
