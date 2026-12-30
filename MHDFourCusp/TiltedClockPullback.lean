import MHDFourCusp.TiltedMixedDerivative
import MHDFourCusp.TiltedValueFrechet

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureRows

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def clockChange (t : E →L[ℝ] ℝ) (s : E) (g : E → ℝ) (x : E) : E :=
  x + (t x * (g x - 1)) • s

theorem clockChange_D (t : E →L[ℝ] ℝ) (s : E) (g : E → ℝ)
    (x i : E) (hg : DifferentiableAt ℝ g x) :
    HasD x i (clockChange t s g)
      (i + (t i * (g x - 1) + t x * D i g x) • s) := by
  have ht : HasD x i t (t i) := ⟨t.differentiableAt, by rw [D,t.fderiv]⟩
  have hid : HasD x i (fun z : E => z) i :=
    ⟨differentiableAt_id, by simp [D]⟩
  have hv := hid.add ((ht.smul ((HasD.eval hg i).sub (HasD.const x i 1))).smul
    (HasD.const x i s))
  apply hv.change
  simp only [sub_zero,smul_eq_mul,smul_zero,add_zero]

theorem clockChange_time (t : E →L[ℝ] ℝ) (s : E) (g : E → ℝ)
    (x : E) (hg : DifferentiableAt ℝ g x) (ht : t s = 1) (h0 : D s g x = 0) :
    HasD x s (clockChange t s g) (g x • s) := by
  apply (clockChange_D t s g x s hg).change
  rw [ht,h0,mul_zero,add_zero,one_mul,sub_smul,one_smul]
  abel

theorem clockChange_side (t : E →L[ℝ] ℝ) (s : E) (g : E → ℝ)
    (x i : E) (hg : DifferentiableAt ℝ g x) (ht : t i = 0) :
    HasD x i (clockChange t s g) (i + (t x * D i g x) • s) := by
  apply (clockChange_D t s g x i hg).change
  rw [ht,zero_mul,zero_add]

theorem clockChange_value_germs
    (t : E →L[ℝ] ℝ) (s i : E) (g : E → ℝ) (x : E) (P W R : E → F)
    (ht : t s = 1) (hi : t i = 0)
    (hg : ∀ᶠ z in nhds x, DifferentiableAt ℝ g z ∧ D s g z = 0)
    (hP : ∀ᶠ z in nhds x,
      DifferentiableAt ℝ P (clockChange t s g z) ∧
      D s P (clockChange t s g z) = R (clockChange t s g z) ∧
      D i P (clockChange t s g z) = W (clockChange t s g z)) :
    Filter.EventuallyEq (nhds x) (D s (P ∘ clockChange t s g))
      (fun z => g z • R (clockChange t s g z)) ∧
    Filter.EventuallyEq (nhds x) (D i (P ∘ clockChange t s g))
      (fun z => W (clockChange t s g z) +
        (t z * D i g z) • R (clockChange t s g z)) := by
  have center := hg.and hP
  constructor
  · exact center.mono fun z ⟨⟨hd,h0⟩,hp,hs,_⟩ => by
      have hv := (HasD.eval hp (g z • s)).comp (z := z) (a := s)
        (f := clockChange t s g) (clockChange_time t s g z hd ht h0)
      have hx : D (g z • s) P (clockChange t s g z) = g z • D s P (clockChange t s g z) := by
        simp only [D,map_smul]
      exact hv.value.trans (hx.trans (congrArg (g z • ·) hs))
  · exact center.mono fun z ⟨⟨hd,_⟩,hp,hs,hw⟩ => by
      have hv := (HasD.eval hp (i + (t z * D i g z) • s)).comp (z := z) (a := i)
        (f := clockChange t s g) (clockChange_side t s g z i hd hi)
      have hx : D (i + (t z * D i g z) • s) P (clockChange t s g z) =
          D i P (clockChange t s g z) + (t z * D i g z) • D s P (clockChange t s g z) := by
        simp only [D,map_add,map_smul]
      exact hv.value.trans (hx.trans (by rw [hs,hw]))

end MHDFourCusp.MHD.PressureRows

namespace MHDFourCusp.MHD.PressureWord
open Cusp Filter Topology
open PressureRows (Chart D Axis dy HasD clockChange)
open Divergence (dt)

def nativeValue (q : Chart) (x : Point) : State × ℝ := (q.U x,q.Φ x)
def nativeSide (q : Chart) (i : Axis) (x : Point) : State × ℝ := (q.W i x,q.K i x)
def nativeRhs (q : Chart) := ValueRate.rhs (symbols q.e) ∘ state q

theorem nativeValue_germ {q : Chart} {x : Point} (v : q.Valid x) (i : Axis) :
    ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ (nativeValue q) z ∧
      D dt (nativeValue q) z = nativeRhs q z ∧
      D (dy i) (nativeValue q) z = nativeSide q i z := by
  filter_upwards [v.germ,v.state_smooth.eventually (by simp),v.graph.eventually (by simp)]
    with z hz hU hΦ
  have hUD := hU.differentiableAt (by decide)
  have hΦD := hΦ.differentiableAt (by decide)
  have hpair (a : Point) : HasD z a (nativeValue q) (D a q.U z,D a q.Φ z) :=
    (HasD.eval hUD a).prod (HasD.eval hΦD a)
  refine ⟨(hpair dt).diff,(hpair dt).value.trans ?_,(hpair (dy i)).value⟩
  rw [nativeRhs,Function.comp_apply,value_rhs_frame]
  exact Prod.ext (hz.values.2.trans (by rw [neg_smul]; abel)) hz.values.1

theorem actual_clock_value_germs (q : Chart) (t : Point →L[ℝ] ℝ)
    (g : Point → ℝ) (x : Point) (i : Axis) (ht : t dt = 1) (hi : t (dy i) = 0)
    (hc : ContinuousAt (clockChange t dt g) x)
    (v : q.Valid (clockChange t dt g x))
    (hg : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ g z ∧ D dt g z = 0) :
    D dt (nativeValue q ∘ clockChange t dt g) =ᶠ[𝓝 x]
      (fun z => g z • nativeRhs q (clockChange t dt g z)) ∧
    D (dy i) (nativeValue q ∘ clockChange t dt g) =ᶠ[𝓝 x]
      (fun z => nativeSide q i (clockChange t dt g z) +
        (t z * D (dy i) g z) • nativeRhs q (clockChange t dt g z)) :=
  PressureRows.clockChange_value_germs t dt (dy i) g x
    (nativeValue q) (nativeSide q i) (nativeRhs q) ht hi hg
    (hc.eventually (nativeValue_germ v i))


/-- For the exact clock a_i=t D_i g, the time derivative of the tilt
equals the side derivative of the lapse. -/
theorem actual_clock_slope_D (t : Point →L[ℝ] ℝ) (g : Point → ℝ)
    (x : Point) (i : Axis) (ht : t dt = 1) (hg : ContDiffAt ℝ 2 g x)
    (h0 : ∀ᶠ z in 𝓝 x, D dt g z = 0) :
    HasD x dt (fun z => t z * D (dy i) g z) (D (dy i) g x) := by
  have ht' : HasD x dt t 1 := ⟨t.differentiableAt, by rw [D,t.fderiv,ht]⟩
  have hz := (HasD.mixed hg (dy i) dt).fixed 0 h0
  have hv := (HasD.mixed hg dt (dy i)).change ((HasD.commute hg dt (dy i)).trans hz)
  simpa only [smul_eq_mul,one_mul,mul_zero,add_zero] using ht'.smul hv

theorem actual_clock_mixed (q : Chart) (t : Point →L[ℝ] ℝ) (g : Point → ℝ)
    (x : Point) (i : Axis) (ht : t dt = 1) (hi : t (dy i) = 0)
    (hc : ContinuousAt (clockChange t dt g) x)
    (v : q.Valid (clockChange t dt g x))
    (hg : ContDiffAt ℝ 2 g x)
    (h0 : ∀ᶠ z in 𝓝 x, D dt g z = 0)
    (hP : ContDiffAt ℝ 2 (nativeValue q ∘ clockChange t dt g) x)
    (hW : DifferentiableAt ℝ (nativeSide q i ∘ clockChange t dt g) x)
    (hR : DifferentiableAt ℝ (nativeRhs q ∘ clockChange t dt g) x) :
    D dt (nativeSide q i ∘ clockChange t dt g) x =
      g x • D (dy i) (nativeRhs q ∘ clockChange t dt g) x -
        (t x * D (dy i) g x) • D dt (nativeRhs q ∘ clockChange t dt g) x := by
  have hgg : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ g z ∧ D dt g z = 0 :=
    ((hg.eventually (by simp)).mono fun _ h => h.differentiableAt (by decide)).and h0
  obtain ⟨h₁,h₂⟩ := actual_clock_value_germs q t g x i ht hi hc v hgg
  exact PressureRows.fixed_clock_mixed hP hW hR
    (HasD.eval (hg.differentiableAt (by decide)) (dy i))
    (actual_clock_slope_D t g x i ht hg h0) h₁ h₂
end MHDFourCusp.MHD.PressureWord
