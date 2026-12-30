import MHDFourCusp.TiltedRawRateSmooth

/-! Express the inputs of the ordinary pressure frame in words of the
same pulled field. Commute the native spatial derivatives before
changing clocks, so the mixed normal words need no derivative of a
tilt coefficient. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter
open PressureRows (D HasD Axis db dy Chart)
open Divergence (dt)
open scoped ContDiff Topology

def rawClockSlope (t : Point →L[ℝ] ℝ) (g : Point → ℝ) (x : Point) (i : Axis) : ℝ :=
  t x * D (dy i) g x / g x

private abbrev dRaw {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : Point) (f : Point → V) (x : Point) : V := D a f x

private theorem pulled_normal_germ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point) (H : Point → V)
    (hb : t db = 0) (hg : ContDiffAt ℝ 2 g x)
    (hgb : ∀ᶠ y in 𝓝 x, D db g y = 0)
    (hH : ContDiffAt ℝ 2 H (affineClock t d₀ g x)) :
    (fun y => dRaw db H (affineClock t d₀ g y)) =ᶠ[𝓝 x]
      (fun y => dRaw db (H ∘ affineClock t d₀ g) y) := by
  let F := affineClock t d₀ g
  have hgD := hg.eventually (by simp)
  have hf (y : Point) (hy : DifferentiableAt ℝ g y) (hzero : D db g y = 0) :
      HasD y db F db := by
    simpa only [F,affineClock,hzero,mul_zero,zero_smul,add_zero] using
      (PressureRows.clockChange_side t dt g y db hy hb).add (HasD.const y db d₀)
  have hF : ContinuousAt F x := (hf x (hg.differentiableAt (by decide)) hgb.self_of_nhds).diff.continuousAt
  have hH' := hF.tendsto.eventually (hH.eventually (by simp))
  filter_upwards [hgD,hgb,hH'] with y hyd hy hh
  have he := (HasD.eval (hh.differentiableAt (by decide)) db).comp
    (hf y (hyd.differentiableAt (by decide)) hy)
  exact he.value.symm

/-- Native b-derivatives are the same pulled b-derivatives. For a
mixed native b-y word, only the y derivative is converted. -/
theorem native_raw_words_on_clock {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point) (H : Point → V)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : ContDiffAt ℝ 2 g x) (h0 : D dt g x = 0)
    (hgb : ∀ᶠ y in 𝓝 x, D db g y = 0) (hn : g x ≠ 0)
    (hH : ContDiffAt ℝ 2 H (affineClock t d₀ g x)) :
    let F := affineClock t d₀ g
    let p := F x
    let f := H ∘ F
    dRaw db H p = dRaw db f x ∧ dRaw db (dRaw db H) p = dRaw db (dRaw db f) x ∧
    (∀ i : Axis, dRaw (dy i) H p = dRaw (dy i) f x - rawClockSlope t g x i • dRaw dt f x) ∧
    ∀ i : Axis, dRaw db (dRaw (dy i) H) p =
      dRaw (dy i) (dRaw db f) x - rawClockSlope t g x i • dRaw dt (dRaw db f) x := by
  let F := affineClock t d₀ g
  have hB := pulled_normal_germ t d₀ g x H hb hg hgb hH
  have hH₁ := hH.differentiableAt (by decide)
  have hH₂ := (HasD.mixed hH db db).diff
  have hgd := hg.differentiableAt (by decide : (1 : WithTop ℕ∞) ≤ 2)
  have hg₀ := hgb.self_of_nhds
  have hfirst (i : Axis) := PressureRows.entrance_clock_native_gradient
    t dt db (dy i) d₀ g x H (H ∘ F) ht hb (hy i) hgd h0 hg₀ hn hH₁ EventuallyEq.rfl
  have hsecond (i : Axis) := PressureRows.entrance_clock_native_gradient
    t dt db (dy i) d₀ g x (D db H) (D db (H ∘ F)) ht hb (hy i)
    hgd h0 hg₀ hn hH₂ hB
  exact ⟨(hfirst 0).2.1,(hsecond 0).2.1,fun i => (hfirst i).2.2,
    fun i => (HasD.commute hH db (dy i)).trans (hsecond i).2.2⟩

def pulledRawRateInput (q : Chart) (ε : ℝ)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point) : RawRateInput :=
  let F := affineClock t d₀ g
  let U := q.U ∘ F
  let X := q.Φ ∘ F
  let k := rawClockSlope t g x
  (ε,
    ((U x,fun i => D (dy i) X x-k i*D dt X x),D db X x,
      fun i => D (dy i) U x-k i • D dt U x),
    ((D db U x,fun i => D (dy i) (D db X) x-k i*D dt (D db X) x),D db (D db X) x,
      fun i => D (dy i) (D db U) x-k i • D dt (D db U) x),
    D db (D db U) x)

theorem raw_rate_input_on_clock (q : Chart) (ε : ℝ)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : ContDiffAt ℝ 2 g x) (h0 : D dt g x = 0)
    (hgb : ∀ᶠ y in 𝓝 x, D db g y = 0) (hn : g x ≠ 0)
    (h : q.Valid (affineClock t d₀ g x)) :
    rawRateInput q ε (affineClock t d₀ g x) = pulledRawRateInput q ε t d₀ g x := by
  obtain ⟨u,u₂,uy,uby⟩ := native_raw_words_on_clock t d₀ g x q.U ht hb hy hg h0 hgb hn h.state_smooth
  obtain ⟨v,v₂,vy,vby⟩ := native_raw_words_on_clock t d₀ g x q.Φ ht hb hy hg h0 hgb hn h.graph
  unfold rawRateInput pulledRawRateInput Chart.args Chart.J Chart.K Chart.W
  dsimp only [dRaw] at u u₂ uy uby v v₂ vy vby ⊢
  simp only [u,u₂,uy,uby,v,v₂,vy,vby,smul_eq_mul]
  rfl

end MHDFourCusp.MHD.PressureWord.Top
#print axioms MHDFourCusp.MHD.PressureWord.Top.raw_rate_input_on_clock
