import MHDFourCusp.TiltedRestart27PhysicalAxes
import MHDFourCusp.TiltedRestart27PoleRate

/-!
# The physical matrix pole at a moving pressure minimum

All columns are evaluated at one event of the original physical
solution. In each transverse column the regular part is multiplied
by vanishing time, while the longitudinal contribution survives.
-/
set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology FullBoundary
open FullCover (Angles)
open FullSine (X et ea)
open PressureEnergy (Point Space)
open PressureRows (Chart label D db)
open PressureWord (Q)
open PressureWord.Top.Joint.Fiber (Budget CenteredPencil Source atLabel coreWidth coreWidth_pos)
open PressureWord.Top.Joint.Fiber.Roof (attach closedStrip openStrip)
open PressureWord.Top.Joint.Collar (fixedEigen)
open scoped ContDiff

open FullAtlas (event)
open Divergence (dt)
open PressureRows (dy Eigen)
open PressureWord.Top.Joint.Fiber (pressureArgs)
open PressureWord.Top.Joint.Fiber.Roof (angle_in place inset_eq open_sub_closed open_slab)
open PressureWord.Top.Joint.Fiber.Lifted (axes row point point_deriv)
open PressureWord.Sobolev (poleMatrix pole graphSpeed)
open GraphVector.FixedWall (atLabel_angle)

variable {δ r : ℝ} {T : Angles → ℝ} {Φ : X → ℝ} {F : X → Q} {G : X → X →L[ℝ] Q}
    {q : Chart} {sol : Point → State}

theorem residue_from_columns {τ : ℝ} {A : ℝ → Point →L[ℝ] State}
    {f : ℝ → Q} {g : ℝ → X →L[ℝ] Q} {w : Q} {H : X →L[ℝ] Q}
    (lf : Tendsto f (𝓝[<] τ) (𝓝 w)) (lg : Tendsto g (𝓝[<] τ) (𝓝 H))
    (sr : ContinuousAt (row q.e) w)
    (zero : w.2.1.1 = 0) (fall : 0 < -(H et).2.1.1)
    (vector : (H ea).1 = q.e.vector (pressureArgs w))
    (rate : Tendsto (fun t => (f t).2.1.1/(τ-t)) (𝓝[<] τ) (𝓝 (-(H et).2.1.1)))
    (chain : ∀ᶠ t in 𝓝[<] τ, ∀ p, (g t p).1 = A t (axes (p.1,p.2.1,row q.e (f t) p))) :
    Tendsto (fun t => (τ-t) • A t) (𝓝[<] τ) (𝓝 (poleMatrix q w (H et))) := by
  have cols := chain.mono fun t ht => resolve_columns (q := q) ht
  have clock : Tendsto (fun t => τ-t) (𝓝[<] τ) (𝓝 0) := by
    simpa only [sub_self] using
      (show Tendsto id (𝓝[<] τ) (𝓝 τ) from nhdsWithin_le_nhds).const_sub τ
  have vb := (lg.eval_const ea).fst_nhds
  rw [vector] at vb
  have normal : Tendsto (fun t => (τ-t) • A t db) (𝓝[<] τ) (𝓝 (pole q w (H et))) := by
    refine ((rate.inv₀ fall.ne').smul vb).congr' ?_
    filter_upwards [cols,rate.eventually (lt_mem_nhds fall)] with t ht pos
    have nz : (f t).2.1.1 ≠ 0 := left_ne_zero_of_mul
      (show (f t).2.1.1*(τ-t)⁻¹ ≠ 0 by rw [← div_eq_mul_inv]; exact pos.ne')
    rw [ht.1,smul_smul,inv_div,div_mul_cancel₀ _ nz]
  rw [← PressureWord.Sobolev.poleMatrix_eq]
  refine PressureWord.Sobolev.limit_columns ?_ normal ?_
  · have speed : Tendsto (fun t => graphSpeed q (f t)) (𝓝[<] τ)
        (𝓝 (q.e.speed (w.1,w.2.1.2))) := by
      have vel := (sr.tendsto.comp lf).eval_const et
      rw [row_time,graphSpeed,zero,zero_mul,sub_zero] at vel
      exact vel.congr' (Eventually.of_forall fun _ => row_time _ _)
    have vel := (clock.smul (lg.eval_const et).fst_nhds).sub (speed.smul normal)
    rw [zero_smul,zero_sub,← neg_smul] at vel
    refine vel.congr' ?_
    filter_upwards [cols] with t ht
    change _ = (τ-t) • A t dt
    rw [ht.2.1,smul_sub,smul_comm (τ-t) (graphSpeed _ _)]
  intro j
  let p := angle_in (Pi.single j 1)
  have tilt := tendsto_pi_nhds.mp lf.snd_nhds.fst_nhds.snd_nhds j
  have vel := (clock.smul (lg.eval_const p).fst_nhds).sub (tilt.smul normal)
  rw [zero_smul,zero_sub,← neg_smul] at vel
  refine vel.congr' ?_
  filter_upwards [cols] with t ht
  change _ = (τ-t) • A t (dy j)
  rw [ht.2.2,smul_sub,smul_comm (τ-t) ((f t).2.1.2 j)]

theorem moving_pole
    {m xc : ℝ → ℝ} {z : Angles} {a : ℝ}
    (hr : 0 < r) (hδ : 0 < δ)
    (st : ContDiff ℝ 10 T) (sx : ContDiffOn ℝ 10 Φ (closedStrip (-r) r δ))
    (sf : ContDiffOn ℝ 10 F (closedStrip (-r) r δ))
    (sg : ContinuousOn G (closedStrip (-r) r δ))
    (read : ∀ x ∈ openStrip (-r) r δ, (F x).1 = sol (cartesianImage T Φ x) ∧
      DifferentiableAt ℝ sol (cartesianImage T Φ x))
    (axis : ∀ y ∈ closedStrip (-r) r δ, ∀ p,
      fderivWithin ℝ Φ (closedStrip (-r) r δ) y p = row q.e (F y) (shiftRate T y.2.1 p) ∧
      fderivWithin ℝ F (closedStrip (-r) r δ) y p = G y (shiftRate T y.2.1 p))
    (ha : a ∈ Tube.Labels (r/2)) (lim : Tendsto m (𝓝[<] (T z)) (𝓝 a))
    (stay : ∀ t ∈ Ioo (T z-δ) (T z),
      m t ∈ Tube.Labels (r/2) ∧ xc t = Φ (t-T z,z,m t)) :
    let w := F (0,z,a)
    let H := G (0,z,a)
    ContinuousAt (row q.e) w → w.2.1.1 = 0 → 0 < -(H et).2.1.1 →
    (H ea).1 = q.e.vector (pressureArgs w) →
    Tendsto (fun t => (F (t-T z,z,m t)).2.1.1/(T z-t)) (𝓝[<] (T z))
        (𝓝 (-(H et).2.1.1)) →
    Tendsto (fun t => (T z-t) • fderiv ℝ sol (event t (xc t) z)) (𝓝[<] (T z))
        (𝓝 (poleMatrix q w (H et))) := by
  intro w H sr zero fall vector rate
  have path := review_left (z := z) hr hδ ha lim (fun t ht => (stay t ht).1)
  have top : ((0,z,a) : X) ∈ closedStrip (-r) r δ :=
    ⟨⟨neg_lt_zero.mpr hδ,le_rfl⟩,half_radius hr ha⟩
  let y := fun t => ((t-T z,z,m t) : X)
  have fl : Tendsto (fun t => F (y t)) (𝓝[<] (T z)) (𝓝 w) :=
    (sf.continuousOn _ top).tendsto.comp path
  have gl : Tendsto (fun t => G (y t)) (𝓝[<] (T z)) (𝓝 H) := (sg _ top).tendsto.comp path
  refine residue_from_columns (q := q) (A := fun t => fderiv ℝ sol (event t (xc t) z))
    fl gl sr zero fall vector rate ?_
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self (T z) hδ)] with t ht
  obtain ⟨inside,location⟩ := stay t ht
  have mem : y t ∈ openStrip (-r) r δ :=
    ⟨⟨by change -δ < t-T z; linarith only [ht.1],sub_neg.mpr ht.2⟩,half_radius hr inside⟩
  have eq : cartesianImage T Φ (y t) = event t (xc t) z := by
    change event (T z+(t-T z)) (Φ (t-T z,z,m t)) z = _
    rw [location,add_comm (T z),sub_add_cancel]
  rw [← eq]
  exact column_chain (q := q) (G := G) (st.of_le (by decide)) sx sf
    (fun v hv => (read v hv).1) mem (read _ mem).2 (axis _ (open_sub_closed _ _ _ mem))

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end

#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.residue_from_columns
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.moving_pole
