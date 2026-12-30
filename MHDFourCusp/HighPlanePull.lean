import MHDFourCusp.HighPlaneRows

/-!
# Differentiating after the pressure change of variables

For old coordinates (s,a) and new coordinates (s,b), the derivative
along a direction (u,v) in the new coordinates acts on an old field as

  u ∂ₛ + (v - u σ) μ⁻¹ ∂ₐ.

The coefficients on the right are functions of the old coordinates.
Induction on a word now uses only the regular jets on the old strip.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Dilation
open Cusp Chain Filter Set Topology
open MHD MHD.PlaneEquations MHD.Pressure Regional
open MHD.PressureWord (Index Word jet step jet_cons jet_congr)
open scoped ContDiff
variable {ρ L B : ℝ} {i : Family} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Σ₀" => Sample i ρ L B
local notation "𝓕" => Sample.incoming i ρ L B

def liftOld (c : Σ₀) (f : Point → E) := f ∘ c.w.H ∘ planeProj

theorem tangents (c : Σ₀) {z : Point} (hz : z ∈ outgoing (Ioc c.start (c.τ i)) c.R)
    (ht : z.1 < c.τ i) (a : Point) :
    fderiv ℝ c.w.H z a = a.1 • axis false +
      ((a.2 + (-a.1) * rate false c (c.w.H z)) * (c.w.μ (c.w.H z))⁻¹) • axis true := by
  have hi := Ioc_mem_nhds hz.1.1 ht
  have hh : DifferentiableAt ℝ c.w.H z :=
    (c.w.smooth_H.contDiffAt (prod_mem_nhds hi
      (isOpen_Ioo.mem_nhds hz.2))).differentiableAt (by simp)
  have h₁ : fderiv ℝ c.w.H z (1,0) = (1,-c.w.σ z / c.w.μ (c.w.H z)) := by
    have hd := (hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2)
    exact (hh.hasFDerivAt.comp_hasDerivAt (f := fun t => (t,z.2)) z.1 hd).unique
      ((c.w.derivative_H hz).hasDerivAt hi)
  have h₂ : fderiv ℝ c.w.H z (0,1) = (0,(c.w.μ (c.w.H z))⁻¹) := by
    have hd := (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2)
    exact (hh.hasFDerivAt.comp_hasDerivAt (f := fun b => (z.1,b)) z.2 hd).unique
      ((hasDerivAt_const z.2 z.1).prodMk (c.w.label_inverse hz))
  have ha : a = a.1 • ((1,0):Point) + a.2 • ((0,1):Point) := by ext <;> simp
  conv_lhs => rw [ha]
  rw [map_add,map_smul,map_smul,h₁,h₂,rate_t c hz]
  ext <;> simp [axis,div_eq_mul_inv]
  ring

def act (a : Point) (c : Σ₀) (f : Point → E) (z : Point) :=
  a.1 • directional axis false f z +
    ((a.2 + (-a.1) * rate false c z) * (c.w.μ z)⁻¹) • directional axis true f z

theorem act_jets {n : ℕ} {f : Σ₀ → Point → E}
    (hf : ∀ j, PlaneJets 𝓕 original n (fun c => Chain.directional axis j (f c)))
    (a : Point) : PlaneJets 𝓕 original n (fun c => act a c (f c)) := by
  have k (r : ℝ) : PlaneJets 𝓕 original n (fun _ _ => r) := PlaneJets.const (Uniform.const 𝓕 r)
  have hb := ((k a.2).add ((k (-a.1)).mul (rate_jets n false))).mul (inv_slope_jets n)
  exact ((k a.1).smul (hf false)).add (hb.smul (hf true))

theorem pull_derivative (c : Σ₀) {f : Point → E} (hf : ContDiffAt ℝ ∞ f (original c))
    (j : Index) : step j (liftOld c f) =ᶠ[𝓝 c.p]
      liftOld c (act (planeProj (Cartesian.e j)) c f) := by
  have hp : Tendsto planeProj (𝓝 c.p) (𝓝 c.v) := by
    rw [← c.proj]
    exact planeProj.continuous.continuousAt
  have hc : Tendsto (c.w.H ∘ planeProj) (𝓝 c.p) (𝓝 (original c)) :=
    (c.w.smooth_H.contDiffAt c.inside).continuousAt.tendsto.comp hp
  have ht : ∀ᶠ z in 𝓝 c.v, z.1 < c.τ i :=
    continuousAt_fst.eventually (gt_mem_nhds c.interior_time.2)
  filter_upwards [hp.eventually (eventually_mem_set.mpr c.inside),
    hp.eventually ht,hc.eventually (Cusp.Entry.diff_near hf)] with z hz ht' hf'
  have hh : DifferentiableAt ℝ c.w.H (planeProj z) :=
    (c.w.smooth_H.contDiffAt (prod_mem_nhds (Ioc_mem_nhds hz.1.1 ht')
      (isOpen_Ioo.mem_nhds hz.2))).differentiableAt (by simp)
  unfold step Chain.directional liftOld
  rw [fderiv_comp z hf' (hh.comp z planeProj.differentiableAt),
    fderiv_comp z hh planeProj.differentiableAt,planeProj.fderiv,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    tangents c hz ht',map_add,map_smul,map_smul]
  rfl

theorem lift_bound {n : ℕ} {f : Σ₀ → Point → E} (h : PlaneJets 𝓕 original n f)
    (α : Word) (ha : α.length ≤ n) :
    Uniform 𝓕 (fun c => jet α (liftOld c (f c)) c.p) := by
  induction α generalizing f n with
  | nil =>
    apply h.at_zero.congr
    refine Eventually.of_forall fun c => ?_
    change f c (original c) = f c (c.w.H (planeProj c.p))
    rw [c.proj]
    rfl
  | cons j α ih =>
    cases n with
    | zero => simp at ha
    | succ n =>
      apply (ih (act_jets h.dir (planeProj (Cartesian.e j))) (Nat.le_of_succ_le_succ ha)).congr
      refine Eventually.of_forall fun c => ?_
      dsimp only
      rw [jet_cons]
      exact (jet_congr (pull_derivative c (h.reg c) j).symm α).self_of_nhds

end MHDFourCusp.Terminal.EntranceCell.Dilation
end
