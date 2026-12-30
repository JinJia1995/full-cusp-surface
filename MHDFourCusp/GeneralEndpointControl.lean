import MHDFourCusp.GeneralRoof
import MHDFourCusp.GeneralEndpointAt

/-!
# Uniform endpoint controls for compact families

The scalar constants in the short-time contact argument depend only
on the interval, finitely many continuous functions of the parameters,
and nonvanishing denominators. This file controls these dependencies
before selecting the actual roof or the four physical time windows.
-/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7800
namespace MHDFourCusp.MHD.General.Endpoint
open Set Filter Topology Localization
open scoped ContDiff
noncomputable section

variable {P : Type*} [TopologicalSpace P] [CompactSpace P]
  {d : P → Profile} {S : Set ℝ} {η L K D δ r C : ℝ}

theorem derivative_controls (hS : IsCompact S) (hv : Convex ℝ S)
    (hm : ∀ p, (d p).a₀ ∈ S) (hP : LabelJets (fun p => (d p).P))
    (hB : LabelJets (fun p => (d p).B)) (hQ : LabelJets (fun p => (d p).Q)) :
    ∀ᶠ K : ℝ in atTop, ∀ p, (d p).DerivativeControl S K := by
  filter_upwards [eventually_gt_atTop (0:ℝ),hP.uniform hS hv,hP.slope.uniform hS hv,
    hP.slope.slope.uniform hS hv,hB.slope.uniform hS hv,hQ.slope.uniform hS hv,
    hQ.uniform hS hv,hB.slope.slope.uniform hS hv,hQ.slope.slope.uniform hS hv]
    with K hK p₀ p₁ p₂ b₁ q₁ q₀ b₂ q₂ p
  exact ⟨hv,hm p,hK,p₀ p,p₁ p,p₂ p,b₁ p,q₁ p,q₀ p,(b₂ p).size,(q₂ p).size⟩

theorem curvature_cont (hP : LabelJets (fun p => (d p).P))
    (ha : Continuous fun p => (d p).a₀) (ht : Continuous fun p => (d p).τ) :
    Continuous fun p => (d p).curvature :=
  ht.mul (hP.slope.slope.joint.comp (continuous_id.prodMk ha))

theorem narrow (hK : 0 < K) (ht : Continuous fun p => (d p).τ)
    (hk : Continuous fun p => (d p).k) (hκ : Continuous fun p => (d p).curvature) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ p r, r ≤ s → (d p).Narrow K r := by
  have h₁ := uniform_lt (f := fun z : ℝ × P => K*z.1)
    (continuous_const.mul continuous_fst) ((hk.div_const 4).comp continuous_snd)
    (fun p => by simpa using div_pos (d p).k_pos (by norm_num : (0:ℝ)<4))
  have h₂ := uniform_lt (f := fun z : ℝ × P => (d z.2).τ*K*z.1)
    (((ht.comp continuous_snd).mul continuous_const).mul continuous_fst)
    ((hκ.div_const 4).comp continuous_snd)
    (fun p => by simpa using div_pos (d p).curvature_pos (by norm_num : (0:ℝ)<4))
  filter_upwards [h₁,h₂] with s ha hb p r hr
  exact ⟨(mul_le_mul_of_nonneg_left hr hK.le).trans (ha p).le,
    (mul_le_mul_of_nonneg_left hr (mul_pos (d p).minimum.time_pos hK).le).trans (hb p).le⟩

theorem lower_cont (ht : Continuous fun p => (d p).τ) (hσ : Continuous fun p => (d p).σ)
    (η L D δ : ℝ) : Continuous fun p => (d p).lowerCost η L D δ := by
  have h := (hσ.abs.add (continuous_const (y := δ))).mul (continuous_const (y := L))
  exact (continuous_const.add h).add
    ((((h.add continuous_const).add (ht.mul continuous_const)).pow 2).div_const (2*η))

theorem contact_cont (ht : Continuous fun p => (d p).τ) (hc : Continuous fun p => (d p).c)
    (hσ : Continuous fun p => (d p).σ) (hk : Continuous fun p => (d p).k)
    (η L D δ : ℝ) : Continuous fun p => (d p).contactCost η L D δ := by
  have h := lower_cont ht hσ η L D δ
  have hT := h.div hk (fun p => (d p).k_pos.ne')
  have hA := (((continuous_const (y := (2:ℝ))).mul h).div_const (η/2)).sqrt
  have hx : Continuous fun p => (d p).positionCost L D δ :=
    (continuous_const.add (ht.mul continuous_const)).add
      (continuous_const.add ((hσ.abs.add continuous_const).mul continuous_const))
  exact ((hT.add hA).add ((hx.mul (hA.add continuous_const)).add
    (hc.abs.mul hT))).add continuous_const

theorem second_cont (ht : Continuous fun p => (d p).τ) (hσ : Continuous fun p => (d p).σ)
    (K D δ : ℝ) : Continuous fun p => (d p).secondCost K D δ := by
  have h := hσ.abs.add (continuous_const (y := δ))
  exact ((continuous_const.add (h.mul continuous_const)).add continuous_const).add
    ((ht.add h).mul continuous_const)

theorem cost_cont (ht : Continuous fun p => (d p).τ) (hσ : Continuous fun p => (d p).σ)
    (hκ : Continuous fun p => (d p).curvature) {g : P → ℝ} (hgc : Continuous g)
    (hg : ∀ p, g p ≠ 0) (K D δ C : ℝ) :
    Continuous fun p => (d p).endpointCost K D δ (g p) C := by
  have h := hσ.abs.add (continuous_const (y := δ))
  have h₁ : Continuous fun p => (d p).firstCost K D δ C := by
    unfold Profile.firstCost
    fun_prop
  have h₂ := second_cont ht hσ K D δ
  have q := h₁.div hκ fun p => (d p).curvature_pos.ne'
  have a := (continuous_const (y := K*C)).div hgc.abs fun p => abs_ne_zero.mpr (hg p)
  exact (((continuous_const.add q.abs).add
    (h₂.add ((ht.mul continuous_const).mul continuous_const)).abs).add
    continuous_const).add (continuous_const.add a).abs

theorem eventually_bound {f : P → ℝ} (hf : Continuous f) :
    ∀ᶠ B : ℝ in atTop, ∀ p, f p ≤ B := by
  obtain ⟨c,hc⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  filter_upwards [eventually_ge_atTop c] with B h p
  exact (le_abs_self _).trans ((hc p (mem_univ _)).trans h)

end
end MHDFourCusp.MHD.General.Endpoint
#print axioms MHDFourCusp.MHD.General.Endpoint.derivative_controls
#print axioms MHDFourCusp.MHD.General.Endpoint.narrow
#print axioms MHDFourCusp.MHD.General.Endpoint.cost_cont
