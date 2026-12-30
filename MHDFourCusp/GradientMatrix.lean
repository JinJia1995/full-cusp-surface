import MHDFourCusp.MovingMinimum

/-!
# The exact space-time differential along any moving pressure minimum

The time component is computed in the original incoming chart. One
term stays bounded and the other is minus the characteristic speed
times the physical longitudinal derivative. This identifies the
limit as a continuous linear map on all four space-time directions.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Linearized MHD.Pressure Regional Set Filter Topology
open scoped ContDiff

variable {ε η D r R ρ L H s : ℝ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : Field} {i : Family} {d : Development (planeProblem ε)}
  {w : Reference ε η R U τ a x i} {m : ℝ → ℝ} {q : Point}

def coefficient (i : Family) (u : State) := (-(genuine i u)⁻¹) • column i u

def matrix (i : Family) (u : State) : Space 2 →L[ℝ] State :=
  (Cartesian.longitudinal 2 - eigenvalue i u • time 2).smulRight (coefficient i u)

theorem matrix_action (i : Family) (u : State) (v : Space 2) :
    matrix i u v = (v (some 0) - eigenvalue i u * v none) • coefficient i u := rfl

theorem matrix_nonzero (i : Family) {u : State} (hu : u ∈ oblique) :
    matrix i u ≠ 0 := by
  intro h
  have he := DFunLike.congr_fun h (e (some 0))
  simp only [matrix_action,e,Pi.single_eq_same,Pi.single_eq_of_ne (show
    (none : Index 2) ≠ some 0 by decide),mul_zero,sub_zero,one_smul,ContinuousLinearMap.zero_apply] at he
  have hc := congrArg (coord p) he
  change coord p ((-(genuine i u)⁻¹) • column i u) = coord p 0 at hc
  rw [map_smul,map_zero,smul_eq_mul,coord_apply,column_p] at hc
  exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (genuine_ne _ hu)))
    (mul_pos gamma_pos (show 0 < u p from hu.1)).ne' hc

theorem numerator_center (w : Reference ε η R U τ a x i) :
    w.N (τ i,0) = (w.μ (τ i,a i))⁻¹ •
      (w.ch.main (τ i,a i) • column i (w.ch.state (τ i,a i))) := by
  have hv : (τ i,a i) ∈ closed ((timingData i).time ε-η) (τ i) (a i) :=
    ⟨right_mem_Ioc.mpr w.ch.start,middle _⟩
  rw [Window.N,w.at_zero,w.ch.state_split w.domain hv,w.hit.zero,zero_smul,add_zero]

theorem coefficient_formula (h : Realized ε η D r R C T U τ a x d i w) :
    (-(w.ch.position 1 1 (τ i,a i) / w.μ (τ i,a i)))⁻¹ • w.N (τ i,0) =
      coefficient i (w.ch.state (τ i,a i)) := by
  have hμ : 0 < w.μ (τ i,a i) := lt_trans (by norm_num) w.μ_middle.1
  have hn := h.nonzero
  have he := genuine_ne i (w.domain (show (τ i,a i) ∈ closed _ _ _ from
    ⟨right_mem_Ioc.mpr w.ch.start,middle _⟩))
  rw [h.rate,numerator_center,smul_smul,smul_smul,coefficient]
  congr 1
  rw [inv_neg,inv_div,div_eq_mul_inv,mul_inv]
  field_simp
  ring

theorem longitudinal_limit (h : Realized ε η D r R C T U τ a x d i w)
    (hd : Greatest d) (g : PhysicalTube ε η R ρ L H U τ a x d i w) (hm : Center w ρ m) (y : Y 2) :
    Tendsto (fun s => (τ i-s) • gradient d s (w.Φ (s,m s)) y) (𝓝[<] (τ i))
      (𝓝 (coefficient i (w.ch.state (τ i,a i)))) := by
  have hu := (w.N_smooth.continuousOn _ w.center).tendsto.comp (g.center_path hm)
  have hlim := ((g.minimum_rate hm).inv₀ (neg_ne_zero.mpr w.compression.2.ne)).smul hu
  rw [coefficient_formula h] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT w.ch.start] with s hs
  have hq := in_window (Ioo_subset_Ioc_self hs) g.size.2 (hm _ (Ioo_subset_Ioc_self hs)).1
  rw [Function.comp_apply,← gradient_eq h.ready hd w hq hs.2 y,smul_smul,inv_div,
    div_mul_cancel₀ _ (w.J_pos hq hs.2).ne']

theorem time_identity (h : Ready ε η D r C T U τ a x) (hd : Greatest d)
    (w : Reference ε η R U τ a x i)
    (hq : q ∈ outgoing (Ioc ((timingData i).time ε-η) (τ i)) R) (ht : q.1 < τ i) (y : Y 2) :
    fderiv ℝ d.sol (event q.1 (w.Φ q) y) (e none) =
      w.ch.dz (w.H q) (1,0) - eigenvalue i (w.Z q) • gradient d q.1 (w.Φ q) y := by
  have hq' := w.earlier hq ht
  have hp : PlaneFlow.Below T (planeProj (event q.1 (w.Φ q) y)) := by
    rw [planeProj_event,(w.physical hq ht).1]
    exact (h.attained_in (half_sub hq')).below
  have h₀ : 0 < time 2 (event q.1 (w.Φ q) y) := by
    rw [time_event]
    exact (show (0:ℝ) < 73 by norm_num).trans_le ((h.formation.late i).trans hq.1.1.le)
  have ha := w.ch.ray _ hq'
  have hx := (Interaction.graph_derivatives ha.diff (w.ch.live _ hq').diff).1
  rw [ha.flow.self_of_nhds] at hx
  rw [gradient,h.formation.regular.fderiv_eq h.formation.safe d hd hp h₀,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,planeProj_event,planeProj_time,
    planeProj_long,w.ch.in_past hq',pulled,hx,(w.physical hq ht).2,(w.physical hq ht).1]
  exact (add_sub_cancel_right _ _).symm

theorem time_limit (h : Realized ε η D r R C T U τ a x d i w)
    (hd : Greatest d) (g : PhysicalTube ε η R ρ L H U τ a x d i w) (hm : Center w ρ m) (y : Y 2) :
    Tendsto (fun s => (τ i-s) • fderiv ℝ d.sol (event s (w.Φ (s,m s)) y) (e none)) (𝓝[<] (τ i))
      (𝓝 ((-eigenvalue i (w.ch.state (τ i,a i))) • coefficient i (w.ch.state (τ i,a i)))) := by
  have hu := ((w.ch.dz_smooth.comp w.smooth_H w.maps).clm_apply
    (contDiffOn_const (c := ((1,0) : Point)))).continuousOn
  have hv := (hu _ w.center).tendsto.comp (g.center_path hm)
  have ht : Tendsto (fun s => s) (𝓝[<] (τ i)) (𝓝 (τ i)) := nhdsWithin_le_nhds
  have hb := (ht.const_sub (τ i)).smul hv
  have hz := w.domain (show (τ i,a i) ∈ closed _ _ _ from ⟨right_mem_Ioc.mpr w.ch.start,middle _⟩)
  have he := (eigenvalue_smooth i hz).continuousAt.tendsto.comp (g.center_state hm)
  have hf := hb.sub (he.smul (longitudinal_limit h hd g hm y))
  rw [sub_self,zero_smul,zero_sub,← neg_smul] at hf
  refine hf.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT w.ch.start] with s hs
  have hq := in_window (Ioo_subset_Ioc_self hs) g.size.2 (hm _ (Ioo_subset_Ioc_self hs)).1
  rw [time_identity h.ready hd w hq hs.2 y,smul_sub,smul_comm (τ i-s) (eigenvalue i _)]
  rfl



/-- On the physical plane region the transverse columns vanish. -/
theorem differential (h : Ready ε η D r C T U τ a x) (hd : Greatest d)
    (w : Reference ε η R U τ a x i)
    (hq : q ∈ outgoing (Ioc ((timingData i).time ε-η) (τ i)) R) (ht : q.1 < τ i) (y : Y 2)
    (δ : ℝ) :
    let z := event q.1 (w.Φ q) y
    δ • fderiv ℝ d.sol z =
      (time 2).smulRight (δ • fderiv ℝ d.sol z (e none)) +
      (Cartesian.longitudinal 2).smulRight (δ • gradient d q.1 (w.Φ q) y) := by
  intro z
  have hp : PlaneFlow.Below T (planeProj z) := by
    rw [show z = _ from rfl,planeProj_event,(w.physical hq ht).1]
    exact (h.attained_in (half_sub (w.earlier hq ht))).below
  have h₀ : 0 < time 2 z := by
    rw [show z = _ from rfl,time_event]
    exact (show (0:ℝ) < 73 by norm_num).trans_le ((h.formation.late i).trans hq.1.1.le)
  have hh := h.formation.regular.fderiv_eq h.formation.safe d hd hp h₀
  unfold gradient
  change δ • fderiv ℝ d.sol z =
      (time 2).smulRight (δ • fderiv ℝ d.sol z (e none)) +
      (Cartesian.longitudinal 2).smulRight (δ • fderiv ℝ d.sol z (e (some 0)))
  rw [hh]
  apply ContinuousLinearMap.ext
  intro v
  have he : planeProj v = time 2 v • ((1,0) : Point) +
      Cartesian.longitudinal 2 v • ((0,1) : Point) := by
    ext <;> simp [planeProj]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply,planeProj_time,
    planeProj_long,he,map_add,map_smul,smul_add]
  rw [smul_comm δ (time 2 v),smul_comm δ (Cartesian.longitudinal 2 v)]

theorem full_matrix (h : Realized ε η D r R C T U τ a x d i w)
    (hd : Greatest d) (g : PhysicalTube ε η R ρ L H U τ a x d i w)
    (hm : Center w ρ m) (y : Y 2) :
    Tendsto (fun s => (τ i-s) • fderiv ℝ d.sol (event s (w.Φ (s,m s)) y)) (𝓝[<] (τ i))
      (𝓝 (matrix i (w.ch.state (τ i,a i)))) := by
  let F := ContinuousLinearMap.smulRightL ℝ (Space 2) State
  have h₁ := (F (time 2)).continuous.continuousAt.tendsto.comp (time_limit h hd g hm y)
  have h₂ := (F (Cartesian.longitudinal 2)).continuous.continuousAt.tendsto.comp
    (longitudinal_limit h hd g hm y)
  let u := w.ch.state (τ i,a i)
  have he : F (time 2) ((-eigenvalue i u) • coefficient i u) +
      F (Cartesian.longitudinal 2) (coefficient i u) = matrix i u := by
    apply ContinuousLinearMap.ext
    intro v
    change time 2 v • ((-eigenvalue i u) • coefficient i u) +
      Cartesian.longitudinal 2 v • coefficient i u =
        (Cartesian.longitudinal 2 v - eigenvalue i u*time 2 v) • coefficient i u
    rw [smul_smul,← add_smul,mul_neg,mul_comm (time 2 v),neg_add_eq_sub]
  have hv := h₁.add h₂
  rw [he] at hv
  refine hv.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT w.ch.start] with s hs
  have hq := in_window (Ioo_subset_Ioc_self hs) g.size.2 (hm _ (Ioo_subset_Ioc_self hs)).1
  exact (differential h.ready hd w hq hs.2 y _).symm

end MHDFourCusp.Terminal
end
