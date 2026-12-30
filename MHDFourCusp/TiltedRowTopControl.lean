import MHDFourCusp.TiltedRowTopData
import MHDFourCusp.TiltedRowClock
import MHDFourCusp.RecoverySolveNormalized

/-!
# Recovering the additional top controls

The projected normal gap survives the change of residual units since
the projector and its kernel are unchanged. Compactness is used in
the normalized variables, including the first derivatives of the
intercept and slope. Derivatives of the clock are taken one order
farther than for the lower source.
-/

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData
open Cusp Filter Topology Set
open PressureRows (Chart Axis Eigen D dy db clockChange)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

variable (d : NativeData)

private theorem scaled_gap {ε : ℝ} (he : ε ≠ 0) {b : SmallFrozen.Coeff}
    (g : Normal.Gap b) : Nonempty (Normal.Gap (SmallFrozen.scaleCoeff ε b)) := by
  refine ⟨⟨?_,g.δ,g.positive,?_,g.small⟩⟩
  · change ε⁻¹ * b.ℓ (ε • b.R) = 1
    rw [map_smul,smul_eq_mul,inv_mul_cancel_left₀ he,g.unit]
  · intro v
    have hz := v.property
    change ε⁻¹ * b.ℓ v.val = 0 at hz
    have hk : v.val ∈ LinearMap.ker b.ℓ.toLinearMap :=
      (mul_eq_zero.mp hz).resolve_left (inv_ne_zero he)
    rw [Recovery.P_scaleCoeff he b]
    exact g.lower ⟨v.val,hk⟩

theorem physical_gap (h : d.Regular) (hg : Nonempty (Normal.Gap d.normalizedCoeff)) :
    Nonempty (Normal.Gap (c d.q d.p)) := by
  have he := SmallDensity.chart_coeff (q := d.q) (x := d.p)
    h.amp.ne' h.units h.normalized.self_of_nhds
  rw [he]
  exact hg.elim (scaled_gap h.amp.ne')

private theorem central_bound (h : d.Regular) (hn : 1 ≤ d.N)
    {C : ℝ} (hc : ‖fderiv ℝ (operator d.e) (d.zN d.x)‖ ≤ C) :
    ‖step none (operator d.e ∘ d.zN) d.x‖ ≤ C*d.U := by
  have hs : ContDiffAt ℝ ∞ d.zN d.x :=
    (LowerMatrix.normalized_smooth d.ε).contDiffAt.comp d.x h.state_smooth
  have he : low [none] = 0 := by
    rw [low,max_eq_left]
    have h' := degree_hi [none]
    simp only [List.length_cons,List.length_nil,Nat.zero_add,Nat.cast_one] at h'
    linarith only [h']
  have hl : ‖step none d.zN d.x‖ ≤ d.U := by
    have h' := h.low_jets [none] hn (by simp only [List.length_cons,List.length_nil]; omega)
    rw [he,Real.rpow_zero,one_mul] at h'
    exact h'
  have hop := (op_smooth h.normalized.self_of_nhds).differentiableAt (by simp)
  change ‖fderiv ℝ (operator d.e ∘ d.zN) d.x (Cartesian.e none)‖ ≤ _
  rw [fderiv_comp d.x hop (hs.differentiableAt (by simp)),ContinuousLinearMap.comp_apply]
  exact ((fderiv ℝ (operator d.e) (d.zN d.x)).le_opNorm (step none d.zN d.x)).trans
    (mul_le_mul hc hl (norm_nonneg _) ((norm_nonneg (fderiv ℝ (operator d.e) (d.zN d.x))).trans hc))

private theorem slope_controls (b : TopBasis)
    (hc : IsCompact b.K) (hr : ∀ z ∈ b.K, (symbols b.e).RegularAt z) :
    ∃ C, 0 ≤ C ∧ ∀ p : InterceptParam, p.1 ∈ b.K → 1/2 ≤ p.2.1 → p.2.1 ≤ b.G →
      (∑ i, |p.2.2 i|) ≤ 1/4 →
      ‖slopeOp b.e p‖ ≤ C ∧ ‖fderiv ℝ (slopeOp b.e) p‖ ≤ C ∧
        ‖fderiv ℝ (interceptOp b.e) p‖ ≤ C := by
  let L : Set InterceptParam :=
    b.K ×ˢ (Icc (1/2:ℝ) b.G ×ˢ Metric.closedBall (0 : Axis → ℝ) (1/4:ℝ))
  have hL : IsCompact L := hc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  have hg (p : InterceptParam) (hp : p ∈ L) : p.2.1 ≠ 0 :=
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hp.2.1.1).ne'
  have hs (p : InterceptParam) (hp : p ∈ L) : ContDiffAt ℝ ∞ (slopeOp b.e) p :=
    slopeOp_smooth b.e p (hr _ hp.1) (hg p hp)
  have hi (p : InterceptParam) (hp : p ∈ L) : ContDiffAt ℝ ∞ (interceptOp b.e) p :=
    interceptOp_smooth b.e p (hr _ hp.1) (hg p hp)
  obtain ⟨C,hC,h⟩ := compact_value hL hs
  obtain ⟨A,ha,hA⟩ := compact_value (f := fderiv ℝ (slopeOp b.e)) hL
    (fun p hp => (hs p hp).fderiv_right (m := ∞) (by simp))
  obtain ⟨B,hb,hB⟩ := compact_value (f := fderiv ℝ (interceptOp b.e)) hL
    (fun p hp => (hi p hp).fderiv_right (m := ∞) (by simp))
  refine ⟨C+A+B,by positivity,?_⟩
  intro p hp hmin hmax ht
  have hball : p.2.2 ∈ Metric.closedBall (0 : Axis → ℝ) (1/4:ℝ) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)).mpr ?_
    intro i
    rw [Real.norm_eq_abs]
    exact (Finset.single_le_sum (f := fun j => |p.2.2 j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans ht
  have hx : p ∈ L := ⟨hp,⟨hmin,hmax⟩,hball⟩
  exact ⟨(h p hx).trans (by linarith only [ha,hb]),
    (hA p hx).trans (by linarith only [hC,hb]),(hB p hx).trans (by linarith only [hC,ha])⟩

theorem top_regular_family (b : TopBasis) {W : Set Q} {X : Set Point}
    (t : Point →L[ℝ] ℝ) (Ξ : ClockProfiles) (reg : NormalRows.Region (symbols b.e) b.K W)
    (hX : IsCompact X) :
    ∃ δ > (0:ℝ), ∀ n : TopOrder, 1 ≤ n.U → 1 ≤ n.N → ∃ T, 0 ≤ T ∧
      ∀ ψ, Ξ.Mem ψ → ∀ (v : NativeData) (D : ℝ), v.basis = b → v.order = n → v.t = t →
        v.g = lowerLapse ψ v.ε → v.x ∈ X → v.Regular → 1/2 ≤ v.g v.x →
        SmallCoefficient.Low v.q v.p v.ε D →
        |v.normalizedCoeff.J * v.normalizedCoeff.σ| ≤ δ → v.TopRegular D T := by
  have hr z hz := reg.smooth z (reg.inside hz)
  obtain ⟨δ,hδ,B,hB,hsolve⟩ := Recovery.uniform_solve reg
  obtain ⟨C,hC,hc⟩ := slope_controls b reg.compact hr
  obtain ⟨A,hA,ha⟩ := compact_value (f := fderiv ℝ (operator b.e)) reg.compact
    (fun z hz => (op_smooth (hr z hz)).fderiv_right (m := ∞) (by simp))
  refine ⟨δ,hδ,?_⟩
  intro n hu hn
  obtain ⟨G,E,Γ,hg⟩ := row_clock_family t Ξ (n.N+1) hX
  let T := max (max B C) (max (A*n.U) Γ)
  have h₁ : B ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : C ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : A*n.U ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have h₄ : Γ ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have hT : 0 ≤ T := hB.le.trans h₁
  refine ⟨T,hT,?_⟩
  intro ψ hmem v D hb ho ht he hx r hl hd hs
  subst b n t
  obtain ⟨hg₀,hg₁⟩ := hsolve _ r.center hs
  obtain ⟨hs₀,hs₁,hi⟩ := hc (v.θ v.x) r.center hl ((le_abs_self _).trans r.lapse_le) r.tilt
  have hb := (hg ψ hmem).branches r.amp.le r.amp_le hx
  rw [← he] at hb
  exact ⟨r,hl,hd,v.physical_gap r hg₀,hg₁.trans h₁,hT,
    fun ν β hβ => (hb hl r.tilt ν β hβ).trans h₄,
    (v.central_bound r hn (ha _ r.center)).trans h₃,
    hs₀.trans h₂,hs₁.trans h₂,hi.trans h₂⟩


theorem top_regular_uniform (b : TopBasis) {W : Set Q} {X : Set Point}
    (t : Point →L[ℝ] ℝ) (ψ : Point → ℝ) (reg : NormalRows.Region (symbols b.e) b.K W)
    (hX : IsCompact X) (hψ : ContDiff ℝ ∞ ψ) :
    ∃ δ > (0:ℝ), ∀ n : TopOrder, 1 ≤ n.U → 1 ≤ n.N → ∃ T, 0 ≤ T ∧
      ∀ (v : NativeData) (D : ℝ), v.basis = b → v.order = n → v.t = t →
        v.g = lowerLapse ψ v.ε → v.x ∈ X → v.Regular → 1/2 ≤ v.g v.x →
        SmallCoefficient.Low v.q v.p v.ε D →
        |v.normalizedCoeff.J * v.normalizedCoeff.σ| ≤ δ → v.TopRegular D T := by
  obtain ⟨δ,hδ,h⟩ := top_regular_family b t (.fixed ψ hψ) reg hX
  refine ⟨δ,hδ,?_⟩
  intro n hu hn
  obtain ⟨T,hT,ht⟩ := h n hu hn
  exact ⟨T,hT,ht ψ (ClockProfiles.fixed_mem ψ hψ)⟩

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData

#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData.physical_gap
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData.top_regular_uniform

#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData.top_regular_family
