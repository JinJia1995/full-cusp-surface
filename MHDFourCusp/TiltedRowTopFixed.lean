import MHDFourCusp.TiltedRowTopControl
import MHDFourCusp.TiltedRowTopWork
import SmallShift

/-!
# Top remainder from the common low bounds

The normalized residual has size at most D ε. On the compact
normalized range this makes the normal shift small, uniformly in
the spacing. Therefore both the small amplitude and the leading
coefficient can be fixed before choosing the top order.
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

theorem residual_top (h : d.Regular) {D : ℝ} (hd : SmallCoefficient.Low d.q d.p d.ε D) :
    ‖Frame.H (Fin 2) State (d.zN d.x)‖ ≤ D*d.ε := by
  change ‖d.ε⁻¹ • (state d.q d.p).2.2‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h.amp),inv_mul_le_iff₀ h.amp]
  exact hd.residual.trans_eq (by ring)

theorem top_rest_small_family (b : TopBasis) {D : ℝ} {W : Set Q} {X : Set Point}
    (t : Point →L[ℝ] ℝ) (Ξ : ClockProfiles) (reg : NormalRows.Region (symbols b.e) b.K W)
    (hX : IsCompact X) (hD : 1 ≤ D) :
    ∃ ε₀ > (0:ℝ), ∃ κ, 0 ≤ κ ∧ ∀ n : TopOrder, 1 ≤ n.U → 23 ≤ n.N →
      ∃ C, 0 ≤ C ∧ ∀ ψ, Ξ.Mem ψ → ∀ v : NativeData, v.basis = b → v.order = n → v.t = t →
        v.g = lowerLapse ψ v.ε → v.x ∈ X → v.Regular → 1/2 ≤ v.g v.x →
        SmallCoefficient.Low v.q v.p v.ε D → v.ε ≤ ε₀ →
        (∑ α ∈ StripNorm.topWords Index v.N, v.topWeight α * |v.topRestWork α|) ≤
          κ*v.ε*(∑ α ∈ StripNorm.topWords Index v.N, v.topWeight α*v.topState α) +
          v.fee C := by
  obtain ⟨δ,hδ,h⟩ := top_regular_family b t Ξ reg hX
  obtain ⟨η,hη,hsmall⟩ := (symbols b.e).shift_small reg.compact
    (fun z hz => reg.smooth z (reg.inside hz)) hδ
  obtain ⟨κ,hκ,hh⟩ := top_rest_sum b reg hD
  have hd : 0 < D := zero_lt_one.trans_le hD
  refine ⟨η/D,div_pos hη hd,κ,hκ,?_⟩
  intro n hu hn
  obtain ⟨T,_,hT⟩ := h n hu (by omega)
  obtain ⟨C,hC,hc⟩ := hh n T hu hn
  refine ⟨C,hC,?_⟩
  intro ψ hmem v hb ho ht hg hx r hl low he
  apply hc v hb ho
  apply hT ψ hmem v D hb ho ht hg hx r hl low
  subst b
  have hm : D*v.ε ≤ η := by rw [mul_comm]; exact (le_div_iff₀ hd).mp he
  exact (hsmall _ r.center ((v.residual_top r low).trans hm)).trans (half_le_self hδ.le)


theorem top_rest_small (b : TopBasis) {D : ℝ} {W : Set Q} {X : Set Point}
    (t : Point →L[ℝ] ℝ) (ψ : Point → ℝ) (reg : NormalRows.Region (symbols b.e) b.K W)
    (hX : IsCompact X) (hψ : ContDiff ℝ ∞ ψ) (hD : 1 ≤ D) :
    ∃ ε₀ > (0:ℝ), ∃ κ, 0 ≤ κ ∧ ∀ n : TopOrder, 1 ≤ n.U → 23 ≤ n.N →
      ∃ C, 0 ≤ C ∧ ∀ v : NativeData, v.basis = b → v.order = n → v.t = t →
        v.g = lowerLapse ψ v.ε → v.x ∈ X → v.Regular → 1/2 ≤ v.g v.x →
        SmallCoefficient.Low v.q v.p v.ε D → v.ε ≤ ε₀ →
        (∑ α ∈ StripNorm.topWords Index v.N, v.topWeight α * |v.topRestWork α|) ≤
          κ*v.ε*(∑ α ∈ StripNorm.topWords Index v.N, v.topWeight α*v.topState α) +
          v.fee C := by
  obtain ⟨ε₀,hε,κ,hκ,h⟩ := top_rest_small_family b t (.fixed ψ hψ) reg hX hD
  refine ⟨ε₀,hε,κ,hκ,?_⟩
  intro n hu hn
  obtain ⟨C,hC,hc⟩ := h n hu hn
  exact ⟨C,hC,hc ψ (ClockProfiles.fixed_mem ψ hψ)⟩

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData

#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData.top_rest_small

#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData.top_rest_small_family
