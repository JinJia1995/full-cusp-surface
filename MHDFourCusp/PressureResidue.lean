import MHDFourCusp.PressureEmbeddingDrift
import MHDFourCusp.PlaneRate

/-!
# The residue of the Cartesian derivative at a vanishing pressure spacing

Take the left traces of the state and its first time derivative at
a fixed pressure label and transverse point. The derivative of the
spacing determines its linear decay rate. The regular residual V
is multiplied by J in the pressure derivative, so only the right
eigenvector contributes to the coefficient of the pole.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Sobolev
open Cusp Set Filter Topology
open PressureRows (Chart D db dy)
open PressureEnergy (Space event)
open scoped ContDiff

variable {q : Chart} {z : Space} {a T : ℝ} {w v : Q}

/-- All derivatives in the last two conclusions are evaluated along
the same pressure line. The Cartesian point is its image under the graph. -/
structure Residue (q : Chart) (z : Space) (T : ℝ) (w v : Q) : Prop where
  spacing : Tendsto (fun t => q.J (event t z) / (T-t)) (𝓝[<] T) (𝓝 (-v.2.1.1))
  inverse : Tendsto (fun t => (T-t) / q.J (event t z)) (𝓝[<] T) (𝓝 ((-v.2.1.1)⁻¹))
  label : Tendsto (fun t => jet [normalIndex] q.U (event t z)) (𝓝[<] T)
    (𝓝 (q.e.vector (w.1,w.2.1.2)))
  weighted : Tendsto (fun t => ((T-t)/q.J (event t z)) • jet [normalIndex] q.U (event t z))
    (𝓝[<] T) (𝓝 ((-v.2.1.1)⁻¹ • q.e.vector (w.1,w.2.1.2)))
  physical : Tendsto (fun t => (T-t) • fderiv ℝ q.u (q.graph (event t z)) db)
    (𝓝[<] T) (𝓝 ((-v.2.1.1)⁻¹ • q.e.vector (w.1,w.2.1.2)))
  nonzero : (-v.2.1.1)⁻¹ • q.e.vector (w.1,w.2.1.2) ≠ 0

theorem residue (ha : a < T) (hs : ∀ t ∈ Ico a T, Smooth q (event t z))
    (hw : Tendsto (path q [] z) (𝓝[<] T) (𝓝 w))
    (hv : Tendsto (path q [none] z) (𝓝[<] T) (𝓝 v))
    (hj : w.2.1.1 = 0) (hd : v.2.1.1 < 0)
    (he : ContinuousAt q.e.vector (w.1,w.2.1.2)) :
    Residue q z T w v := by
  have reg : ∀ᶠ t in 𝓝[<] T, Smooth q (event t z) :=
    eventually_of_mem (Ico_mem_nhdsLT ha) hs
  have hJ : Tendsto (fun t => q.J (event t z)) (𝓝[<] T) (𝓝 0) := by
    rw [← hj]
    exact hw.snd_nhds.fst_nhds.fst_nhds
  have ht : ∀ᶠ t in 𝓝[<] T, HasDerivAt (fun s => q.J (event s z))
      (path q [none] z t).2.1.1 t := by
    filter_upwards [reg] with t h
    let π : Q →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ _).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
    exact π.hasFDerivAt.comp_hasDerivAt t (path_deriv h [])
  have hr : Tendsto (fun t => q.J (event t z) / (T-t)) (𝓝[<] T) (𝓝 (-v.2.1.1)) :=
    PlaneRate.ratio hJ (ht.mono fun _ h => h.differentiableAt)
      (hv.snd_nhds.fst_nhds.fst_nhds.congr' (ht.mono fun _ h => h.deriv.symm))
  have hne := neg_ne_zero.mpr hd.ne
  have hi : Tendsto (fun t => (T-t)/q.J (event t z)) (𝓝[<] T) (𝓝 ((-v.2.1.1)⁻¹)) := by
    simpa only [inv_div] using hr.inv₀ hne
  have hR : Tendsto (fun t => q.e.vector (q.args (event t z))) (𝓝[<] T)
      (𝓝 (q.e.vector (w.1,w.2.1.2))) :=
    he.tendsto.comp (hw.fst_nhds.prodMk_nhds hw.snd_nhds.fst_nhds.snd_nhds)
  have hl : Tendsto (fun t => jet [normalIndex] q.U (event t z)) (𝓝[<] T)
      (𝓝 (q.e.vector (w.1,w.2.1.2))) := by
    have hh := hR.add (hJ.smul hw.snd_nhds.snd_nhds.fst_nhds)
    rw [zero_smul,add_zero] at hh
    exact hh.congr' (reg.mono fun _ h => Chart.F_eq h.valid.positive.ne')
  have hk := hi.smul hl
  refine ⟨hr,hi,hl,hk,?_,?_⟩
  · apply hk.congr'
    filter_upwards [reg] with t h
    have hp := h.valid.positive.ne'
    have hu := Chart.physical_quot (h.valid.graph.differentiableAt (by decide))
      (h.valid.solution.differentiableAt (by decide)) hp
    change ((T-t)/q.J (event t z)) • D db q.U (event t z) =
      (T-t) • D db q.u (q.graph (event t z))
    rw [← hu,PressureRows.Frame.quot,Chart.F_eq hp,smul_smul,div_eq_mul_inv]
    rfl
  refine smul_ne_zero (inv_ne_zero hne) ?_
  have hu := q.e.ℓ.continuous.continuousAt.tendsto.comp hR
  have h₁ : q.e.ℓ (q.e.vector (w.1,w.2.1.2)) = 1 :=
    tendsto_nhds_unique_of_eventuallyEq hu tendsto_const_nhds
      (reg.mono fun _ h => h.valid.eigen.unit.self_of_nhds)
  intro hh
  rw [hh,map_zero] at h₁
  exact zero_ne_one h₁

/-- A compact range carrying the spectral test supplies continuity at
the endpoint even if smoothness of the chart is known only for t < T. -/
theorem residue_on_range {K W : Set Q} (hr : NormalRows.Region (symbols q.e) K W)
    (ha : a < T) (hs : ∀ t ∈ Ico a T, Smooth q (event t z))
    (hk : ∀ t ∈ Ico a T, state q (event t z) ∈ K)
    (hw : Tendsto (path q [] z) (𝓝[<] T) (𝓝 w))
    (hv : Tendsto (path q [none] z) (𝓝[<] T) (𝓝 v))
    (hj : w.2.1.1 = 0) (hd : v.2.1.1 < 0) :
    Residue q z T w v := by
  have hm : w ∈ K := hr.compact.isClosed.mem_of_tendsto hw
    (eventually_of_mem (Ico_mem_nhdsLT ha) hk)
  exact residue ha hs hw hv hj hd (hr.smooth w (hr.inside hm)).R.continuousAt

theorem Residue.diverges (h : Residue q z T w v) :
    Tendsto (fun t => ‖fderiv ℝ q.u (q.graph (event t z)) db‖) (𝓝[<] T) atTop := by
  apply tendsto_atTop.mpr
  intro B
  have ht : Tendsto (fun t => (T-t)*B) (𝓝[<] T) (𝓝 0) := by
    simpa using (show Tendsto (fun t => T-t) (𝓝[<] T) (𝓝 (T-T)) from
      tendsto_const_nhds.sub nhdsWithin_le_nhds).mul_const B
  have hb := ht.eventually_lt h.physical.norm (norm_pos_iff.mpr h.nonzero)
  filter_upwards [hb,self_mem_nhdsWithin] with t h₁ h₂
  have hp : 0 < T-t := sub_pos.mpr h₂
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp] at h₁
  exact (lt_of_mul_lt_mul_left h₁ hp.le).le

end MHDFourCusp.MHD.PressureWord.Sobolev
end
