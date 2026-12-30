import MHDFourCusp.HighCollarPlaneBuffer

/-!
# Plane positions in the last entrance interval

The old pressure label of the central characteristic moves. We follow
the characteristic at that label and use its actual speed in the
plane development. The flat part of the old common roof is recovered
on a whole interval by inverting the entry curve.
-/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology MHD MHD.Pressure Regional
open Cusp.FullAtlas
open FullBoundary (Development)
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (perturbedProblem)
open MHD.Linearized (timingData)

variable {ε D r R ρ L F ζ δ : ℝ} {N q p₀ P : ℕ}
  {C τ a x : Family → ℝ} {T : ℝ → ℝ} {U : PlaneRays.Profile} {i : Family}
  {d : Development (planeProblem ε)} {ξ : PressureEnergy.Space → State}
  {u : Development (perturbedProblem ε ξ)} {w : Reference ε 1 R U τ a x i}
  {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}

theorem center_travel (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
    (w : Reference ε 1 R U τ a x i) {s : ℝ} (hs : s ∈ Times ε τ i) :
    |w.Φ (s,w.ray s) - x i| ≤ 2*(τ i-s) := by
  let l := (timingData i).time ε - 1
  have box : s ∈ Ioo l (τ i) := (h.time.control hs).1
  have sub : Icc s (τ i) ⊆ Ioc l (τ i) := fun _ hv => ⟨box.1.trans_le hv.1,hv.2⟩
  let f := fun v => w.ch.position 0 0 (v,a i)
  let g := fun v => w.ch.position 0 1 (v,a i)
  have der (v) (hv : v ∈ Icc s (τ i)) : HasDerivWithinAt f (g v) (Ioc l (τ i)) v :=
    w.ch.trajectory.time_derivative (sub hv) (middle _) 0 0
  have cont : ContinuousOn f (Icc s (τ i)) :=
    fun v hv => (der v hv).continuousWithinAt.mono sub
  obtain ⟨v,hv,eq⟩ := exists_hasDerivAt_eq_slope f g box.2 cont (fun v hv =>
    (der v (Ioo_subset_Icc_self hv)).hasDerivAt (Ioc_mem_nhds (box.1.trans hv.1) hv.2))
  have hv' := sub (Ioo_subset_Icc_self hv)
  have inside := w.ray_inside hv'
  have att := h.ready.attained_in (half_sub (w.earlier inside hv.2))
  have field := h.ready.formation.background.bound i _ att.below
  have val := (w.physical inside hv.2).2
  rw [(w.physical inside hv.2).1] at val
  have bound : |g v| ≤ 2 := by
    have id : w.ch.state (v,a i) = w.Z (v,w.ray v) := by
      simp only [Window.Z,Function.comp_apply,w.ray_identity hv']
    unfold g
    rw [w.ch.flow w.domain (show (v,a i) ∈ closed l (τ i) (a i) from ⟨hv',middle _⟩),Function.comp_apply,id,val]
    exact field.le
  have arrive : f (τ i) = x i := w.hit.point
  have begin' : w.Φ (s,w.ray s) = f s := by
    rw [Window.Φ,Function.comp_apply,w.ray_identity (Ioo_subset_Ioc_self box)]
  rw [begin',← arrive,abs_sub_comm]
  rw [eq,abs_div,abs_of_pos (sub_pos.mpr box.2)] at bound
  exact (div_le_iff₀ (sub_pos.mpr box.2)).mp bound

theorem full_entrance_flat (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
    (g : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
    (hd : 0 < δ) (hw : δ ≤ ρ/4) {s b X : ℝ} (hs : s ∈ Times ε τ i)
    (hb : |b| ≤ δ) (hX : |X-w.Φ (s,b)| ≤ lo i*δ^3/64) :
    T X = τ i := by
  have hb' := plane_collar_buffers h g hg hd hw hs
  have hρ := g.size.1
  have sub : Icc (-(5*δ/4)) (5*δ/4) ⊆ Icc (-ρ) ρ := by
    intro z hz
    exact ⟨by linarith only [hz.1,hw,hρ],by linarith only [hz.2,hw,hρ]⟩
  have sub' : Icc (-δ) δ ⊆ Icc (-ρ) ρ :=
    Icc_subset_Icc (neg_le_neg (by linarith only [hw,hρ])) (by linarith only [hw,hρ])
  have mono := (g.position_strict hs).monotoneOn
  have left := mono (sub' (left_mem_Icc.mpr (neg_le_self hd.le))) (sub' (abs_le.mp hb)) (abs_le.mp hb).1
  have right := mono (sub' (abs_le.mp hb)) (sub' (right_mem_Icc.mpr (neg_le_self hd.le))) (abs_le.mp hb).2
  dsimp only at hb' left right
  obtain ⟨z,hz,eq⟩ := intermediate_value_Icc
    (show -(5*δ/4) ≤ 5*δ/4 by linarith only [hd]) ((g.position_cont hs).mono sub)
    (show X ∈ Icc (w.Φ (s,-(5*δ/4))) (w.Φ (s,5*δ/4)) from
      ⟨by linarith only [hb'.1,left,(abs_le.mp hX).1],
       by linarith only [hb'.2.2.2,right,(abs_le.mp hX).2]⟩)
  exact eq ▸ h.plateau h.time w hs g.size.2 (abs_le.mpr (sub hz))

end MHDFourCusp.Terminal.EntranceCell
end
#print axioms MHDFourCusp.Terminal.EntranceCell.center_travel
#print axioms MHDFourCusp.Terminal.EntranceCell.full_entrance_flat
