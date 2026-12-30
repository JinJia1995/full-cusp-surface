import MHDFourCusp.TiltedRestart27PressureMetric
import MHDFourCusp.TiltedRestart27Roots

/-!
# Uniform physical Hölder modulus below the actual contact

This estimate has no inverse time gap. It is therefore valid along
different smoothings of the datum, even when their final times move.
-/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open FullAtlas (event)
open PressureRows (Chart label)
open CartesianEnergy (perturbedProblem)
open Collar (fixedEigen)
open scoped ContDiff

theorem Budget.core_modulus (w : Budget) (i : Family) {k : ℝ} (hk : 0 < k) (M : ℝ) :
    ∃ K > (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ r c A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      0 < t₀ → 0 < r → a 0 = -r → b 0 = r →
      Source u q₀ t₀ ε c k A a b → q₀.e = (fixedEigen i).scaled ε →
      (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε) →
      ∀ z, ∀ s ∈ Ico t₀ (t₀+T z), ∀ t ∈ Ico t₀ (t₀+T z),
      ∀ x, |x-label (Y z)| < coreWidth i k w.Δ*ε^6 →
      ∀ y, |y-label (Y z)| < coreWidth i k w.Δ*ε^6 →
      ‖u.sol (event s x z)-u.sol (event t y z)‖^3 ≤ K*(|s-t|+|x-y|) := by
  obtain ⟨C,hC,anchor⟩ := w.anchor_lipschitz i M
  let D := C+(w.B₀+2)*(w.C 0-w.A 0)
  have hB := w.hB
  have paid : 0 < w.B₀+2 := by positivity
  refine ⟨_,modulusCost_pos (tubeLow_pos i hk) paid D,?_⟩
  filter_upwards [anchor,w.packed_bound i,w.core_root i hk M,w.normal_slices i hk,
    Ioo_mem_nhdsGT zero_lt_one] with ε move bound root tube he
  intro ξ u q₀ a b t₀ κ r c A T Y h start hr left right src row init z s hs t ht x hx y hy
  let d := h.trial z
  let l := h.center z
  let X := normalPosition d.q d.F l
  let Z := normalState d.q d.F l
  have stamps (v : ℝ) (hv : v ∈ Ico t₀ (t₀+T z)) : v-t₀ ∈ Ico 0 d.T := by
    refine ⟨sub_nonneg.mpr hv.1,?_⟩
    change v-t₀ < (h.trial z).T
    rw [h.trial_time]
    linarith only [hv.2]
  have short (v : ℝ) (hv : v ∈ Ico 0 d.T) : v ∈ Icc (0:ℝ) 2 := by
    have duration : d.T ≤ 2*ε^50 := (h.trial_time z).trans_le (h.duration z).2
    exact ⟨hv.1,by linarith only [duration,hv.2,pow_le_one₀ he.1.le he.2.le (n := 50)]⟩
  have mem (v) (hv : v ∈ Tube.Labels r) : v ∈ Icc (a 0) (b 0) := by
    rw [left,right]
    exact hv
  have read (t x : ℝ) (ht : t ∈ Ico t₀ (t₀+T z))
      (near : |x-label (Y z)| < coreWidth i k w.Δ*ε^6) :
      ∃ v ∈ Tube.Labels r, X (t-t₀) v = x ∧ u.sol (event t x z) = (Z (t-t₀) v).1 := by
    obtain ⟨v,hv,position,_⟩ := root h hr left right src row init z _ (stamps t ht) x near
    have atRay := h.normal_read start z (mem v hv) (stamps t ht)
    dsimp only at atRay
    rw [show t₀+(t-t₀)=t by ring,position] at atRay
    exact ⟨v,hv,position,atRay.2.2 []⟩
  let σ := s-t₀
  let τ := t-t₀
  have hσ := stamps s hs
  have hτ := stamps t ht
  obtain ⟨α,hα,xα,ux⟩ := read s x hs hx
  obtain ⟨β,hβ,yβ,uy⟩ := read t y ht hy
  have delta (v t') (hv : v ∈ Icc (a 0) (b 0)) (ha : t' ∈ Icc (a 0) (b 0)) :
      ‖Z σ v - Z τ t'‖ ≤ (w.B₀+2)*(|σ-τ|+|v-t'|) :=
    d.packed_distance (fun v hv y j => bound d v hv y [j] (by simp)) l hσ hτ hv ha
  have stateBound : ‖u.sol (event s x z)-u.sol (event t y z)‖ ≤
      (w.B₀+2)*(|σ-τ|+|α-β|) := by
    rw [ux,uy]
    exact (norm_fst_le (Z σ α-Z τ β)).trans (delta α β (mem α hα) (mem β hβ))
  have J := (tube d hr left right src (h.trial_last z) l (h.zero z)).1 σ hσ
  have inverse : tubeLow i k/12*|α-β|^3 ≤ |x-X σ β| := by
    rw [← xα]
    exact J.inverse_distance (fun v hv => d.normalPosition_deriv l hσ (mem v hv)) hα hβ
  have motion : |y-X σ β| ≤ D*|σ-τ| := by
    rw [← yβ,abs_sub_comm]
    refine d.position_distance l hσ hτ ((move h src row init z σ hσ).2 τ hτ) ?_ (mem β hβ)
    intro v hv
    simpa only [sub_self,abs_zero,add_zero] using delta v v hv hv
  have cost := cube_modulus (tubeLow_pos i hk) paid.le (short σ hσ) (short τ hτ)
    (norm_nonneg _) stateBound inverse motion
  rwa [show σ-τ=s-t by unfold σ τ; ring] at cost

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.core_modulus
