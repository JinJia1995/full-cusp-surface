import MHDFourCusp.GeneralJetWave
import MHDFourCusp.GeneralJetSpacing

/-!
# Error introduced by taking the nonlinear wave on its moving chart

The comparison is made before normalizing the physical wave. The
quadratic physical error thus becomes linear in ε in the normalized
variables. The second derivative also uses the mixed estimate on Jₐ.
-/

set_option autoImplicit false
set_option maxHeartbeats 430000
noncomputable section
namespace MHDFourCusp.MHD.General
open Filter Topology Set Triple
open PlaneEquations (Point)
open PlaneRays (X α event Profile)
open PlaneFlow (Below)
open Interaction (spacing graph)
open Wall (mhd spatial)
open scoped ContDiff

variable {ε M D S J A : ℝ} {w w₀ : Triple ℝ}

theorem graphTriple_bound (he : 0 < ε) (he' : ε ≤ 1)
    (hJ : |J-1| ≤ D*ε) (hA : |A| ≤ D*ε) (hw : ‖w‖ ≤ M*ε) :
    ‖graphTriple J A w - w‖ ≤ D*(D+3)*M*ε^2 := by
  have hd : 0 ≤ D := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hJ) he
  have hm : 0 ≤ M := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hw) he
  obtain ⟨_,h₁,h₂⟩ := scalar_le.mp hw
  have hj : |J^2-1| ≤ D*ε*(D+2) := by
    rw [show J^2-1 = (J-1)*(J+1) by ring,abs_mul]
    apply mul_le_mul hJ _ (abs_nonneg _) (by positivity)
    have hl := (abs_le.mp hJ).1
    have hu := (abs_le.mp hJ).2
    rw [abs_le]
    constructor <;> linarith only [hl,hu,mul_le_of_le_one_right hd he']
  apply scalar_le.mpr
  simp only [Prod.fst_sub,Prod.snd_sub,graphTriple,sub_self,abs_zero]
  refine ⟨by positivity,?_,?_⟩
  · rw [← sub_one_mul,abs_mul]
    refine (mul_le_mul hJ h₁ (abs_nonneg _) (by positivity)).trans ?_
    exact (show D*ε*(M*ε) = D*1*M*ε^2 by ring).le.trans
      (by gcongr; linarith only [hd])
  · rw [add_sub_assoc,← sub_one_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul hA h₁ (abs_nonneg _) (by positivity))
      (mul_le_mul hj h₂ (abs_nonneg _) (by positivity))).trans_eq (by ring)

theorem normalized_bound (he : 0 < ε) (he' : ε ≤ 1)
    (hJ : |J-1| ≤ D*ε) (hA : |A| ≤ D*ε) (hw : ‖w‖ ≤ M*ε)
    (hs : ‖w - ε • w₀‖ ≤ S*ε^2) :
    ‖ε⁻¹ • graphTriple J A w - w₀‖ ≤ (D*(D+3)*M+S)*ε := by
  apply le_of_mul_le_mul_left _ he
  nth_rw 1 [← Real.norm_of_nonneg he.le]
  rw [← norm_smul,smul_sub,smul_inv_smul₀ he.ne']
  exact (norm_sub_le_norm_sub_add_norm_sub _ w _).trans
    ((add_le_add (graphTriple_bound he he' hJ hA hw) hs).trans_eq (by ring))

variable {T : ℝ → ℝ} {K : Set State} {U : Profile} {φ : ℝ → State}
    {b τ C L R G : ℝ} {N : ℕ} {z : Point}

def compareCost (D M C G L τ : ℝ) :=
  D*(D+3)*(2*M) + (C*(2*M)^2*τ + M + M*(2*Window.shiftCost G L M τ))

theorem Window.wave_jet (h : Window T K U b φ R N τ M C ε) (hf : PlaneProfile φ)
    (co : StrongEstimate.Coeff K G) (hbk : background b ∈ K)
    (hL : 0 ≤ L) (hl : ∀ i, ∀ u ∈ K, ∀ v ∈ K,
      |eigenvalue i u - eigenvalue i v| ≤ L * ‖u-v‖)
    (hz : Below T z) (ht : z.1 ≤ τ) (i j : Family) (hn : 3 ≤ N)
    (hJ : ‖lift (0,1) (Interaction.spacing (X U i)) (Bootstrap.q (α U) i z) -
      ((1,0,0) : Triple ℝ)‖ ≤ D*ε) :
    ‖lift (0,1) (fun y => PlaneEquations.wave U j (graph (X U i) y) / ε)
        (Bootstrap.q (α U) i z) -
      lift (0,1) (fun y : Point => General.wave b φ j (ray b i y.2 y.1))
        (Bootstrap.q (α U) i z)‖ ≤ compareCost D M C G L τ * ε := by
  let q := Bootstrap.q (α U) i z
  have hx : ContDiffAt ℝ ∞ (X U i) q := ((h.bg.velocity i).travel hz).smooth
  have hg : graph (X U i) q = z := h.bg.event_end i hz
  have hw : ContDiffAt ℝ ∞ (PlaneEquations.wave U j) (graph (X U i) q) := by
    rw [hg]
    exact Wall.smooth_w mhd j (Entry.regular h.bg hz)
  have h₁ := scalar_le.mp hJ
  simp only [Prod.fst_sub,Prod.snd_sub,sub_zero] at h₁
  have hb (m) (hm : m+1 ≤ N) :=
    h.translation hf co hbk hL hl hz ht i j (right_mem_Icc.mpr hz.1) hm
  simp only [h.bg.event_end i hz] at hb
  rw [wave_lift j hx hw,hg,Bootstrap.q,free_lift hf]
  refine normalized_bound h.pos h.small h₁.1 h₁.2.1 ?_ ?_
  · exact scalar_le.mpr ⟨h.all hz ht j 0 (by omega),h.all hz ht j 1 (by omega),
      h.all hz ht j 2 (by omega)⟩
  · exact scalar_le.mpr ⟨hb 0 (by omega),hb 1 (by omega),hb 2 hn⟩

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.Window.wave_jet
