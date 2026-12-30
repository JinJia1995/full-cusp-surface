import MHDFourCusp.SmallCoefficient
import MHDFourCusp.SmallChange

/-!
# A compact range independent of the pressure unit

For M, Dᵢ, Cᵢ and R we may put J, V, W equal to zero before
differentiating. For the drift we put J equal to zero and divide
(V,W) by ε². Both substitutions keep (U,K) unchanged. The same
unscaled branch is therefore smooth on both sets of arguments.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.SmallChange
open Cusp Set
open PressureRows (Eigen Chart)
open SmallCoefficient (Low)
open scoped ContDiff

/-- Keep the state and the tilt, and change the unit of the residual. -/
def reduce (t : ℝ) : Q →L[ℝ] Q where
  toFun z := (z.1,(0,z.2.1.2),t • z.2.2)
  map_add' z w := by simp [smul_add]
  map_smul' a z := by simp [smul_comm t a]
  cont := continuous_fst.prodMk
    ((continuous_const.prodMk continuous_snd.fst.snd).prodMk
      (continuous_const.smul continuous_snd.snd))

/-- A compact set containing the two choices t = 0 and t = ε⁻². -/
def reducedSet (K : Set Q) (D : ℝ) : Set Q :=
  (fun p : Q × H => (p.1.1,(0,p.1.2.1.2),p.2)) ''
    (K ×ˢ Metric.closedBall 0 D)

variable {e : Eigen} {K W : Set Q} {z : Q} {D ε P : ℝ}
  {q : Chart} {x : Point}

theorem reduced_compact (hk : IsCompact K) (D : ℝ) :
    IsCompact (reducedSet K D) := by
  refine (hk.prod (isCompact_closedBall (0:H) D)).image ?_
  exact continuous_fst.fst.prodMk
    ((continuous_const.prodMk continuous_fst.snd.fst.snd).prodMk continuous_snd)

theorem reduced_regular (reg : NormalRows.Region (symbols e) K W)
    (hz : z ∈ reducedSet K D) : (symbols e).RegularAt z := by
  obtain ⟨⟨v,w⟩,⟨hv,_⟩,rfl⟩ := hz
  have h := reg.smooth v (reg.inside hv)
  exact ⟨h.R,h.Λ,h.M,h.D⟩

theorem reduced_mem (hz : z ∈ K) {t : ℝ} (h : ‖t • z.2.2‖ ≤ D) :
    reduce t z ∈ reducedSet K D :=
  ⟨(z,t • z.2.2),⟨hz,by simpa only [Metric.mem_closedBall, dist_zero_right] using h⟩,rfl⟩

/-- The derivative bounds are paid for by the unscaled compact range. -/
structure Control (e : Eigen) (K : Set Q) (D P : ℝ) : Prop where
  low : D ≤ P
  row : ‖e.ℓ‖ ≤ P
  first : StripNorm.FirstRange (symbols e) (reducedSet K D) D P
  dD : ∀ z ∈ reducedSet K D, ∀ i, ‖fderiv ℝ (fun v => ((symbols e).coeff v).D i) z‖ * D ≤ P
  dSigma : ∀ z ∈ reducedSet K D, ‖fderiv ℝ (fun v => ((symbols e).coeff v).σ) z‖ * D ≤ P

theorem control_exists (reg : NormalRows.Region (symbols e) K W) (D : ℝ) :
    ∃ P, Control e K D P := by
  have hc := reduced_compact reg.compact D
  have hr : ∀ z ∈ reducedSet K D, (symbols e).RegularAt z :=
    fun _ hz => reduced_regular reg hz
  obtain ⟨d,hd⟩ := StripNorm.FirstRange.array hc D
    (fun i z => ((symbols e).coeff z).D i) (fun i z hz => (hr z hz).smooth.D i)
  obtain ⟨s,hs⟩ := StripNorm.FirstRange.entry hc D
    (fun z => ((symbols e).coeff z).σ) (fun z hz => (hr z hz).smooth.σ)
  obtain ⟨P,hp,hf⟩ := StripNorm.firstRange_exists hc hr D (max (max D ‖e.ℓ‖) (max d s))
  obtain ⟨⟨hD,hL⟩,hd',hs'⟩ := (show (D ≤ P ∧ ‖e.ℓ‖ ≤ P) ∧ d ≤ P ∧ s ≤ P by
    simpa only [max_le_iff] using hp)
  exact ⟨P,hD,hL,hf,fun z hz i => (hd i z hz).2.trans hd',
    fun z hz => (hs z hz).2.trans hs'⟩

theorem weak_unit (hε : 0 < ε) {w : H} (hw : ‖w‖ ≤ D * ε^2) :
    ‖(ε^2)⁻¹ • w‖ ≤ D := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pow_pos hε _)),
    inv_mul_le_iff₀ (pow_pos hε _)]
  exact hw.trans_eq (mul_comm _ _)

theorem reduced_norm {t A : ℝ} (ha : 0 ≤ A) (hu : ‖z.1‖ ≤ A)
    (hk : ‖z.2.1.2‖ ≤ A) (hw : ‖t • z.2.2‖ ≤ A) : ‖reduce t z‖ ≤ A := by
  change ‖((z.1,(0,z.2.1.2),t • z.2.2) : Q)‖ ≤ A
  rw [Prod.norm_def,max_le_iff,Prod.norm_def,max_le_iff,Prod.norm_def,max_le_iff,norm_zero]
  exact ⟨hu,⟨ha,hk⟩,hw⟩

theorem zero_gradient (hD : 1 ≤ D) (hε : 0 < ε) (low : Low q x ε D) (j : Index) :
    ‖reduce 0 (gradient (state q) x j)‖ ≤ D * ε := by
  have hp := mul_nonneg (zero_le_one.trans hD) hε.le
  exact reduced_norm hp (low.physical j) (low.tilt j) (by simpa using hp)

theorem unit_gradient (hD : 1 ≤ D) (hε : 0 < ε) (h₁ : ε ≤ 1) (low : Low q x ε D)
    (j : Index) : ‖reduce (ε^2)⁻¹ (gradient (state q) x j)‖ ≤ D := by
  have hd := zero_le_one.trans hD
  have hp := mul_le_of_le_one_right hd h₁
  exact reduced_norm hd ((low.physical j).trans hp) ((low.tilt j).trans hp)
    (weak_unit hε (low.weak j))

end MHDFourCusp.MHD.PressureWord.SmallChange
end
