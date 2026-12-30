import Energy
import MHDFourCusp.Rates
import MHDFourCusp.TiltedJointFour

/-!
# A single right derivative for all words and all labels

Use the spacing component of the first-jet drift on a positive
prefix. The error in the tilted incoming derivative includes the
change of lapse. No unique active label or differentiable minimum
is required. The reference compression is the actual bump factor kᵢ.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint
open Cusp Set

def clockFactor (i : Family) : ℝ := (997/1000:ℝ)*i.k

theorem clockFactor_pos (i : Family) : 0 < clockFactor i :=
  mul_pos (by norm_num) i.k_pos

/-- The extra power of ε in the lapse error is not lost in the
leading rate. Here g = 1 + ε ψ on the incoming cut. -/
theorem tilted_entry_rate {i : Family} {v ψ ε K G : ℝ}
    (he : 0 < ε) (he₁ : ε ≤ 1) (hψ : |ψ| ≤ G)
    (hv : |v + ε*i.k| ≤ K*ε^2) :
    |(1+ε*ψ)*v + ε*i.k| ≤ ((1+G)*K + G*i.k)*ε^2 := by
  have h₀ := i.k_pos
  have hG := (abs_nonneg _).trans hψ
  have h : |1+ε*ψ| ≤ 1+G := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one,abs_mul,abs_of_pos he]
    exact add_le_add le_rfl ((mul_le_of_le_one_left (abs_nonneg _) he₁).trans hψ)
  rw [show (1+ε*ψ)*v + ε*i.k = (1+ε*ψ)*(v+ε*i.k) - ψ*(i.k*ε^2) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ i.k*ε^2 by positivity)]
  exact (add_le_add (mul_le_mul h hv (abs_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_right hψ (by positivity : 0 ≤ i.k*ε^2))).trans_eq (by ring)

theorem four_clock_margin (K : Family → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ ε, 0 < ε → ε ≤ δ → ∀ i : Family,
      K i*ε^2 + ε^5 ≤ (3/1000:ℝ)*i.k*ε := by
  apply four_radii
  intro i
  let f := fun ε : ℝ => K i*ε + ε^4
  have hc : Continuous f := by unfold f; fun_prop
  have hz : f 0 < (3/1000:ℝ)*i.k := by
    simpa [f] using mul_pos (by norm_num : (0:ℝ) < 3/1000) i.k_pos
  obtain ⟨δ,hδ,hb⟩ := Metric.isOpen_iff.mp (isOpen_lt hc continuous_const) 0 hz
  refine ⟨δ/2,by positivity,?_⟩
  intro ε he hε
  have hm : ε ∈ Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos he]
    linarith only [hδ,hε]
  have h : f ε < (3/1000:ℝ)*i.k := hb hm
  exact le_trans (le_of_eq (by unfold f; ring : K i*ε^2 + ε^5 = f ε*ε))
    (mul_le_mul_of_nonneg_right h.le he.le)

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  {J D : ℝ → X → ℝ} {m : ℝ → ℝ} {a b ε K : ℝ} {i : Family}

/-- A derivative on the closed right half-line is unique even if the
minimizer is not. Thus the estimate can be used for *every* right
derivative in the joint energy test, not just for a chosen witness. -/
theorem clock_from_entry (h : Spacing.Slab J D m a b) (hab : a ≤ b) (he : 0 < ε)
    (hsmall : K*ε^2 + ε^5 ≤ (3/1000:ℝ)*i.k*ε)
    (hinit : m a ≤ 1) (hpos : ∀ u ∈ Icc a b, ∀ z, 0 < J u z)
    (hentry : ∀ z, |D a z + ε*i.k| ≤ K*ε^2)
    (hdrift : ∀ u ∈ Ico a b, ∀ z, |D u z - D a z| ≤ ε^5) :
    Time.Clock m a b (clockFactor i*ε) ∧
    ∀ u ∈ Ico a b, ∀ v, HasDerivWithinAt m v (Ici u) u →
      ∀ z, -D u z / J u z ≤ (101/100)*(-v/m u) := by
  have bounds (u) (hu : u ∈ Ico a b) (z) :
      D u z ≤ -(clockFactor i*ε) ∧ -D u z ≤ (1003/1000:ℝ)*i.k*ε := by
    obtain ⟨h₀,h₁⟩ := abs_le.mp (hentry z)
    obtain ⟨h₂,h₃⟩ := abs_le.mp (hdrift u hu z)
    unfold clockFactor
    constructor <;> linarith only [hsmall,h₀,h₁,h₂,h₃]
  have hc := Spacing.clock h hab (mul_pos (clockFactor_pos i) he) hinit hpos
    (fun u hu z => (bounds u hu z).1)
  refine ⟨hc,?_⟩
  intro u hu v hv z
  have hi := Ico_subset_Icc_self hu
  obtain ⟨d,hd,hd'⟩ := hc.falls u hu
  have eq : v = d := (hv.derivWithin (uniqueDiffOn_Ici u u left_mem_Ici)).symm.trans
    (hd.derivWithin (uniqueDiffOn_Ici u u left_mem_Ici))
  have hv' : clockFactor i*ε ≤ -v := by rw [eq]; linarith only [hd']
  have hsign : 0 ≤ -v := (mul_pos (clockFactor_pos i) he).le.trans hv'
  have hupp : -D u z ≤ (101/100)*(-v) := by
    unfold clockFactor at hv'
    linarith only [(bounds u hu z).2, hv', mul_pos i.k_pos he]
  rw [← mul_div_assoc]
  exact (div_le_div_of_nonneg_right hupp (hpos u hi z).le).trans
    (div_le_div_of_nonneg_left (by positivity) (hc.pos u hi) ((h.least u hi).2 ⟨z,rfl⟩))

end MHDFourCusp.MHD.PressureWord.Top.Joint
end
