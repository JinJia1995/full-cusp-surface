import MHDFourCusp.TiltedPrimalPaidValue

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Set Filter Topology
open PressureRows (Chart D dy)
open Divergence (dt)
open scoped ContDiff

theorem primal_price {m J s S B X u v : ℝ}
    (hm : 0 < m) (hj : m ≤ J) (hs : 0 ≤ S) (hv : 0 ≤ v)
    (hx : X ≤ 4*u*v) (hu : m^s*u ≤ S) (hb : m^s*(Real.sqrt J*v) ≤ B*S) :
    m^(2*s)*X ≤ 4*B*m^(-(1:ℝ)/2)*S^2 := by
  let w := m^s
  have hw : 0 ≤ w := Real.rpow_nonneg hm.le _
  have hp : w*(Real.sqrt m*v) ≤ B*S :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hj) hv) hw).trans hb
  have h := mul_le_mul hu hp (mul_nonneg hw (mul_nonneg (Real.sqrt_nonneg _) hv)) hs
  rw [← sq_weight hm.le,neg_div,Real.rpow_neg hm.le,← Real.sqrt_eq_rpow]
  have hr := Real.sqrt_pos.mpr hm
  apply le_of_mul_le_mul_left _ hr
  calc
    _ ≤ Real.sqrt m * (w^2*(4*u*v)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (sq_nonneg w)) hr.le
    _ = 4 * ((w*u)*(w*(Real.sqrt m*v))) := by ring
    _ ≤ 4 * (S * (B*S)) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by field_simp <;> ring

/-- The clock constant is the actual finite sum of the positive clock jets. -/
def primalClockJets (g : Point → ℝ) (x : Point) (N : ℕ) : ℝ :=
  ∑ β ∈ Hierarchy.positive N, ‖jet β (clockScalar (F := State × ℝ) g) x‖

theorem primal_clock_jets (g : Point → ℝ) (x : Point) (N : ℕ) :
    0 ≤ primalClockJets g x N ∧ ∀ β : Word, 0 < β.length → β.length ≤ N →
      ‖jet β (clockScalar (F := State × ℝ) g) x‖ ≤ primalClockJets g x N := by
  refine ⟨Finset.sum_nonneg (fun _ _ => norm_nonneg _),?_⟩
  intro β hb hn
  exact Finset.single_le_sum
    (f := fun γ => ‖jet γ (clockScalar (F := State × ℝ) g) x‖)
    (fun _ _ => norm_nonneg _) (positive_mem hb hn)

def primalRateCost (N : ℕ) (B G Γ : ℝ) : ℝ :=
  |G| * B + (2:ℝ)^N * (Γ * (B + |G|⁻¹))

theorem primal_source_size
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (α : Word) (N : ℕ) (m ε Γ B : ℝ)
    (hm : 0 < m) (hmin : m ≤ q.J (affineClock t d₀ g x))
    (hJ : q.J (affineClock t d₀ g x) ≤ 1) (hΓ : 0 ≤ Γ) (hB : 0 ≤ B)
    (ha : 0 < α.length) (hn : α.length ≤ N) (ht : t dt = 1) (hy : t (dy 0) = 0)
    (hq : Smooth q (affineClock t d₀ g x))
    (hgn : g x ≠ 0) (hg₀ : ∀ᶠ y in 𝓝 x, D dt g y = 0)
    (hgs : ContDiffAt ℝ ∞ g x)
    (hR : ContDiffAt ℝ ∞ (nativeRhs q ∘ affineClock t d₀ g) x)
    (hΓg : ∀ β : Word, 0 < β.length → β.length ≤ N →
      ‖jet β (clockScalar (F := State × ℝ) g) x‖ ≤ Γ)
    (hRB : ∀ β : Word, 0 < β.length → β.length ≤ N →
      m ^ power β * (Real.sqrt (q.J (affineClock t d₀ g x)) *
        ‖jet β (nativeRhs q ∘ affineClock t d₀ g) x‖) ≤
          B * pulledScaledSize q (affineClock t d₀ g) ε N m x) :
    let F := affineClock t d₀ g
    m ^ power α * (Real.sqrt (q.J (F x)) * ‖step none (jet α (nativeValue q ∘ F)) x‖) ≤
      primalRateCost N B (g x) Γ * pulledScaledSize q F ε N m x := by
  intro F
  let S := pulledScaledSize q F ε N m x
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hF : ContDiffAt ℝ ∞ F x :=
    (contDiffAt_id.add ((t.contDiff.contDiffAt.mul
      (hgs.sub contDiffAt_const)).smul contDiffAt_const)).add contDiffAt_const
  have hz := hq.packed.comp x hF
  have hΦ := hq.graph.comp x hF
  have hP : ContDiffAt ℝ ∞ (nativeValue q ∘ F) x := hz.fst.prodMk hΦ
  have hg : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y ∧ D dt g y = 0 :=
    (((hgs.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono
      fun _ h => h.differentiableAt le_rfl).and hg₀
  have hJ₀ := hm.le.trans hmin
  have hz₀ := primal_zero_source q t d₀ g x N ε m (ha.trans_le hn) hm hJ₀ ht hy hq.valid
    hF.continuousAt hg hz hΦ
  have hr : ‖(nativeRhs q ∘ F) x‖ ≤ |g x|⁻¹ * S := by
    rw [le_inv_mul_iff₀ (abs_pos.mpr hgn)]
    exact hz₀
  have hh := entrance_primal_source_weak q t d₀ g x α N m Γ (B*S)
    hm (hmin.trans hJ) hΓ (mul_nonneg hB hS) hJ₀ hJ hn ht hy hq.valid hF.continuousAt
    hg hgs hP hR hΓg hRB ha
  refine hh.trans ?_
  calc
    _ ≤ |g x| * (B*S) + (2:ℝ)^N * (Γ * (B*S + |g x|⁻¹ * S)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hr) hΓ) (by positivity))
    _ = primalRateCost N B (g x) Γ * S := by unfold primalRateCost; ring

end MHDFourCusp.MHD.PressureWord.Recovery.Product
end
