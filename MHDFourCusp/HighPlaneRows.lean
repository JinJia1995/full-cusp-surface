import MHDFourCusp.HighPlaneOld

/-!
# The regular variables before the pressure relabeling

We divide the pressure derivatives by ε while the original spacing
is still a numerator. The inverse of the pressure slope stays in a
fixed compact interval. The state residual is obtained from the weak
waves by a smooth map independent of the pressure unit.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Dilation
open Cusp Chain Filter Set Topology
open MHD MHD.PlaneEquations MHD.Pressure Regional
open scoped ContDiff
variable {ρ L B : ℝ} {i : Family}
local notation "Σ₀" => Sample i ρ L B
local notation "𝓕" => Sample.incoming i ρ L B

def stateRow (j : Bool) (k : Slot) : Mixed.Row :=
  if j then .stateLabel k else .stateTime k

def oldD (j : Bool) (c : Σ₀) (z : Point) := c.w.ch.dz z (axis j)

theorem oldD_smooth (j : Bool) (c : Σ₀) :
    ContDiffOn ℝ ∞ (oldD j c) (closed c.start (c.τ i) (c.a i)) :=
  c.w.ch.dz_smooth.clm_apply contDiffOn_const

theorem oldD_eq (j : Bool) (c : Σ₀) (k : Slot) :
    EqOn (fun z => oldD j c z k)
      (Mixed.Row.obs i c.U (PlaneRays.X c.U i) (stateRow j k))
      (past c.start (c.τ i) (c.a i)) := by
  intro z hz
  have hf : DifferentiableAt ℝ (pulled c.U (PlaneRays.X c.U i)) z := by
    have h₁ : ContDiffAt ℝ ∞ c.w.ch.state z :=
      c.w.ch.value.smooth.contDiffAt (inside_closed hz)
    have h₂ : c.w.ch.state =ᶠ[𝓝 z] pulled c.U (PlaneRays.X c.U i) :=
      eventually_of_mem ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz)
        (fun _ hw => c.w.ch.value.eq hw)
    exact (h₁.congr_of_eventuallyEq h₂.symm).differentiableAt (by simp)
  have he := fderiv_comp z (coord k).differentiableAt hf
  rw [(coord k).fderiv] at he
  dsimp only [oldD]
  rw [c.w.ch.in_past hz]
  have hh := DFunLike.congr_fun he (axis j)
  cases j <;> exact hh.symm

theorem oldD_jets (n : ℕ) (j : Bool) :
    PlaneJets 𝓕 original n (oldD j) := by
  have hf : PlaneJets 𝓕 original n (fun c z k => oldD j c z k) := by
    apply PlaneJets.pi
    intro k
    exact old_plain n (stateRow j k)
      (fun c => (coord k).contDiff.comp_contDiffOn (oldD_smooth j c))
      (fun c => oldD_eq j c k)
  exact hf.linear (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Slot => ℝ)).symm.toContinuousLinearMap

theorem state_jets (n : ℕ) :
    PlaneJets 𝓕 original n (fun c : Σ₀ => c.w.ch.state) := by
  have hr (c : Σ₀) : ContDiffAt ℝ ∞ c.w.ch.state (original c) :=
    c.w.ch.value.smooth.contDiffAt (inside_closed (original_box c))
  have hv : Uniform 𝓕 (fun c : Σ₀ => c.w.ch.state (original c)) :=
    Uniform.tendsto (Sample.tend_Z (i := i) (ρ := ρ) (L := L) (B := B))
  cases n with
  | zero => exact PlaneJets.zero hr hv
  | succ n =>
    refine PlaneJets.step hr hv ?_
    intro j
    apply (oldD_jets (i := i) (ρ := ρ) (L := L) (B := B) n j).congr
    intro c
    filter_upwards [original_open c] with z hz
    exact DFunLike.congr_fun (fderivWithin_of_mem_nhds (𝕜 := ℝ) (f := c.w.ch.state)
      (inside_closed hz)) (axis j)

/-- The two components of the old pressure gradient. -/
def rate (j : Bool) (c : Σ₀) (z : Point) := (denom i c.ε)⁻¹ * oldD j c z p

theorem rate_jets (n : ℕ) (j : Bool) :
    PlaneJets 𝓕 original n (rate j) := by
  apply old_scaled n (stateRow j p) (f := fun c z => oldD j c z p)
      (w := fun c => (denom i c.ε)⁻¹) (D := |slope i|⁻¹)
      (fun c => (coord p).contDiff.comp_contDiffOn (oldD_smooth j c))
      (fun c => oldD_eq j c p)
  intro c
  have hs : Mixed.Row.scale 3 c.ε (stateRow j p) ≤ c.ε := by
    cases j with
    | true => exact le_rfl
    | false =>
      change c.ε^3 ≤ c.ε
      simpa using pow_le_pow_of_le_one c.pos.le c.small (by decide : 1 ≤ 3)
  refine (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans_eq ?_
  rw [denom,abs_inv,abs_mul,abs_of_pos c.pos,mul_inv,mul_right_comm,inv_mul_cancel₀ c.pos.ne',
    one_mul]

theorem rate_b (c : Σ₀) {z : Point} (hz : z ∈ closed c.start (c.τ i) (c.a i)) :
    rate true c z = c.w.μ z := c.w.P.mu_row c.w.ch _ hz

theorem rate_t (c : Σ₀) {z : Point} (hz : z ∈ outgoing (Ioc c.start (c.τ i)) c.R) :
    rate false c (c.w.H z) = c.w.σ z := by
  change row (denom i c.ε) (c.w.ch.dz (c.w.H z) (1,0)) = _
  rw [c.w.ch.state_time c.w.domain c.w.ne (c.w.maps hz)]
  rfl

theorem inv_slope_jets (n : ℕ) :
    PlaneJets 𝓕 original n (fun c : Σ₀ => fun z => (c.w.μ z)⁻¹) := by
  have hb : PlaneJets 𝓕 original n (fun c : Σ₀ => c.w.μ) := by
    apply (rate_jets (i := i) (ρ := ρ) (L := L) (B := B) n true).congr
    intro c
    filter_upwards [original_open c] with z hz
    exact rate_b c ⟨Ioo_subset_Ioc_self hz.1,hz.2⟩
  exact hb.compact (G := fun x => x⁻¹) (isCompact_Icc (a := (1:ℝ)/2) (b := 3/2))
    (fun c => ⟨(c.w.μ_bounds c.box).1.le,(c.w.μ_bounds c.box).2.le⟩)
    (fun z hz => contDiffAt_id.inv (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hz.1).ne')

theorem spacing_jets (n : ℕ) :
    PlaneJets 𝓕 original n (fun c : Σ₀ => c.w.ch.position 1 0) := by
  refine old_plain n .spacing (fun c => c.w.ch.trajectory.smooth 1 0) ?_
  intro c z hz
  exact c.w.ch.trajectory.eq 1 0 hz

theorem weak_jets (n : ℕ) :
    PlaneJets 𝓕 original n (fun c : Σ₀ => c.weak) := by
  apply PlaneJets.pi
  intro j
  refine old_plain n (.weak j)
    (fun c => contDiffOn_pi.mp c.w.ch.other.smooth j) ?_
  intro c z hz
  exact congrFun (c.w.ch.other.eq hz) j

theorem weak_limit :
    Tendsto (fun c : Σ₀ => c.weak (original c)) 𝓕 (𝓝 0) := by
  have h := (Sample.amplitude (i := i) (ρ := ρ) (L := L) (B := B)).smul Sample.tend_W
  rw [zero_smul] at h
  refine h.congr' (Eventually.of_forall fun c => ?_)
  exact smul_inv_smul₀ c.pos.ne' _

def oldResidual (c : Σ₀) (z : Point) :=
  regular i (row (slope i)) (c.w.ch.state z,c.weak z)

theorem residual_jets (n : ℕ) :
    PlaneJets 𝓕 original n (oldResidual (i := i) (ρ := ρ) (L := L) (B := B)) := by
  have hg := (state_jets (i := i) (ρ := ρ) (L := L) (B := B) n).prod (weak_jets n)
  have ht : Tendsto (fun c : Σ₀ => (c.w.ch.state (original c),c.weak (original c)))
      𝓕 (𝓝 (rest,0)) :=
    (Sample.tend_Z (i := i) (ρ := ρ) (L := L) (B := B)).prodMk_nhds weak_limit
  refine hg.smooth (G := regular i (row (slope i))) ht
    (regular_smooth rest_oblique (row_ne i rest_oblique.1 (slope_ne i))) ?_
  intro c
  have hu := c.w.state_domain c.box
  exact regular_smooth hu (row_ne i hu.1 (slope_ne i))

end MHDFourCusp.Terminal.EntranceCell.Dilation
end
