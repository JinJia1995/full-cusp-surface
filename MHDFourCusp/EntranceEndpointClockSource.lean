import MHDFourCusp.EntranceEndpointClockBound
import MHDFourCusp.EntranceEndpointClockSplit
import MHDFourCusp.EntranceTimeInterceptActual

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2800000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis D dy clockChange)
open Divergence (dt)
open scoped ContDiff

/-- The same actual endpoint clock remainder, before pairing,
applies to all three frozen output vectors. -/
theorem entrance_endpoint_clock_homogeneous_source
    (e : Eigen) (N : ℕ) (U : ℝ) {K : Set Q}
    (hKC : IsCompact K) (hU : 1 ≤ U)
    (hrK : ∀ z ∈ K, (symbols e).RegularAt z) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
    ∀ (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
      (x : Point) (α : Word) (m ε G Γ : ℝ) (out un : Rows →L[ℝ] TestBlock),
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let zN := LowerMatrix.normalized ε ∘ z
    let a := fun y (i : Axis) => t y * D (dy i) g y
    0 < m → m ≤ q.J p → q.J p ≤ 1 →
    0 < ε → ε ≤ 1 → q.e = e.scaled ε →
    zN x ∈ K → 1 ≤ N → α.length ≤ N → 1 ≤ power α →
    (∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y) →
    ContDiffAt ℝ ∞ z x → ContDiffAt ℝ ∞ g x →
    (∀ i, ContDiffAt ℝ ∞ (fun y => a y i) x) →
    (∀ᶠ y in 𝓝 x, (symbols e).RegularAt (zN y)) →
    (∀ β : Word, β.length ≤ N → 2*β.length ≤ N+1 →
      m ^ low β * ‖jet β zN x‖ ≤ U) →
    0 ≤ Γ →
    (∀ (ν : ClockBranch) (β : Word), β.length ≤ N →
      ‖jet β (clockScalar (F := Grad Q →L[ℝ] Rows)
        (fun y => clockWeight (g y) (a y) ν)) x‖ ≤ Γ) →
    |g x| ≤ G →
    (∀ v, out (scaleRows ε 1 v) = ε • un v) →
    (∀ v, out (scaleRows 1 ε⁻¹ v) = un v) →
    let O := operator q.e ∘ z
    let b := fun y => physicalTiltedArrayCLM (g y) (a y) (gradient z x)
    let E := g x • out (interior 0 α O b x)
    let S := pulledScaledSize q F ε N m x
    m ^ (power α-3/5) * (Real.sqrt (q.J p) * ‖E‖) ≤ G * ‖un‖ * Γ*C₀*S := by
  let P := ∑ ν : ClockBranch, ‖clockMaskCLM ν‖
  have hP : 0 ≤ P := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hU₀ := zero_le_one.trans hU
  obtain ⟨C,hC,hComp⟩ := composition N N hKC hU₀ (fun z hz => op_smooth (hrK z hz))
  let C₀ := 4 * (2:ℝ)^N * (C*P*U)
  refine ⟨C₀,by dsimp only [C₀]; positivity,?_⟩
  intro q t d₀ g x α m ε G Γ out un F p z zN a hm hmin hJ he he₁ heq hK
    hN₀ hN hp hi hz hg ha hr hLow hΓ hClock hG hGeom hState O b E S
  let J := q.J p
  let T := S/(ε*Real.sqrt J)
  let R := fun ν y => un (operator e (zN y) (clockMaskCLM ν (gradientUnits ε (gradient z x))))
  let l := fun ν y => clockWeight (g y) (a y) ν
  let err := ∑ ν : ClockBranch, lowerClock (l ν) α (R ν) x
  have hJp : 0 < J := hm.trans_le hmin
  have hn := hi.self_of_nhds.1
  have hT : 0 ≤ T := div_nonneg (Real.sqrt_nonneg _) (mul_nonneg he.le (Real.sqrt_nonneg _))
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hG₀ := (abs_nonneg _).trans hG
  have hξ := gradient_units_endpoint_budget q F x N m ε U hm hJp.le hJ he he₁ hU
    hN₀ hz hLow
  have hsz : ContDiffAt ℝ ∞ zN x := (LowerMatrix.normalized_smooth ε).contDiffAt.comp x hz
  have hO : ContDiffAt ℝ ∞ (operator e ∘ zN) x := (op_smooth (hrK _ hK)).comp x hsz
  have hTame := normalized_state_tame q F x N m ε U hm hmin hJ he he₁ hU hz hLow
  have hOT : Tame N m T C (operator e ∘ zN) x :=
    fun β hβ => hComp hm (hmin.trans hJ) hT hsz hK hTame β hβ hβ
  have nonzeroSpace : Nontrivial (Grad Q →L[ℝ] Rows) := by
    let p₀ : Q →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ PressureRows.Slopes).comp
      ((ContinuousLinearMap.fst ℝ (ℝ × PressureRows.Slopes) H).comp
        (ContinuousLinearMap.snd ℝ State ((ℝ × PressureRows.Slopes) × H)))
    let p₁ : Grad Q →L[ℝ] ℝ := p₀.comp (ContinuousLinearMap.proj (none : Index))
    let p₂ : Grad Q →L[ℝ] Rows := p₁.prod 0
    let w₀ : Grad Q := fun _ => (0,(1,0),0)
    refine ⟨⟨p₂,0,?_⟩⟩
    intro h
    have h' := congrArg (fun p : Grad Q →L[ℝ] Rows => (p w₀).1) h
    change (1:ℝ) = 0 at h'
    exact one_ne_zero h'
  letI := nonzeroSpace
  have hCl (ν : ClockBranch) (β : Word) (hβ : β.length ≤ N) :
      ‖jet β (clockScalar (F := TestBlock) (l ν)) x‖ ≤ Γ :=
    (clockScalar_jet_norm_le (G := Grad Q →L[ℝ] Rows) (l ν) x β
      (clockWeight_smooth g a x hg hn ha ν)).trans (hClock ν β hβ)
  have hMask (ν : ClockBranch) : ‖clockMaskCLM ν‖ ≤ P :=
    Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ ν)
  have hErr := endpoint_lower_clock_bound (un) (operator e ∘ zN)
    (gradientUnits ε (gradient z x)) l x α N m J ε U C P Γ S hm (hmin.trans hJ) hJp
    he hU hC hP hΓ hS hN hp hO hOT hξ.1 hξ.2 hMask hCl
  have hErr' : m ^ (power α-3/5) * (Real.sqrt J * ‖err‖) ≤ ‖un‖ * Γ*C₀*S :=
    hErr.trans_eq (by dsimp only [C₀]; ring)
  have hE : E = g x • err := by
    change g x • out (interior 0 α O b x) = _
    rw [entrance_endpoint_clock_exact_test q e t d₀ g x α ε out un hGeom hState he.ne' heq hz hg hn ha hr]
  have hEp : m ^ (power α-3/5) * (Real.sqrt J * ‖E‖) ≤ G * ‖un‖ * Γ*C₀*S := by
    rw [hE,norm_smul,Real.norm_eq_abs]
    calc
      _ = |g x| * (m ^ (power α-3/5) * (Real.sqrt J * ‖err‖)) := by ring
      _ ≤ G * (‖un‖*Γ*C₀*S) :=
        mul_le_mul hG hErr' (by positivity) hG₀
      _ = _ := by ring
  exact hEp

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.entrance_endpoint_clock_homogeneous_source
