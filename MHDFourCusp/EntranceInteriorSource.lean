import MHDFourCusp.EntranceInteriorTestMaps

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis D dy clockChange)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

/-- Uniform homogeneous bound for the actual interior row vectors,
tested by any compatible frozen output map. This isolates a common
source estimate before state, rough, and geometric pairings. -/
theorem entrance_interior_homogeneous_source
    {G₀ : Type} [NormedAddCommGroup G₀] [NormedSpace ℝ G₀]
    (e : Eigen) (N : ℕ) (U : ℝ) {K : Set Q}
    (hKC : IsCompact K) (hU : 1 ≤ U)
    (hrK : ∀ z ∈ K, (symbols e).RegularAt z) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
    ∀ (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
      (x : Point) (α : Word) (m ε G Γ : ℝ) (out un : Rows →L[ℝ] G₀),
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let zN := LowerMatrix.normalized ε ∘ z
    let a := fun y (i : Axis) => t y * D (dy i) g y
    0 < m → m ≤ q.J p → q.J p ≤ 1 →
    0 < ε → ε ≤ 1 → q.e = e.scaled ε →
    zN x ∈ K → α.length ≤ N → 1 ≤ power α →
    (∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y) →
    PressureWord.Smooth q p →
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
    let P := entrancePressureOperator q t d₀ g
    let E := out (-(g x • interior 2 α P (gradient z) x))
    let S := pulledScaledSize q F ε N m x
    m ^ (power α-3/5) * (Real.sqrt (q.J p) * ‖E‖) ≤ G * ‖un‖ * Γ * C₀ * S := by
  let P₀ := ∑ ν : ClockBranch, ‖clockMaskCLM ν‖
  have hP₀ : 0 ≤ P₀ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hUpos : 0 ≤ U := zero_le_one.trans hU
  obtain ⟨C,hC,hComp⟩ := composition N N hKC (zero_le_one.trans hU)
    (fun z hz => op_smooth (hrK z hz))
  let C₀ := 4 * ((2:ℝ)^N * ((2:ℝ)^N * ((C*P₀)*U)))
  refine ⟨C₀,by dsimp [C₀]; positivity,?_⟩
  intro q t d₀ g x α m ε G Γ out un F p z zN a hm hmin hJ he he₁ heq hnK
    hN hp hi h hs hg ha hr hLow hΓ hClock hG hGeom hState P E S
  let J := q.J p
  let T := S / (ε * Real.sqrt J)
  let r := m ^ (power α - 3/5)
  have hm₁ := hmin.trans hJ
  have hT : 0 ≤ T := div_nonneg (Real.sqrt_nonneg _) (mul_nonneg he.le (Real.sqrt_nonneg _))
  have hG₀ := (abs_nonneg _).trans hG
  have hzn := (LowerMatrix.normalized_smooth ε).contDiffAt.comp x hs
  have hzt := normalized_state_tame q F x N m ε U hm hmin hJ he he₁ hU hs hLow
  have hAt : Tame N m T C (operator e ∘ zN) x :=
    fun β hβ => hComp hm hm₁ hT hzn hnK hzt β hβ hβ
  have hYt := tame_const_scale zN x N m T U ε hm he.le hzn hzt
  let Y := fun y => ε • zN y
  let B := tiltedCoeff e ∘ (fun y => (zN y,g y,a y) : Point → InterceptParam)
  let f := interior 2 α B (gradient Y) x
  have hraw := tilted_interior_clock_bound e zN g a Y x α N m T (ε*U) C P₀ Γ
    hm hm₁ hT (mul_nonneg he.le (zero_le_one.trans hU)) hC hP₀ hΓ hN hp
    hg hi.self_of_nhds.1 ha ((op_smooth (hrK _ hnK)).comp x hzn)
    (hzn.const_smul ε) hAt hYt
    (fun ν => Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ ν)) hClock
  have hraw' : r * ‖f‖ ≤ Γ * C₀ * (ε*T) := hraw.trans_eq (by dsimp [C₀]; ring)
  have hEq := entrance_interior_normalized_test q e out un t d₀ g x α ε he hGeom hState heq
    h hs hg hi.self_of_nhds.1 ha hr
  have heq' : E = -(g x • un f) := by
    change out (-(g x • interior 2 α P (gradient z) x)) = _
    rw [map_neg,map_smul,hEq] <;> rfl
  have hE : ‖E‖ ≤ (G * ‖un‖) * ‖f‖ := by
    rw [heq',norm_neg,norm_smul,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul hG (un.le_opNorm f) (norm_nonneg _) hG₀
  have hJT : Real.sqrt J * (ε*T) = S := by
    have hv := Real.sqrt_ne_zero'.mpr (hm.trans_le hmin)
    dsimp [T]
    field_simp [he.ne',hv] <;> ring
  have hpaid : r * (Real.sqrt J * ‖E‖) ≤ G*‖un‖*Γ*C₀*S := calc
    _ ≤ r * (Real.sqrt J * ((G*‖un‖)*‖f‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (Real.sqrt_nonneg _)) (Real.rpow_nonneg hm.le _)
    _ = (G*‖un‖*Real.sqrt J) * (r*‖f‖) := by ring
    _ ≤ (G*‖un‖*Real.sqrt J) * (Γ*C₀*(ε*T)) :=
      mul_le_mul_of_nonneg_left hraw' (by positivity)
    _ = (G*‖un‖*Γ*C₀)*(Real.sqrt J*(ε*T)) := by ring
    _ = _ := by rw [hJT]
  exact hpaid

end MHDFourCusp.MHD.PressureWord.Top

#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_interior_homogeneous_source
