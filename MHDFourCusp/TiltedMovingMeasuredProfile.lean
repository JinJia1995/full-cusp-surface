import MHDFourCusp.TiltedMovingIncoming
import MHDFourCusp.TiltedMovingConstants
import MHDFourCusp.TiltedMovingMagnified
import MHDFourCusp.TiltedMovingMeasured

/-!
# Incoming asymptotics on an actual measured cell

A single physical trial determines the terminal state, the two
derivatives of the spacing, and the first state derivative. The
fixed-column trace, both inner profiles and the complete Cartesian
residue share these constants, the minimizing label and the given
development. No family of separate limiting solutions occurs.
-/
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 11800
set_option synthInstance.maxHeartbeats 190000
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology MHD MHD.Pressure Regional ClockVariation
open FullBoundary (Development)
open FullCover (Angles)
open FullAtlas (event)
open MHD.CartesianEnergy (perturbedProblem)
open MHD.Linearized (timingData)
open MHD.PressureRows (db)
open MHD.PressureWord.Top.Joint.Fiber
open MHD.PressureWord.Top.Joint.Collar (fixedEigen)
open CubeTrace (signedRealCubeRoot)
open scoped ContDiff

theorem measured_profile (i : Family) (v : Budget) (ρ L M : ℝ) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {R δ κ K H V G Y Z J Λ A W X L₀ : ℝ} {n q n₀ : ℕ}
        {B : PressureEnergy.Box} {τ a x : Family → ℝ} {U : PlaneRays.Profile}
        {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
        {w : Reference ε 1 R U τ a x i} {l b : Strip.Point 2} {d r : ℝ}
        {S : Angles → ℝ} {P : Angles → Divergence.Point}
        (h : CenteredPencil u (chart u w ρ) B.start i ε d v l b S P),
        HighCell n q ρ δ L κ M K H V G Y Z J Λ n₀ A W X B u w →
        Dilation.Measured B (chart u w ρ) w 13 L₀ →
        0 < B.start → 0 < r → Icc l b ⊆ Icc B.lo B.hi → l 0 = -r → b 0 = r →
        (∀ j : Fin 2, l j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
        ∀ z : Angles,
        let x := pressureArgs (h.terminalState z)
        let k := (timingData i).curvature/4
        let e := fixedEigen i
        let T := B.start+S z
        let X := PressureRows.label (P z)
        let W := angularGradient S z
        let F := h.FStar z
        let β := h.betaStar z
        let d := h.dStar z
        x.1 ∈ Ω ∧ e.Regular x ∧
        LinearMap.ker (e.M x).toLinearMap = Submodule.span ℝ ({e.vector x} : Set State) ∧
        0 < i.sign * Wave.relative e x ∧
        0 < i.branch * ((Wave.relative e x)^2 - Wave.alfvenSq (Wave.unit x.2) x.1) ∧
        1/2 < Wave.numerator i x W ∧ Wave.numerator i x W < 3/2 ∧
        Wave.derivative i x ≠ 0 ∧
        Wave.numerator i x W * (-d) = Wave.amplitude ε i x * (Wave.length x.2 * Wave.derivative i x) ∧
        MHD.PressureWord.Top.Joint.clockFactor i*ε ≤ d ∧
        d ≤ MHD.PressureWord.Top.Joint.fastFactor i*ε ∧
        k/6 ≤ β ∧ β ≤ (v.B₀+2)/6 ∧
        F = ε • e.vector x ∧ (chart u w ρ).e.ℓ F = 1 ∧
        ε ≤ ‖e.ℓ‖*‖F‖ ∧ ‖F‖ ≤ D*ε ∧
        (∀ x' : ℝ, |x'-X| < columnWidth k v.Δ*ε^6 →
          (∀ t ∈ Ico 0 T, event t x' z ∈ u.dom) ∧
          Tendsto (fun t => u.sol (event t x' z)) (𝓝[<] T) (𝓝 (physicalTrace u T z x')) ∧
          ‖physicalTrace u T z x' - x.1 -
            ((β^((1:ℝ)/3))⁻¹ * signedRealCubeRoot (x'-X)) • F‖ ≤
            C*ε*|x'-X|^(2/3:ℝ)) ∧
        ∃ m : ℝ → ℝ,
          let xc := fun t => h.longitudeAt z t (m t)
          let path := fun t => event t (xc t) z
          let σ := Zoom.scale d T
          let label := Zoom.label m d T
          let active := fun t s => h.physicalPoint z t (label t s)
          Tendsto m (𝓝[<] T) (𝓝 (h.label z)) ∧
          (∀ t ∈ Ico B.start T,
            Tube.Minimizes (h.spacingAt z t) r (m t) ∧ path t ∈ u.dom) ∧
          (∀ᶠ t in 𝓝[<] T, |m t| ≤ r/2 ∧ ∀ c,
            Tube.Minimizes (h.spacingAt z t) r c → c = m t) ∧
          Tendsto xc (𝓝[<] T) (𝓝 X) ∧
          Tendsto (u.sol ∘ path) (𝓝[<] T) (𝓝 x.1) ∧
          Tendsto (fun t => h.spacingAt z t (m t)/(T-t)) (𝓝[<] T) (𝓝 d) ∧
          Tendsto (fun t => (T-t) • fderiv ℝ u.sol (path t))
            (𝓝[<] T) (𝓝 (Wave.residue i x W)) ∧
          (IsLocalMin S z →
            angularGradient (fun y => PressureRows.label (P y)) z = x.2 ∧
            Tendsto (fun t => (T-t) * (fderiv ℝ u.sol (path t) db p))
              (𝓝[<] T) (𝓝 (-(gamma*x.1 p)/(Wave.length x.2 * Wave.derivative i x)))) ∧
          ∀ R > (0:ℝ),
            (∀ᶠ t in 𝓝[<] T, ∀ s ∈ Icc (-R) R, active t s ∈ u.dom) ∧
            TendstoUniformlyOn (fun t s => h.spacingAt z t (label t s) / (σ t)^2)
              (fun s => 1+3*β*s^2) (𝓝[<] T) (Icc (-R) R) ∧
            TendstoUniformlyOn
              (fun t s => (h.longitudeAt z t (label t s)-xc t)/(σ t)^3)
              (fun s => s+β*s^3) (𝓝[<] T) (Icc (-R) R) ∧
            TendstoUniformlyOn (fun t s => (σ t)⁻¹ • (u.sol (active t s)-u.sol (path t)))
              (fun s => s • F) (𝓝[<] T) (Icc (-R) R) := by
  have fee : ∀ᶠ ε : ℝ in 𝓝 0, Leading.shift i L ρ * ε < i.k/2 :=
    (show ContinuousAt (fun r : ℝ => Leading.shift i L ρ * r) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using half_pos i.k_pos)
  have hk : 0 < (timingData i).curvature/4 := div_pos (timingData i).curvature_pos (by norm_num)
  obtain ⟨C,D,hC,hD,constants⟩ := v.constants i hk (firstCost i L ρ M)
  obtain ⟨B₀,_,price⟩ := v.field_bounds i
  refine ⟨C,D,hC,hD,?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,fee.filter_mono nhdsWithin_le_nhds,constants,
    v.incoming i hk (firstCost i L ρ M),price,v.time_c1 i] with ε he small trace pole bound clock
  intro R δ κ K H V G Y Z J Λ A W X L₀ n q n₀ B τ a x U ξ u w l b d r S P h cell low
    started hr sub left right lo up z arg k e time place slope F β rate
  have src := (cell.fixed_source ⟨he.1,he.2.le⟩ small.le low).restrict sub
  have start := left_mem_Icc.mpr B.time
  have entry (y : Icc l b) := (cell.points B.start start y (sub y.property)).first
  obtain ⟨safe,reg,simple,sgn,gap,num,cap,ne,fast,slow,law,
      m,lim,run,unique,lon,val,spacing,gradient,minimum⟩ :=
    pole h started hr left right lo up src rfl entry z
  obtain ⟨lower,upper,col,norm,loF,hiF,profile⟩ := trace h started hr left right lo up src rfl entry z
  refine ⟨safe,reg,simple,sgn,gap,num,cap,ne,law,fast,slow,lower,upper,col,norm,loF,hiF,profile,m,?_⟩
  intro xc path σ label active
  refine ⟨lim,run,unique,lon,val,spacing,gradient,minimum,?_⟩
  intro R' hR
  have pay := bound h started hr left right lo up
  have pos := (mul_pos (MHD.PressureWord.Top.Joint.clockFactor_pos i) he.1).trans_le fast
  exact h.scaled_profile started hR hr left right (clock h lo up).1.continuous pos lim
    (fun t ht => (run t ht).1) spacing (fun y hy => (pay y hy).1)
    (fun y hy j hj => (pay y hy).2 j (hj.trans (by decide)))

#print axioms measured_profile
end MHDFourCusp.Terminal.EntranceCell
end
