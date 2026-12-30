import MHDFourCusp.TiltedMovingCoefficient
import MHDFourCusp.TiltedMovingWaveRange
import MHDFourCusp.TiltedMovingCurve
import MHDFourCusp.TiltedMovingAngular

/-!
# The exact Cartesian gradient pole along the minimizing pressure label

Every quantity is evaluated for the given development, its prescribed
contact surface, and the tilted chart of this angle. Terminal values
are the one-sided traces of that same pressure field.
-/
set_option autoImplicit false
set_option maxHeartbeats 6600000
set_option maxRecDepth 10000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open PressureRows (Chart Args db)
open CartesianEnergy (perturbedProblem)
open Collar (fixedEigen)
open Roof (follow)
open scoped ContDiff

namespace Wave

theorem family_column {i : Family} {x : Args} (hu : x.1 ∈ Ω)
    (reg : (fixedEigen i).Regular x)
    (simple : LinearMap.ker ((fixedEigen i).M x).toLinearMap =
      Submodule.span ℝ ({(fixedEigen i).vector x} : Set State))
    (sgn : 0 < i.sign * relative (fixedEigen i) x)
    (gap : 0 < i.branch * ((relative (fixedEigen i) x)^2 - alfvenSq (unit x.2) x.1)) :
    let r := physicalColumn i x
    let n := unit x.2
    let U := x.1
    let c := homogeneous (fixedEigen i) U n
    let w := c - velocity n U
    let b := magnetic n U
    let d := b^2 / rho U
    0 < i.sign * w ∧ 0 < i.branch * (w^2-d) ∧
    symbol U n r = c • r ∧
    (∀ v : State, symbol U n v = c • v → ∃ t : ℝ, t • r = v) ∧
    r p = gamma * U p ∧ velocity n r = w ∧ magnetic n r = 0 ∧ r S = 0 ∧
    ∀ j, r (mag j) = w^2/(w^2-d)*(U (mag j)-b*n j) ∧
      r (v j) = w*n j + (-(b*w))/(rho U*(w^2-d))*(U (mag j)-b*n j) := by
  intro r n U c w b d
  exact ⟨sgn,gap,column_eigen reg,column_simple hu simple,
    rotated_column hu (unit_length x.2) (column_eigen reg) (w := w) rfl
      (right_ne_zero_of_mul sgn.ne') (right_ne_zero_of_mul gap.ne') (column_pressure reg)⟩

end Wave

variable {ε k : ℝ}

/-- At a minimum the remaining velocity correction to the physical
longitude vanishes along the whole tangent space. -/
theorem Budget.pressure_at_min (w : Budget) (i : Family) (hk : 0 < k) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ r c A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      0 < t₀ → 0 < r → a 0 = -r → b 0 = r →
      (∀ j : Fin 2, a j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
      Source u q₀ t₀ ε c k A a b →
      ∀ z, let F := follow T h.label h.field z
           let x := pressureArgs F
           F.2.1.1 = 0 → (fixedEigen i).Regular x → IsLocalMin T z →
           angularGradient (fun y => PressureRows.label (Y y)) z = x.2 ∧
           Wave.residue i x (angularGradient T z) db p =
             -(gamma*x.1 p) / (Wave.length x.2 * Wave.derivative i x) := by
  filter_upwards [w.profile_jet i hk] with ε jet
  intro ξ u q₀ a b t₀ κ r c A T Y h started hr left right lo up src z F x zero reg min
  obtain ⟨label,time,_,_,_,_,pos⟩ := jet h started hr left right lo up src
  have slope := min.hasFDerivAt_eq_zero ((time.differentiable (by decide)) z).hasFDerivAt
  have gradient : angularGradient T z = 0 := by funext j; simp [angularGradient,slope]
  have row := h.position_contact_deriv started (time.differentiable (by decide))
    (label.differentiable (by decide)) z (pos _ (h.label_inside z)) zero
  refine ⟨?_,by rw [gradient]; exact Wave.pressure_coefficient reg⟩
  funext j
  change fderiv ℝ (fun y => PressureRows.label (Y y)) z (Pi.single j 1) = F.2.1.2 j
  rw [row,slope]
  fin_cases j <;> simp [Pi.single_apply] <;> rfl

theorem Budget.pole_law (w : Budget) (i : Family) (hk : 0 < k) (M₀ : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ r c A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      0 < t₀ → 0 < r → a 0 = -r → b 0 = r →
      (∀ j : Fin 2, a j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
      Source u q₀ t₀ ε c k A a b → q₀.e = (fixedEigen i).scaled ε →
      (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ M₀*ε) →
      ∀ z, let d := h.trial z
           let y := h.center z
           let F := follow T h.label h.field z
           let x := pressureArgs F
           let W := angularGradient T z
           x.1 ∈ Ω ∧ (fixedEigen i).Regular x ∧
           LinearMap.ker ((fixedEigen i).M x).toLinearMap =
             Submodule.span ℝ ({(fixedEigen i).vector x} : Set State) ∧
           0 < i.sign * Wave.relative (fixedEigen i) x ∧
           0 < i.branch * ((Wave.relative (fixedEigen i) x)^2 - Wave.alfvenSq (Wave.unit x.2) x.1) ∧
           1/2 < Wave.numerator i x W ∧ Wave.numerator i x W < 3/2 ∧
           Wave.derivative i x ≠ 0 ∧
           (IsLocalMin T z →
             angularGradient (fun y => PressureRows.label (Y y)) z = x.2 ∧
             Wave.residue i x W db p = -(gamma*x.1 p) / (Wave.length x.2 * Wave.derivative i x)) ∧
           ∃ (M : ℝ → ℝ) (rate : ℝ),
             let path := movingRay d.q d.F y M
             clockFactor i*ε ≤ rate ∧ rate ≤ fastFactor i*ε ∧
             Wave.numerator i x W * (-rate) =
               Wave.amplitude ε i x * (Wave.length x.2 * Wave.derivative i x) ∧
             Tendsto M (𝓝[<] T z) (𝓝 (h.label z)) ∧
             (∀ s ∈ Ico 0 (T z),
               Tube.Minimizes (normalSpacing d.q d.F y s) r (M s) ∧
               path s ∈ u.dom ∧ Cartesian.time 2 (path s) = t₀+s) ∧
             (∀ᶠ s in 𝓝[<] T z, |M s| ≤ r/2 ∧ ∀ l,
               Tube.Minimizes (normalSpacing d.q d.F y s) r l → l = M s) ∧
             Tendsto path (𝓝[<] T z) (𝓝 (Y z)) ∧
             Tendsto (u.sol ∘ path) (𝓝[<] T z) (𝓝 x.1) ∧
             Tendsto (fun s => normalSpacing d.q d.F y s (M s)/(T z-s))
               (𝓝[<] T z) (𝓝 rate) ∧
             Tendsto (fun s => (t₀+T z-Cartesian.time 2 (path s)) • fderiv ℝ u.sol (path s))
               (𝓝[<] T z) (𝓝 (Wave.residue i x W)) := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,w.moving_curve i hk,w.end_arguments i M₀,
    w.time_c1 i,w.terminal_identity i hk,Wave.nearby i M₀,w.pressure_at_min i hk]
    with ε he curve arguments clock identity near minimum
  intro ξ u q₀ a b t₀ κ r c A T Y h started hr left right lo up src row entry z d y F x W
  obtain ⟨zero,close⟩ := arguments h started src entry z
  have price := (clock h lo up).2.2.1 z
  obtain ⟨safe,reg,simple,sgn,gap,fac,cap⟩ := near x W close (Wave.gradient_le he h.small price)
  have pos : 0 < groupFactor d.q.e x W := by
    rw [d.row,row]
    exact lt_trans (by norm_num : (0:ℝ) < 1/2) fac
  obtain ⟨X,Z,R,D,v,M,tr,diff,read,lim,run,unique,point,stateLimit,spacing,pole⟩ :=
    curve h started hr left right src z
  have law := identity h started hr left right lo up src z tr diff
  have fall : (v y).2.1.1 < 0 :=
    neg_pos.mp ((mul_pos (clockFactor_pos i) he.1).trans_le (diff.rate y).1)
  have actual : Z y = F := read
  have reg' : (fixedEigen i).Regular (pressureArgs (Z y)) := by rw [actual]; exact reg
  have pos' : 0 < groupFactor d.q.e (pressureArgs (Z y)) W := by rw [actual]; exact pos
  have safe' : (Z y).1 ∈ Ω := by rw [actual]; exact safe
  obtain ⟨_,id,ne,eq⟩ := Wave.physical_coefficient (d.row.trans row) safe' reg' pos' fall law
  rw [eq] at pole
  rw [actual] at id ne pole stateLimit
  rw [Wave.group_factor reg.speed] at fac cap
  refine ⟨safe,reg,simple,sgn,gap,fac,cap,ne,
    minimum h started hr left right lo up src z zero reg,M,-(v y).2.1.1,?_⟩
  intro path
  have stop : T z = d.T := (h.stop z).symm.trans (h.time z)
  rw [stop,neg_neg]
  rw [stop] at pole
  exact ⟨(diff.rate y).1,(diff.rate y).2,id,lim,run,unique,point,stateLimit,spacing,pole⟩

#print axioms Wave.family_column
#print axioms Budget.pressure_at_min
#print axioms Budget.pole_law
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
