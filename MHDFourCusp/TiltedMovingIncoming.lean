import MHDFourCusp.TiltedMovingAbsolute

/-!
# The physical coefficient law with no coordinate substitutions left

Time, position and the full time-space Jacobian below are evaluated
on a physical Cartesian event at the prescribed torus angle. The
same curve and same limit apply to the pressure component at a
minimum of the contact time.
-/
set_option autoImplicit false
set_option maxHeartbeats 6300000
set_option maxRecDepth 10200
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open FullAtlas (event)
open PressureRows (Chart Args db)
open CartesianEnergy (perturbedProblem)
open Collar (fixedEigen)
open Roof (follow)
open scoped ContDiff

variable {ε k : ℝ}

theorem Budget.incoming (w : Budget) (i : Family) (hk : 0 < k) (M₀ : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ r c A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      0 < t₀ → 0 < r → a 0 = -r → b 0 = r →
      (∀ j : Fin 2, a j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
      Source u q₀ t₀ ε c k A a b → q₀.e = (fixedEigen i).scaled ε →
      (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ M₀*ε) →
      ∀ z, let x := pressureArgs (h.terminalState z)
           let W := angularGradient T z
           let τ := t₀+T z
           let X := PressureRows.label (Y z)
           x.1 ∈ Ω ∧ (fixedEigen i).Regular x ∧
           LinearMap.ker ((fixedEigen i).M x).toLinearMap =
             Submodule.span ℝ ({(fixedEigen i).vector x} : Set State) ∧
           0 < i.sign * Wave.relative (fixedEigen i) x ∧
           0 < i.branch * ((Wave.relative (fixedEigen i) x)^2 - Wave.alfvenSq (Wave.unit x.2) x.1) ∧
           1/2 < Wave.numerator i x W ∧ Wave.numerator i x W < 3/2 ∧
           Wave.derivative i x ≠ 0 ∧
           clockFactor i*ε ≤ h.dStar z ∧ h.dStar z ≤ fastFactor i*ε ∧
           Wave.numerator i x W * (-h.dStar z) =
             Wave.amplitude ε i x * (Wave.length x.2 * Wave.derivative i x) ∧
           ∃ A : ℝ → ℝ, let xc := fun t => h.longitudeAt z t (A t)
                         let path := fun t => event t (xc t) z
                         Tendsto A (𝓝[<] τ) (𝓝 (h.label z)) ∧
                         (∀ t ∈ Ico t₀ τ,
                           Tube.Minimizes (h.spacingAt z t) r (A t) ∧ path t ∈ u.dom) ∧
                         (∀ᶠ t in 𝓝[<] τ, |A t| ≤ r/2 ∧ ∀ l,
                           Tube.Minimizes (h.spacingAt z t) r l → l = A t) ∧
                         Tendsto xc (𝓝[<] τ) (𝓝 X) ∧
                         Tendsto (u.sol ∘ path) (𝓝[<] τ) (𝓝 x.1) ∧
                         Tendsto (fun t => h.spacingAt z t (A t)/(τ-t))
                           (𝓝[<] τ) (𝓝 (h.dStar z)) ∧
                         Tendsto (fun t => (τ-t) • fderiv ℝ u.sol (path t))
                           (𝓝[<] τ) (𝓝 (Wave.residue i x W)) ∧
                         (IsLocalMin T z →
                           angularGradient (fun y => PressureRows.label (Y y)) z = x.2 ∧
                           Tendsto (fun t => (τ-t) * (fderiv ℝ u.sol (path t) db p))
                             (𝓝[<] τ) (𝓝 (-(gamma*x.1 p)/(Wave.length x.2 * Wave.derivative i x)))) := by
  filter_upwards [w.pole_law i hk M₀,w.match_rate i hk] with ε pole rate
  intro ξ u q₀ a b t₀ κ r c A T Y h started hr left right lo up src row entry z x W τ X
  obtain ⟨safe,reg,simple,sgn,gap,pos,cap,ne,min,M,d,l,r₀,eq,lim,run,unique,point,val,spacing,grad⟩ :=
    pole h started hr left right lo up src row entry z
  have id := rate h started hr left right lo up src row z safe reg
  have hd : d = h.dStar z := neg_injective <|
    mul_left_cancel₀ (lt_trans (by norm_num : (0:ℝ) < 1/2) pos).ne' (eq.trans id.symm)
  subst d
  let D := h.trial z
  let y := h.center z
  let p₀ := movingRay D.q D.F y M
  let m := fun t => M (t-t₀)
  refine ⟨safe,reg,simple,sgn,gap,pos,cap,ne,l,r₀,id,m,?_⟩
  intro xc path
  have step := elapsed t₀ (T z)
  have live : ∀ᶠ t in 𝓝[<] τ, t ∈ Ico t₀ τ :=
    Ico_mem_nhdsLT (lt_add_of_pos_right _ (h.duration z).1)
  have read (t) (ht : t ∈ Ico t₀ τ) :
      Tube.Minimizes (h.spacingAt z t) r (m t) ∧
      Cartesian.time 2 (p₀ (t-t₀)) = t ∧ Cartesian.longitudinal 2 (p₀ (t-t₀)) = xc t ∧
      path t ∈ u.dom ∧ u.sol (path t) = u.sol (p₀ (t-t₀)) ∧
      fderiv ℝ u.sol (path t) = fderiv ℝ u.sol (p₀ (t-t₀)) := by
    have hs : t-t₀ ∈ Ico 0 (T z) := ⟨sub_nonneg.mpr ht.1,by
      rw [sub_lt_iff_lt_add,add_comm]; exact ht.2⟩
    have mid := (run _ hs).1
    have mem : m t ∈ Icc (a 0) (b 0) := by rw [left,right]; exact mid.1
    exact ⟨mid,h.physical_read started z ht mem⟩
  have gradient : Tendsto (fun t => (τ-t) • fderiv ℝ u.sol (path t))
      (𝓝[<] τ) (𝓝 (Wave.residue i x W)) := by
    refine (grad.comp step).congr' ?_
    filter_upwards [live] with t ht
    change (τ - Cartesian.time 2 (p₀ (t-t₀))) • fderiv ℝ u.sol (p₀ (t-t₀)) = _
    rw [(read _ ht).2.1,(read _ ht).2.2.2.2.2]
  refine ⟨lim.comp step,fun t ht => ⟨(read _ ht).1,(read _ ht).2.2.2.1⟩,
    step.eventually unique,?_,?_,?_,gradient,?_⟩
  · refine ((Cartesian.longitudinal 2).continuous.continuousAt.tendsto.comp
      (point.comp step)).congr' ?_
    filter_upwards [live] with t ht
    exact (read _ ht).2.2.1
  · refine (val.comp step).congr' ?_
    filter_upwards [live] with t ht
    exact (read _ ht).2.2.2.2.1.symm
  · refine (spacing.comp step).congr' ?_
    filter_upwards with t
    change h.spacingAt z t (m t) / (T z-(t-t₀)) = _
    rw [show T z-(t-t₀) = τ-t by unfold τ; ring]
  · intro minimum
    obtain ⟨angle,pressure⟩ := min minimum
    refine ⟨angle,?_⟩
    change Wave.residue i x W db p = -(gamma*x.1 p)/(Wave.length x.2 * Wave.derivative i x) at pressure
    rw [← pressure]
    exact (coord p).continuous.continuousAt.tendsto.comp (gradient.eval_const db)

#print axioms Budget.incoming
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
