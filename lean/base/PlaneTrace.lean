import LevelRecover
import SpectralLaw
import PlaneCell
import PlaneCorridor

/-!
# The physical trace of a plane wave

The trace gives the value of the physical solution along the reference
trajectories. Differentiating the label identity proves that the spacing
is nonzero wherever this trace has a smooth physical realization. We can
then divide the derivative of the state by the spacing to obtain the
physical derivative. The graph identities themselves require no division.
-/
namespace Cusp.SimpleWave.Reference
open Set Filter Frame Chain FromGraph Normal StripNorm Strip
open scoped ContDiff Topology
noncomputable section

variable {ι E κ : Type} {D : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Symbols ι E}
  {θ l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E}
  {K W : Set (Q ι E)} {S : Q ι E → LocalEnergy.Form E}
  {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ} {n : ℕ} {lo up : Point n}

theorem trace_jet (ref : Reference b f w x₀ K) (wave : Datum b A f w x₀)
    (ax : Axes e t a y θ l lo up ref.r) (V : D → E) (s : ℝ) (z : Icc lo up)
    (smooth : ContDiff ℝ ∞ V)
    (trace : ∀ᶠ u in 𝓝 (ax.point s z),
      V (graphMap e a l (planePosition l θ ref.ξ (w ∘ ref.ξ)) u) = f (ref.ξ (l u))) :
    let x := ax.point s z
    let Y := graphMap e a l (planePosition l θ ref.ξ (w ∘ ref.ξ)) x
    mixed e [a] V Y = (deriv (ref.track s) (l x))⁻¹ • b.R (f (ref.ξ (l x)),0) ∧
      ∀ i, mixed e [y i] V Y = 0 := by
  let x := ax.point s z
  let ψ := planePosition l θ ref.ξ (w ∘ ref.ξ)
  let Y := graphMap e a l ψ x
  have hψ := planePosition_smooth l θ ref.smooth (wave.speed.comp ref.smooth)
  have hΓ := wave.smooth.comp ref.smooth
  have inside : |l x| < 2*ref.r := by rw [(ax.at_point s z).2]; exact ax.reach z
  have root : ∀ᶠ u in 𝓝 x, branchLabel e a l b (f x₀) V u (ψ u) = l u := by
    filter_upwards [trace,(l.continuous.abs.tendsto x).eventually (gt_mem_nhds inside)]
      with u hu hi
    change b.ℓ (V (graphMap e a l ψ u) - f x₀) = l u
    rw [hu]
    exact ref.label _ hi
  have slope : directional e a ψ x = deriv (ref.track s) (l x) := by
    change mixed e [a] (planePosition l θ ref.ξ (w ∘ ref.ξ)) x = _
    rw [position_derivative ref.smooth (wave.speed.comp ref.smooth),
      ax.frame.2.1,ax.frame.1,(ax.at_point s z).1,(ref.track_deriv wave s _).deriv,
      mul_one,mul_one,mul_zero,add_zero]
  have nz : deriv (ref.track s) (l x) ≠ 0 := by
    rw [← slope]
    exact left_ne_zero_of_mul_eq_one (level_rates ax.frame.2.1 ax.frame.2.2.2
      hψ.contDiffAt smooth root).self_of_nhds.1
  have pull : (f ∘ ref.ξ) ∘ l =ᶠ[𝓝 x] V ∘ graphMap e a l ψ :=
    trace.mono fun _ hu => hu.symm
  have chain (i : κ) : l (e i) • deriv (f ∘ ref.ξ) (l x) = mixed e [i] V Y +
      (directional e i ψ x - l (e i)) • mixed e [a] V Y :=
    (state_derivative hΓ l e i x).symm.trans
      (entry_pull i ((contDiff_infty_iff_fderiv.mp hψ).1 x)
        ((contDiff_infty_iff_fderiv.mp smooth).1 Y) pull)
  constructor
  · have normal := chain a
    rw [ax.frame.2.1,one_smul,ref.tangent _ inside,slope,sub_smul,one_smul,
      add_sub_cancel] at normal
    rw [normal,inv_smul_smul₀ nz]
  · intro i
    have transverse := chain (y i)
    have zero : directional e (y i) ψ x = 0 :=
      (plane_phi_y (Γ := f ∘ ref.ξ) ref.smooth (wave.speed.comp ref.smooth)
        ax.frame.2.2.2 ax.frame.2.2.1 x i).eq_of_nhds
    rw [ax.frame.2.2.2,zero,sub_zero,zero_smul,zero_smul,add_zero] at transverse
    exact transverse.symm

set_option maxHeartbeats 1600000 in
theorem trace_chart (ref : Reference b f w x₀ K) (wave : Datum b A f w x₀)
    (laws : SymbolLaws b S A K) (region : NormalRows.Region b K W)
    (ax : Axes e t a y θ l lo up ref.r) (V : D → E) (s : ℝ) (z : Icc lo up)
    (smooth : ContDiff ℝ ∞ V) (time : |s-Plane.T w x₀| < 2*ref.r)
    (trace : ∀ᶠ u in 𝓝 (ax.point s z),
      V (graphMap e a l (planePosition l θ ref.ξ (w ∘ ref.ξ)) u) = f (ref.ξ (l u)))
    (eqn : ∀ᶠ p in 𝓝 (graphMap e a l (planePosition l θ ref.ξ (w ∘ ref.ξ)) (ax.point s z)),
      mixed e [t] V p + A (V p) (mixed e [a] V p) +
        (∑ i, b.D i (V p) (mixed e [y i] V p)) = 0) :
    ChartData e t a y b (planeState ι l θ (f ∘ ref.ξ) ref.ξ (w ∘ ref.ξ))
      (planeState ι l θ (f ∘ ref.ξ) ref.ξ (w ∘ ref.ξ))
      (planePosition l θ ref.ξ (w ∘ ref.ξ)) l V A (f x₀) (ax.point s z) := by
  let x := ax.point s z
  let r := planeState ι l θ (f ∘ ref.ξ) ref.ξ (w ∘ ref.ξ)
  have hΓ := wave.smooth.comp ref.smooth
  have hs := wave.speed.comp ref.smooth
  have inside : |l x| < 2*ref.r := by rw [(ax.at_point s z).2]; exact ax.reach z
  have near : ∀ᶠ u in 𝓝 x, |l u| < 2*ref.r :=
    (l.continuous.abs.tendsto x).eventually (gt_mem_nhds inside)
  have hq : r x ∈ interior K := by
    change profileAt ι f w ref.ξ (θ x) (l x) ∈ interior K
    rw [(ax.at_point s z).1]
    exact (ref.fits _ _ time inside).1
  obtain ⟨matrix,normalized,kernel⟩ := laws.near region hq
  have cont : Continuous (fun u => Symbols.uk (r u)) :=
    (hΓ.continuous.comp l.continuous).prodMk continuous_const
  refine ⟨⟨ax.fixed,ax.frame.2.1,ax.frame.2.2.2,trace.mono fun _ hu => hu.symm,
    eqn.mono fun p hp => ⟨(contDiff_infty_iff_fderiv.mp smooth).1 p,hp⟩,matrix⟩,
    near.mono fun _ hu => ref.label _ hu,normalized,(cont.tendsto x).eventually kernel,
    ?_,?_,?_,plane_phi_y ref.smooth hs ax.frame.2.2.2 ax.frame.2.2.1 x,
    plane_zero ι l θ (f ∘ ref.ξ) ref.ξ (w ∘ ref.ξ) x,
    plane_spacing hΓ ref.smooth hs ax.frame.2.2.2 ax.frame.2.2.1 x⟩
  · filter_upwards [near] with u hu
    change mixed e [a] ((f ∘ ref.ξ) ∘ l) u = longitudinal b (r u)
    rw [state_derivative hΓ,ax.frame.2.1,one_smul,ref.tangent _ hu,longitudinal]
    exact (add_zero _).symm.trans (congrArg (_ + ·) (smul_zero _).symm)
  · intro i
    filter_upwards with u
    change mixed e [y i] ((f ∘ ref.ξ) ∘ l) u = 0
    rw [state_derivative hΓ,ax.frame.2.2.2,zero_smul]
  · filter_upwards with u
    rw [position_derivative ref.smooth hs,ax.frame.2.1,ax.frame.1,
      mul_one,mul_one,mul_zero,add_zero]
    rfl

end
end Cusp.SimpleWave.Reference
