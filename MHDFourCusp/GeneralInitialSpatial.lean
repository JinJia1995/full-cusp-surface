import MHDFourCusp.GeneralInitialTaylor
import MHDFourCusp.EntryData

/-!
# Physical initial wave derivatives at every order

The coefficients in the expansion act on the very same field which
solves the nonlinear physical equations. All derivatives here are
longitudinal, without requiring smooth dependence of this field on ε.
-/

set_option autoImplicit false
set_option maxHeartbeats 420000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open Wall (spatial mhd)
open PlaneFlow (Below)
open scoped ContDiff

variable {b ε D : ℝ} {φ : ℝ → State} {T : ℝ → ℝ} {U : PlaneRays.Profile} {K : Set State}

theorem spatial_mode (h : PlaneProfile φ) (hg : PlaneRays.Background T U b K)
    (ht : ∀ x, 0 < T x) (h₀ : ∀ x, U (0,x) = data b φ ε x)
    (j : Family) (m : ℕ) (x : ℝ) :
    spatial mhd j m U (0,x) = ε * iteratedDeriv m (mode b φ ε j) x := by
  have hT (y : ℝ) : Below T (0,y) := ⟨le_rfl,ht y⟩
  induction m generalizing x with
  | zero =>
    have hd := (hg.physical _ (hT x)).diff.hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const _ (0:ℝ)).prodMk (hasDerivAt_id' x))
    have hd' : HasDerivAt (fun y => U (0,y)) (ε • deriv φ x) x :=
      (data_deriv h b ε x).congr_of_eventuallyEq (Eventually.of_forall h₀)
    have he : fderiv ℝ U (0,x) (0,1) = ε • deriv φ x := hd.unique hd'
    change magnetosonicRow j (U (0,x)) (fderiv ℝ U (0,x) (0,1)) = _
    rw [h₀,he,map_smul,iteratedDeriv_zero]
    rfl
  | succ m ih =>
    have hd := (Wall.Smooth.atPoint (Wall.smooth_spatial mhd j m)
      (Entry.regular hg (hT x))).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const _ (0:ℝ)).prodMk (hasDerivAt_id' x))
    have he : deriv (fun y => spatial mhd j m U (0,y)) x = spatial mhd j (m+1) U (0,x) :=
      hd.deriv
    rw [← he,funext ih,deriv_const_mul_field,iteratedDeriv_succ]

theorem spatial_zero (h : PlaneProfile φ) (hg : PlaneRays.Background T U b K)
    (ht : ∀ x, 0 < T x) (h₀ : ∀ x, U (0,x) = data b φ ε x)
    (hs : ∀ x, D < |x| → φ x = 0) (j : Family) (m : ℕ) {x : ℝ} (hx : D < |x|) :
    spatial mhd j m U (0,x) = 0 := by
  have hz : mode b φ ε j =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [continuousAt_const.eventually_lt continuousAt_id.abs hx] with y hy
    have hh : φ =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [continuousAt_const.eventually_lt continuousAt_id.abs hy] with z hz
      exact hs z hz
    rw [mode,hh.deriv_eq,deriv_const,map_zero]
  have hm (n : ℕ) : iteratedDeriv n (fun _ : ℝ => (0:ℝ)) = fun _ => 0 := by
    induction n with
    | zero => rw [iteratedDeriv_zero]
    | succ n ih => rw [iteratedDeriv_succ,ih,deriv_const']
  rw [spatial_mode h hg ht h₀,hz.iteratedDeriv_eq,hm,mul_zero]

private theorem expansion_jet {f g r : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hr : ContDiff ℝ ∞ r) (m : ℕ) (x : ℝ) :
    iteratedDeriv m (fun y => f y + ε * g y + ε^2 * r y) x =
      iteratedDeriv m f x + ε * iteratedDeriv m g x + ε^2 * iteratedDeriv m r x := by
  have hu := (contDiff_infty.mp hf m).contDiffAt (x := x)
  have hv := (contDiff_infty.mp hg m).contDiffAt (x := x)
  have hw := (contDiff_infty.mp hr m).contDiffAt (x := x)
  have h₁ : ContDiffAt ℝ m (fun y => ε * g y) x := contDiffAt_const.mul hv
  have h₂ : ContDiffAt ℝ m (fun y => ε^2 * r y) x := contDiffAt_const.mul hw
  have h₃ : ContDiffAt ℝ m (f + fun y => ε * g y) x := hu.add h₁
  change iteratedDeriv m ((f + fun y => ε * g y) + fun y => ε^2 * r y) x = _
  rw [iteratedDeriv_add h₃ h₂,iteratedDeriv_add hu h₁,
    iteratedDeriv_const_mul hv,iteratedDeriv_const_mul hw]

theorem spatial_expansion (h : PlaneProfile φ) (hb : b ∈ fields)
    (hg : PlaneRays.Background T U b K) (ht : ∀ x, 0 < T x)
    (h₀ : ∀ x, U (0,x) = data b φ ε x)
    (hu : ∀ s ∈ Icc (0:ℝ) 1, ∀ x, data b φ (s*ε) x ∈ oblique)
    (j : Family) (m : ℕ) (x : ℝ) :
    spatial mhd j m U (0,x) = ε * iteratedDeriv m (deriv (projection b φ j)) x +
      ε^2 * iteratedDeriv m (initialShift b φ j) x +
      ε^3 * iteratedDeriv m (modeTail b φ ε j) x := by
  have hj : LabelJets (fun _ : Unit => φ) := by
    refine ⟨fun _ => h.1,fun n => ?_⟩
    exact ((contDiff_infty.mp h.1 n).continuous_iteratedDeriv n le_rfl).comp continuous_snd
  have hp := (contDiff_infty_iff_deriv.mp (projection_smooth h b j)).2
  have hv := (initialShift_jets (b := fun _ : Unit => b)
    (fun _ => hb) continuous_const hj j).1 ()
  have hr := (modeTail_jets (b := fun _ : Unit => b) (ε := fun _ => ε)
    continuous_const continuous_const hj (fun _ => hu) j).1 ()
  have he : mode b φ ε j = fun y => deriv (projection b φ j) y + ε * initialShift b φ j y +
      ε^2 * modeTail b φ ε j y := funext fun y => mode_expansion h (fun s hs => hu s hs y) j
  rw [spatial_mode h hg ht h₀,he,expansion_jet hp hv hr]
  ring

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.spatial_expansion
