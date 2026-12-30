import MHDFourCusp.GeneralJetPrimitive

/-!
# Initial amplitude jet and its physical quadratic shift

The spacetime wave restricted to t = 0 has the same label jet as
the amplitude in its characteristic chart. The quadratic shift
comes from differentiating the actual magnetic row of the data.
-/

set_option autoImplicit false
set_option maxHeartbeats 430000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology Triple
open PlaneRays (Profile Background X α)
open PlaneFlow (Below)
open PlaneEquations (Point amplitude)
open Interaction (graph spacing)
open Wall (spatial mhd)
open scoped ContDiff

variable {T : ℝ → ℝ} {K : Set State} {U : Profile} {φ : ℝ → State}
    {b τ C R M ε : ℝ} {N : ℕ}

theorem amplitude_initial (bg : Background T U b K) (ht : ∀ x, 0 < T x) (i : Family) (a : ℝ) :
    lift (0,1) (amplitude i U (X U i)) (0,a) =
      (spatial mhd i 0 U (0,a),spatial mhd i 1 U (0,a),spatial mhd i 2 U (0,a)) := by
  have below (x) : Below T (0,x) := ⟨le_rfl,ht x⟩
  have h₀ (x) := bg.initial i (ht x)
  have hw (x) := Wall.smooth_w mhd i (Entry.regular bg (below x))
  have hv (x) : Commuted.Smooth (amplitude i U (X U i)) (0,x) := by
    have hd := (smooth_ray bg (below x) i
      (left_mem_Icc.mpr (show 0 ≤ (0:ℝ) from le_rfl))).self_of_nhds.1
    rwa [(h₀ x).2.1] at hd
  have he (x) : amplitude i U (X U i) (0,x) = Wall.w mhd i U (0,x) := by
    rw [amplitude,(h₀ x).2.2,one_mul,graph,(h₀ x).1]
    rfl
  have hj (k) : Mixed.label k (amplitude i U (X U i)) (0,a) = spatial mhd i k U (0,a) := by
    rw [Mixed.initial_eq hv hw he,Mixed.wave_label]
  exact Prod.ext (hj 0) (Prod.ext (hj 1) (hj 2))

theorem amplitude_expansion (w : Window T K U b φ R N τ M C ε)
    (ht : ∀ x, 0 < T x) (hn : 2 ≤ N) (i : Family) (a : ℝ) :
    ‖lift (0,1) (amplitude i U (X U i)) (0,a) -
      ε • Triple.trace (deriv (projection b φ i)) a -
      ε^2 • Triple.trace (initialShift b φ i) a‖ ≤ M*ε^3 := by
  have h (k) (hk : k ≤ 2) := (w.jets i k (hk.trans hn) a).2.2.2.1
  have h₀ := h 0 (by decide)
  have h₁ := h 1 (by decide)
  have h₂ := h 2 le_rfl
  simp only [iteratedDeriv_succ,iteratedDeriv_zero] at h₀ h₁ h₂
  rw [amplitude_initial w.bg ht]
  exact scalar_le.mpr ⟨h₀,h₁,h₂⟩

theorem trace_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (a : ℝ) :
    Triple.trace (fun x => f x - g x) a = Triple.trace f a - Triple.trace g a := by
  have h₁ : ContDiffAt ℝ ∞ (fun q : Point => f q.2) (0,a) :=
    hf.contDiffAt.comp _ contDiffAt_snd
  have h₂ : ContDiffAt ℝ ∞ (fun q : Point => g q.2) (0,a) :=
    hg.contDiffAt.comp _ contDiffAt_snd
  have hw := lift_sub (0,1) h₁ h₂
  rw [lift_trace (h₁.sub h₂),lift_trace h₁,lift_trace h₂] at hw
  exact hw

theorem unit_jet (h : PlaneProfile φ) (n : ℕ) :
    Continuous (jet (φ := fun _ : Unit => φ) (fun _ => h) n) :=
  continuous_const (y := jet (φ := fun _ : Unit => φ) (fun _ => h) n ())

theorem fixed_jets (h : PlaneProfile φ) : LabelJets (fun _ : Unit => φ) :=
  profile_jets (fun _ => h) (unit_jet h)

theorem amplitude_coefficient (hb : b ∈ fields) (h : PlaneProfile φ) (i : Family)
    {D : ℝ} (hd : 0 ≤ D) (hs : ∀ x, D < |x| → φ x = 0)
    (ht : 8*D/3 ≤ τ) (a : ℝ) :
    Triple.integral (sourceV i ∘ free b φ i) τ a =
      Triple.trace (V₂ b φ i) a - Triple.trace (initialShift b φ i) a := by
  have h₁ : ContDiff ℝ ∞ (V₂ b φ i) :=
    (V₂_jets (b := fun _ : Unit => b) (φ := fun _ => φ) (fun _ => hb)
      continuous_const (fun _ => h) (unit_jet h) (fun _ => hs) i).1 ()
  have h₂ : ContDiff ℝ ∞ (initialShift b φ i) :=
    (initialShift_jets (b := fun _ : Unit => b) (fun _ => hb) continuous_const
      (fixed_jets h) i).1 ()
  rw [primitive_V hb h hd hs i ht,trace_sub h₁ h₂]

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.amplitude_expansion
