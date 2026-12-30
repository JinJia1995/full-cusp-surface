import MHDFourCusp.AmplitudeSlice
import MHDFourCusp.PlaneStep
import MHDFourCusp.PlaneSlabUniqueness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# A time step independent of the incoming smooth amplitude family

Let F(e,x) be a smooth plane datum equal to rest at e = 0 and outside
a fixed longitudinal interval. Use F(δ sin y₁,x) as auxiliary data.
Small δ gives one fixed input energy bound. Solve on a uniform time
interval and read the answer at y₁ = arcsin(e/δ) near e = 0. A smooth
cutoff of e makes the answer globally smooth in all variables.

The time step is fixed first. The amplitude neighborhood can be
reduced at each restart. Only finitely many restarts are needed to
reach any prescribed time independent of the amplitude.
-/

set_option autoImplicit false
namespace MHDFourCusp.MHD.FixedTime
open Cusp Cusp.Cartesian Cusp.FullAtlas PlaneBlock PlaneEquations
open Cauchy.Native PlaneStep Filter Set
open scoped ContDiff Topology
noncomputable section

/-- Start with a scalar sine coordinate and restrict it to a range
where its inverse is smooth. -/
theorem phase {δ : ℝ} (hd : 0 < δ) :
    ∃ l : ℝ → ℝ, ContDiff ℝ ∞ l ∧
      (∀ᶠ ε in 𝓝 (0:ℝ), δ * Real.sin (l ε) = ε) := by
  let φ : ContDiffBump (0:ℝ) := ⟨δ/2,δ,half_pos hd,half_lt_self hd⟩
  let u := fun ε => φ ε * (ε / δ)
  have hu : ContDiff ℝ ∞ u := φ.contDiff.mul (contDiff_id.div_const _)
  have bound (ε : ℝ) : |u ε| < 1 := by
    by_cases hε : |ε| < δ
    · rw [show |u ε| = |φ ε| * |ε/δ| by rw [← abs_mul],
        abs_of_nonneg φ.nonneg,abs_div,abs_of_pos hd]
      exact (mul_le_of_le_one_left (by positivity) φ.le_one).trans_lt
        ((div_lt_one hd).mpr hε)
    · have hz : φ ε = 0 := φ.zero_of_le_dist (by simpa [Real.dist_eq] using le_of_not_gt hε)
      simp [u,hz]
  refine ⟨Real.arcsin ∘ u,?_,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro ε
    have h := abs_lt.mp (bound ε)
    have hcos : 0 < Real.cos (Real.arcsin (u ε)) := by
      rw [Real.cos_arcsin]
      exact Real.sqrt_pos.2 (by nlinarith [h.1,h.2])
    have ha : ContDiffAt ℝ ∞ Real.arcsin (u ε) :=
      Real.sinPartialHomeomorph.contDiffAt_symm_deriv hcos.ne' ⟨h.1,h.2⟩
        (Real.hasDerivAt_sin _) Real.contDiff_sin.contDiffAt
    exact ha.comp ε hu.contDiffAt
  · filter_upwards [Metric.closedBall_mem_nhds (0:ℝ) (half_pos hd)] with ε hε
    change δ * Real.sin (Real.arcsin (u ε)) = ε
    have h := abs_le.mp (bound ε).le
    rw [Real.sin_arcsin h.1 h.2]
    simp only [u,φ.one_of_mem_closedBall hε,one_mul]
    field_simp

abbrev Data := ℝ × ℝ → State
abbrev FamilyField := ℝ → Point → State

structure Seed (F : Data) : Prop where
  smooth : ContDiff ℝ ∞ F
  plane : ∀ e x, Plane 1 (F (e,x))
  zero : ∀ x, F (0,x) = rest
  tail : ∃ D, ∀ e x, D ≤ |x| → F (e,x) = rest

structure Range (G : Set State) : Prop where
  safe : G ⊆ oblique
  slow : ∀ i u, u ∈ G → |eigenvalue i u| < 2

structure Local (U : FamilyField) (G : Set State) (r : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry U)
  values : ∀ ε z, |z.1| < r → U ε z ∈ G
  solution : ∀ ε z, |z.1| < r → SolutionAt 1 (U ε) z

def Solve (G : Set State) (r : ℝ) : Prop :=
  ∀ F, Seed F → ∃ (V : FamilyField) (m : ℝ → ℝ), Local V G r ∧
    ContDiff ℝ ∞ m ∧ m =ᶠ[𝓝 0] id ∧ (∀ ε x, V ε (0,x) = F (m ε,x))

theorem lift_const (t : ℝ) :
    liftY (fun _ : Fin 2 => t) = t • liftY (fun _ : Fin 2 => 1) := by
  funext i
  rcases i with _ | i
  · simp [liftY]
  · cases i using Fin.cases <;> simp [liftY]

theorem read_smooth {U : Cauchy.Field} (hs : ContDiff ℝ ∞ U) {l : ℝ → ℝ} (hl : ContDiff ℝ ∞ l) :
    ContDiff ℝ ∞ (fun q : ℝ × Point => atY U (fun _ => l q.1) q.2) := by
  simp only [atY,event,lift_const (l _)]
  exact hs.comp (((contDiff_snd.fst.smul contDiff_const).add
    (contDiff_snd.snd.smul contDiff_const)).add ((hl.comp contDiff_fst).smul contDiff_const))

theorem uniform {G : Set State} (ho : IsOpen G) (hr : rest ∈ G) (hs : G ⊆ oblique) :
    ∃ r : ℝ, 0 < r ∧ Solve G r := by
  obtain ⟨ρ,hρ,hG⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hr)
  obtain ⟨r,hpos,solver⟩ := solve PlaneStep.symmetric ho (fun _ hu => (hs hu).1)
    (isCompact_closedBall _ _) hG (f := fun _ => rest) contDiff_const
    ⟨1,fun _ _ _ => rfl⟩ zero_le_one
  refine ⟨r,hpos,?_⟩
  intro F hF
  obtain ⟨D,hD⟩ := hF.tail
  have sm := AmplitudeSlice.eventually_sliceBound hF.smooth hF.zero hD hρ
  obtain ⟨δ,⟨hg,hp,hb⟩,hδ⟩ := ((sm.filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).and self_mem_nhdsWithin).exists
  obtain ⟨U,hU⟩ := solver _ hg hp hb
  obtain ⟨l,hl,he⟩ := phase hδ
  let m := fun ε => δ * Real.sin (l ε)
  let y := fun ε => fun _ : Fin 2 => l ε
  let V : FamilyField := fun ε => atY U (y ε)
  have tr (ε x : ℝ) : AmplitudeSlice.datum F δ (event 0 x (y ε)) = F (m ε,x) := by
    simp [AmplitudeSlice.datum,y,m]
  have hp (ε x : ℝ) : Plane 1 (AmplitudeSlice.datum F δ (event 0 x (y ε))) :=
    (tr ε x).symm ▸ hF.plane (m ε) x
  have hf (ε : ℝ) {z : Point} (hz : |z.1| < r) :=
    PlaneStep.solution hU (y ε) (hp ε) hs hz
  refine ⟨V,m,⟨read_smooth hU.smooth hl,fun ε _ hz => (hf ε hz).1,
    fun ε _ hz => (hf ε hz).2⟩,contDiff_const.mul (Real.contDiff_sin.comp hl),he,?_⟩
  exact fun ε x => (hU.trace (event 0 x (y ε)) (time_event _ _ _)).trans (tr ε x)

theorem seed : Seed (fun p => data p.1 p.2) where
  smooth := contDiff_const.add (contDiff_fst.smul (profile_smooth.comp contDiff_snd))
  plane := data_plane
  zero := fun x => by simp [data]
  tail := ⟨1,fun ε x hx => by simp [data,profile_outside hx]⟩

end
end MHDFourCusp.MHD.FixedTime
