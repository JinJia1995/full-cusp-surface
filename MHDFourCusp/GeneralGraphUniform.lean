import MHDFourCusp.GeneralGraphSix
import MHDFourCusp.GeneralGraphNative
import MHDFourCusp.GraphRestartSix

/-!
# Restart budget for perturbations of a fixed, arbitrary constant
-/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8700
noncomputable section
namespace MHDFourCusp.MHD.GraphStep.Centered
open Cusp FullShear PressureEnergy CartesianEnergy Set Filter Topology MeasureTheory
open Cauchy.Native (ax period pos)
open Divergence (Field SolvesAt dt)
open scoped ContDiff

variable {u₀ : State}
variable {R : ℝ → ℝ} {M H D L s : ℝ} {K : Set State} {g : Datum}
  {U : Field} {N : ℕ}

theorem profile_split (hR : ContDiff ℝ ∞ R) (hg : ContDiff ℝ ∞ g) (α : List (Fin 3)) (z : Space) :
    ‖Chain.mixed spatialAxis α (profile R g - fun _ => Aug.pair u₀ 0) z‖^2 =
      ‖cylinderJet α (g - fun _ => u₀) z‖^2 +
      ‖Chain.mixed spatialAxis α (fun y => deriv R (y 0)) z‖^2 := by
  let f := profile R g - fun _ => Aug.pair u₀ 0
  have hf : ContDiff ℝ ∞ f := (profile_smooth hR hg).sub contDiff_const
  have he : Aug.physical ∘ f = g - fun _ => u₀ := by
    funext y
    simp [f,profile]
  have hv : Aug.passive ∘ f = fun y => deriv R (y 0) := by
    funext y
    simp [f,profile]
  let a := Chain.mixed spatialAxis α f z
  have ha : ‖a‖^2 = ‖Aug.physical a‖^2 + ‖Aug.passive a‖^2 :=
    WithLp.prod_norm_sq_eq_of_L2 a
  have ep := congrFun (mixed_projection Aug.physical hf α) z
  have ev := congrFun (mixed_projection Aug.passive hf α) z
  rw [he] at ep
  rw [hv] at ev
  exact ha.trans (congrArg₂ (fun x y => ‖x‖^2+‖y‖^2) ep.symm ev.symm)

theorem combine (hR : ContDiff ℝ ∞ R) (hg : ContDiff ℝ ∞ g)
    (hu : Six (g - fun _ => u₀) L)
    (hs : Six (fun z => deriv R (z 0)) H) :
    Six (profile R g - fun _ => Aug.pair u₀ 0) (L+H) := by
  intro α hα
  obtain ⟨hi,h₁⟩ := hu α hα
  obtain ⟨hj,h₂⟩ := hs α hα
  simp only [profile_split hR hg]
  exact ⟨hi.add hj,(integral_add hi hj).trans_le (add_le_add h₁ h₂)⟩

theorem from_six (hR : ContDiff ℝ ∞ R) (hg : ContDiff ℝ ∞ g)
    (hp : ∀ x, |deriv R x| ≤ 1/2) (hk : ∀ z, g z ∈ K)
    (hu : Six (g - fun _ => u₀) L)
    (hs : Six (fun z => deriv R (z 0)) H) :
    Bound u₀ K (budget (L+H)) R g := by
  have he (z : Space) : profile R g z ∈ box K := ⟨hk _,hp _⟩
  exact slice_of_six (profile_smooth hR hg) he (combine hR hg hu hs)

theorem enlarge {A B : ℝ} (h : Bound u₀ K A R g) (hle : A ≤ B) : Bound u₀ K B R g :=
  ⟨h.1,h.2.1,h.2.2.trans hle⟩

/-- A single positive budget for all fractional times and solutions.
We assume only positive pressure on K. In particular a compact
subset of the oblique set is sufficient. -/
theorem uniform_six (u₀ : State) (hK : IsCompact K) (ho : K ⊆ Ω) (D L : ℝ)
    (hR : ContDiff ℝ ∞ R) (hp : ∀ x, |deriv R x| ≤ 1/2)
    (flat : ∀ x, M ≤ |x| → deriv R x = 0) :
    ∃ B > (0:ℝ), ∀ {s : ℝ} {U : Field}, s ∈ Icc (0:ℝ) 1 →
      (∀ y, ContDiffAt ℝ ∞ U (push R (event s y))) →
      (∀ z ∈ cylinder, ∀ᶠ x in 𝓝 (push R (event s z)), SolvesAt U x) →
      (∀ z, U (push R (event s z)) ∈ K) →
      (∀ z ∈ cylinder, ∀ k, 1 ≤ k → k ≤ 3 → ∀ β : Word k,
        ‖spaceJet β U (push R (event s z))‖ ≤ D) →
      CartesianEnergy.Six.Centered.PhysicalEnergy u₀ R s U L →
        Bound u₀ K B (fun x => s * R x) (restrictGraph R s U) := by
  obtain ⟨H,_,hH⟩ := Regional.flat_jet_bound hR flat
  obtain ⟨J,_,hj⟩ := HeightSix.bound hR flat
  obtain ⟨A,_,ha⟩ := CartesianEnergy.Six.Centered.graph_six_energy u₀ hK ho D H
  refine ⟨max 1 (budget (A*L+J)),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro s U hs hu he hk hd hl
  have hh : CartesianEnergy.Six.Height H R s := by
    refine ⟨hR,hs,?_⟩
    intro k h₁ h₂ x
    cases k with
    | zero => omega
    | succ k => exact hH k (by omega) x
  have ht : CartesianEnergy.Six.Slice K D H R s U := ⟨hh,hu,he,fun z _ => hk z,hd⟩
  have hv : Six (restrictGraph R s U - fun _ => u₀) (A*L) := ha ht hl
  exact enlarge (from_six (contDiff_const.mul hR) (restrictGraph_smooth hR hu)
    (scaled_slope hR hp hs) hk hv (hj s hs)) (le_max_right _ _)


/-- Only one bound on the total physical energy of the perturbation
of the exterior state is needed. Its order may exceed six. -/
theorem uniform_six_raw (u₀ : State) (hK : IsCompact K) (ho : K ⊆ Ω) (D L : ℝ)
    (hR : ContDiff ℝ ∞ R) (hp : ∀ x, |deriv R x| ≤ 1/2)
    (flat : ∀ x, M ≤ |x| → deriv R x = 0) :
    ∃ B > (0:ℝ), ∀ {s : ℝ} {U : Field} {N : ℕ}, s ∈ Icc (0:ℝ) 1 →
      (∀ y, ContDiffAt ℝ ∞ U (push R (event s y))) →
      (∀ z ∈ cylinder, ∀ᶠ x in 𝓝 (push R (event s z)), SolvesAt U x) →
      (∀ z, U (push R (event s z)) ∈ K) →
      (∀ z ∈ cylinder, ∀ k, 1 ≤ k → k ≤ 3 → ∀ β : Word k,
        ‖spaceJet β U (push R (event s z))‖ ≤ D) →
      6 ≤ N → IntegrableOn (squares R s (raw N (U - fun _ => u₀))) cylinder →
      energy R s (raw N (U - fun _ => u₀)) ≤ L →
        Bound u₀ K B (fun x => s * R x) (restrictGraph R s U) := by
  obtain ⟨B,hB,h⟩ := uniform_six u₀ hK ho D L hR hp flat
  refine ⟨B,hB,?_⟩
  intro s U N hs hu he hk hd hn hi hl
  exact h hs hu he hk hd (CartesianEnergy.Six.Centered.PhysicalEnergy.of_raw_smooth hR hu hn hi hl)

/-- For periodic fields all analytic hypotheses can be tested on one cell. -/
theorem uniform_six_periodic (u₀ : State) (hK : IsCompact K) (ho : K ⊆ oblique) (D L : ℝ)
    (hR : ContDiff ℝ ∞ R) (hp : ∀ x, |deriv R x| ≤ 1/2)
    (flat : ∀ x, M ≤ |x| → deriv R x = 0) :
    ∃ B > (0:ℝ), ∀ {s : ℝ} {U : Field} {N : ℕ}, s ∈ Icc (0:ℝ) 1 →
      periodic U → (∀ z ∈ cylinder, CartesianEnergy.Six.At K D U (push R (event s z))) →
      6 ≤ N → IntegrableOn (squares R s (raw N (U - fun _ => u₀))) cylinder →
      energy R s (raw N (U - fun _ => u₀)) ≤ L →
        Bound u₀ K B (fun x => s * R x) (restrictGraph R s U) := by
  obtain ⟨B,hB,h⟩ := uniform_six_raw u₀ hK (fun _ hx => (ho hx).1) D L hR hp flat
  refine ⟨B,hB,?_⟩
  intro s U N hs per ha hn hi hl
  have hv (z : Space) : U (push R (event s z)) ∈ K := by
    obtain ⟨n,hn⟩ := to_cell z
    have hx := (ha _ hn).state
    rwa [moved,per.move] at hx
  exact h hs (per.smooth (fun _ hz => (ha _ hz).smooth))
    (fun _ hz => (ha _ hz).solution) hv (fun _ hz => (ha _ hz).low) hn hi hl

end MHDFourCusp.MHD.GraphStep.Centered
end
#print axioms MHDFourCusp.MHD.GraphStep.Centered.profile_split
#print axioms MHDFourCusp.MHD.GraphStep.Centered.combine
#print axioms MHDFourCusp.MHD.GraphStep.Centered.from_six
#print axioms MHDFourCusp.MHD.GraphStep.Centered.enlarge
#print axioms MHDFourCusp.MHD.GraphStep.Centered.uniform_six
#print axioms MHDFourCusp.MHD.GraphStep.Centered.uniform_six_raw
#print axioms MHDFourCusp.MHD.GraphStep.Centered.uniform_six_periodic
