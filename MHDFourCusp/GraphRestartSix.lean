import MHDFourCusp.GraphSlopeSix
import MHDFourCusp.PeriodicGraph

/-!
# Uniform restart budget from physical jets on a time graph

The height of the graph is s R(x). We first obtain an H⁶ estimate
for the composed state, with its constant background subtracted.
The stationary scalar carries the derivative s R'(x). The two
squared norms add exactly. The state range and the slope bound then
give the range condition in the augmented system.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.GraphStep
open Cusp FullShear PressureEnergy CartesianEnergy Set Filter Topology MeasureTheory
open Divergence (Field SolvesAt)
open scoped ContDiff

variable {R : ℝ → ℝ} {M H D L s : ℝ} {K : Set State} {g : Datum}
  {U : Field} {N : ℕ}

theorem mixed_projection {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E →L[ℝ] F) {f : Space → E} (hf : ContDiff ℝ ∞ f) (α : List (Fin 3)) :
    Chain.mixed spatialAxis α (P ∘ f) = P ∘ Chain.mixed spatialAxis α f := by
  induction α generalizing f with
  | nil => rfl
  | cons i α ih =>
    have he : Chain.directional spatialAxis i (P ∘ f) = P ∘ Chain.directional spatialAxis i f := by
      funext z
      rw [Chain.directional,fderiv_comp z P.differentiableAt (hf.differentiable (by simp) z),P.fderiv]
      rfl
    rw [Chain.mixed_cons,he,Chain.mixed_cons]
    exact ih ((contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const)

/-- Projection commutes with every word. With the actual L² product
norm of the augmented system there is no loss in combining the slots. -/
theorem profile_split (hR : ContDiff ℝ ∞ R) (hg : ContDiff ℝ ∞ g) (α : List (Fin 3)) (z : Space) :
    ‖Chain.mixed spatialAxis α (profile R g - fun _ => Aug.pair rest 0) z‖^2 =
      ‖cylinderJet α (g - fun _ => rest) z‖^2 +
      ‖Chain.mixed spatialAxis α (fun y => deriv R (y 0)) z‖^2 := by
  let f := profile R g - fun _ => Aug.pair rest 0
  have hf : ContDiff ℝ ∞ f := (profile_smooth hR hg).sub contDiff_const
  have he : Aug.physical ∘ f = g - fun _ => rest := by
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
    (hu : Six (g - fun _ => rest) L)
    (hs : Six (fun z => deriv R (z 0)) H) :
    Six (profile R g - fun _ => Aug.pair rest 0) (L+H) := by
  intro α hα
  obtain ⟨hi,h₁⟩ := hu α hα
  obtain ⟨hj,h₂⟩ := hs α hα
  simp only [profile_split hR hg]
  exact ⟨hi.add hj,(integral_add hi hj).trans_le (add_le_add h₁ h₂)⟩

theorem from_six (hR : ContDiff ℝ ∞ R) (hg : ContDiff ℝ ∞ g)
    (hp : ∀ x, |deriv R x| ≤ 1/2) (hk : ∀ z, g z ∈ K)
    (hu : Six (g - fun _ => rest) L)
    (hs : Six (fun z => deriv R (z 0)) H) :
    Bound K (budget (L+H)) R g := by
  have he (z : Space) : profile R g z ∈ box K := ⟨hk _,hp _⟩
  exact slice_of_six (profile_smooth hR hg) he (combine hR hg hu hs)

theorem scaled_slope (hR : ContDiff ℝ ∞ R) (hp : ∀ x, |deriv R x| ≤ 1/2)
    (hs : s ∈ Icc (0:ℝ) 1) (x) : |deriv (fun y => s*R y) x| ≤ 1/2 := by
  rw [HeightSix.deriv_eq hR,abs_mul,abs_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (hp x)

theorem enlarge {A B : ℝ} (h : Bound K A R g) (hle : A ≤ B) : Bound K B R g :=
  ⟨h.1,h.2.1,h.2.2.trans hle⟩

/-- A single positive budget for all fractional times and solutions.
We assume only positive pressure on K. In particular a compact
subset of the oblique set is sufficient. -/
theorem uniform_six (hK : IsCompact K) (ho : K ⊆ Ω) (D L : ℝ)
    (hR : ContDiff ℝ ∞ R) (hp : ∀ x, |deriv R x| ≤ 1/2)
    (flat : ∀ x, M ≤ |x| → deriv R x = 0) :
    ∃ B > (0:ℝ), ∀ {s : ℝ} {U : Field}, s ∈ Icc (0:ℝ) 1 →
      (∀ y, ContDiffAt ℝ ∞ U (push R (event s y))) →
      (∀ z ∈ cylinder, ∀ᶠ x in 𝓝 (push R (event s z)), SolvesAt U x) →
      (∀ z, U (push R (event s z)) ∈ K) →
      (∀ z ∈ cylinder, ∀ k, 1 ≤ k → k ≤ 3 → ∀ β : Word k,
        ‖spaceJet β U (push R (event s z))‖ ≤ D) →
      CartesianEnergy.Six.PhysicalEnergy R s U L →
        Bound K B (fun x => s * R x) (restrictGraph R s U) := by
  obtain ⟨H,_,hH⟩ := Regional.flat_jet_bound hR flat
  obtain ⟨J,_,hj⟩ := HeightSix.bound hR flat
  obtain ⟨A,_,ha⟩ := graph_six_energy hK ho D H
  refine ⟨max 1 (budget (A*L+J)),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro s U hs hu he hk hd hl
  have hh : CartesianEnergy.Six.Height H R s := by
    refine ⟨hR,hs,?_⟩
    intro k h₁ h₂ x
    cases k with
    | zero => omega
    | succ k => exact hH k (by omega) x
  have ht : CartesianEnergy.Six.Slice K D H R s U := ⟨hh,hu,he,fun z _ => hk z,hd⟩
  have hv : Six (restrictGraph R s U - fun _ => rest) (A*L) := ha ht hl
  exact enlarge (from_six (contDiff_const.mul hR) (restrictGraph_smooth hR hu)
    (scaled_slope hR hp hs) hk hv (hj s hs)) (le_max_right _ _)


/-- Only one bound on the total physical energy of the perturbation
of the rest state is needed. Its order may exceed six. -/
theorem uniform_six_raw (hK : IsCompact K) (ho : K ⊆ Ω) (D L : ℝ)
    (hR : ContDiff ℝ ∞ R) (hp : ∀ x, |deriv R x| ≤ 1/2)
    (flat : ∀ x, M ≤ |x| → deriv R x = 0) :
    ∃ B > (0:ℝ), ∀ {s : ℝ} {U : Field} {N : ℕ}, s ∈ Icc (0:ℝ) 1 →
      (∀ y, ContDiffAt ℝ ∞ U (push R (event s y))) →
      (∀ z ∈ cylinder, ∀ᶠ x in 𝓝 (push R (event s z)), SolvesAt U x) →
      (∀ z, U (push R (event s z)) ∈ K) →
      (∀ z ∈ cylinder, ∀ k, 1 ≤ k → k ≤ 3 → ∀ β : Word k,
        ‖spaceJet β U (push R (event s z))‖ ≤ D) →
      6 ≤ N → IntegrableOn (squares R s (raw N (U - fun _ => rest))) cylinder →
      energy R s (raw N (U - fun _ => rest)) ≤ L →
        Bound K B (fun x => s * R x) (restrictGraph R s U) := by
  obtain ⟨B,hB,h⟩ := uniform_six hK ho D L hR hp flat
  refine ⟨B,hB,?_⟩
  intro s U N hs hu he hk hd hn hi hl
  exact h hs hu he hk hd (CartesianEnergy.Six.PhysicalEnergy.of_raw_smooth hR hu hn hi hl)

/-- For periodic fields all analytic hypotheses can be tested on one cell. -/
theorem uniform_six_periodic (hK : IsCompact K) (ho : K ⊆ oblique) (D L : ℝ)
    (hR : ContDiff ℝ ∞ R) (hp : ∀ x, |deriv R x| ≤ 1/2)
    (flat : ∀ x, M ≤ |x| → deriv R x = 0) :
    ∃ B > (0:ℝ), ∀ {s : ℝ} {U : Field} {N : ℕ}, s ∈ Icc (0:ℝ) 1 →
      periodic U → (∀ z ∈ cylinder, CartesianEnergy.Six.At K D U (push R (event s z))) →
      6 ≤ N → IntegrableOn (squares R s (raw N (U - fun _ => rest))) cylinder →
      energy R s (raw N (U - fun _ => rest)) ≤ L →
        Bound K B (fun x => s * R x) (restrictGraph R s U) := by
  obtain ⟨B,hB,h⟩ := uniform_six_raw hK (fun _ hx => (ho hx).1) D L hR hp flat
  refine ⟨B,hB,?_⟩
  intro s U N hs per ha hn hi hl
  have hv (z : Space) : U (push R (event s z)) ∈ K := by
    obtain ⟨n,hn⟩ := to_cell z
    have hx := (ha _ hn).state
    rwa [moved,per.move] at hx
  exact h hs (per.smooth (fun _ hz => (ha _ hz).smooth))
    (fun _ hz => (ha _ hz).solution) hv (fun _ hz => (ha _ hz).low) hn hi hl

end MHDFourCusp.MHD.GraphStep
end
