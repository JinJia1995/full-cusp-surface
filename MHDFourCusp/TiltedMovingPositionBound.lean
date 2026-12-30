import MHDFourCusp.TiltedMovingProfile
import MHDFourCusp.TiltedMovingJets

/-!
# Uniform first derivative of the physical contact placement

Differentiate the longitudinal coordinate of the same point on the
frontier. At contact the normal displacement of the moving pressure
label contributes exactly zero. The regular interior term −Jσ also
vanishes at this step.
-/
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open PressureRows (Chart Args)
open CartesianEnergy (perturbedProblem)
open Roof (terminal slab)
open Collar (fixedEigen)
open scoped ContDiff

variable {ε t₀ κ r k : ℝ} {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
    {a b : Strip.Point 2} {q₀ : Chart} {i : Family} {w : Budget}
    {z : Angles} {T : Angles → ℝ} {Y : Angles → Point}

private theorem contact_speed_bound (i : Family) (M : ℝ) :
    ∃ H > (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ z : Q,
      dist (pressureArgs z) (MHD.rest,0) ≤ ε^5+M*ε →
      |(fixedEigen i).speed (pressureArgs z)| ≤ H := by
  let f := (fixedEigen i).speed
  let o : Args := (MHD.rest,0)
  have hc : ContinuousAt f o :=
    (Terminal.fixedSelection i).branch.smooth.self_of_nhds.1.continuousAt
  obtain ⟨δ,hδ,sub⟩ := Metric.eventually_nhds_iff.mp
    (hc.abs.eventually_lt continuousAt_const (lt_add_one _))
  have fee : ∀ᶠ ε : ℝ in 𝓝 0, ε^5+M*ε < δ :=
    (show ContinuousAt (fun x : ℝ => x^5+M*x) 0 by fun_prop).eventually_lt continuousAt_const
      (by simpa using hδ)
  refine ⟨|f o|+1,by positivity,?_⟩
  filter_upwards [fee.filter_mono nhdsWithin_le_nhds] with ε room z hz
  exact (sub (hz.trans_lt room)).le

theorem CenteredPencil.position_contact_deriv
    (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y)
    (started : 0 < t₀) (time : Differentiable ℝ T) (label : Differentiable ℝ h.label)
    (z : Angles) (rise : HasFDerivAt (terminal T h.position)
      ((Lifted.row q₀.e (terminal T h.field (z,h.label z))).comp
        (fderiv ℝ (Roof.graph T) (z,h.label z))) (z,h.label z))
    (zero : (terminal T h.field (z,h.label z)).2.1.1 = 0)
    (v : Angles) :
    let F := terminal T h.field (z,h.label z)
    fderiv ℝ (fun y => PressureRows.label (Y y)) z v =
      q₀.e.speed (pressureArgs F) * fderiv ℝ T z v +
        F.2.1.2 0 * v 0 + F.2.1.2 1 * v 1 := by
  intro F
  let j := fun y => (y,h.label y)
  let D := (ContinuousLinearMap.id ℝ Angles).prod (fderiv ℝ h.label z)
  have path : HasFDerivAt j D z := (hasFDerivAt_id _).prodMk (label z).hasFDerivAt
  have step := rise.comp z path
  have read : terminal T h.position ∘ j = (fun y => PressureRows.label (Y y)) :=
    funext (h.terminal_position started)
  rw [← read,step.fderiv]
  change Lifted.row q₀.e F (fderiv ℝ (Roof.graph T) (z,h.label z) (v,fderiv ℝ h.label z v)) = _
  rw [Roof.graph_apply time]
  change (q₀.e.speed (pressureArgs F) - F.2.1.1 * ((symbols q₀.e).coeff F).σ) * fderiv ℝ T z v +
    F.2.1.1 * fderiv ℝ h.label z v + F.2.1.2 0 * v 0 + F.2.1.2 1 * v 1 = _
  rw [show F.2.1.1 = 0 from zero,zero_mul,zero_mul,sub_zero,add_zero]

private theorem placement_small {M H ε : ℝ} {A B : Angles →L[ℝ] ℝ} {F : Q} {speed₀ : ℝ}
    (he : ε ∈ Ioo 0 1) (hH : 0 < H) (speed : |speed₀| ≤ H)
    (angle : dist (pressureArgs F) (MHD.rest,0) ≤ ε^5+M*ε)
    (time : ‖B‖ ≤ ε)
    (eq : ∀ v : Angles, A v = speed₀ * B v + F.2.1.2 0 * v 0 + F.2.1.2 1 * v 1) :
    ‖A‖ ≤ (H+2*(1+|M|))*ε := by
  have he₀ := he.1
  have km : ‖F.2.1.2‖ ≤ (1+|M|)*ε := by
    have h := norm_snd_le (pressureArgs F - (MHD.rest,0))
    rw [dist_eq_norm] at angle
    have h' : ‖F.2.1.2‖ ≤ ε^5+M*ε := by
      simpa only [pressureArgs,Prod.snd_sub,sub_zero] using h.trans angle
    have hp : ε^5 ≤ ε := by
      simpa using pow_le_pow_of_le_one he.1.le he.2.le (show 1 ≤ 5 by decide)
    linarith only [h',hp,mul_le_mul_of_nonneg_right (le_abs_self M) he.1.le]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro v
  have spatial (j : Fin 2) : ‖F.2.1.2 j * v j‖ ≤ (1+|M|)*ε*‖v‖ := by
    rw [norm_mul]
    exact mul_le_mul ((norm_le_pi_norm _ _).trans km) (norm_le_pi_norm _ _)
      (norm_nonneg _) (by positivity)
  have temporal : ‖speed₀ * B v‖ ≤ H*(ε*‖v‖) := by
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul speed ((B.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right time (norm_nonneg _))) (norm_nonneg _) hH.le
  rw [eq]
  exact (norm_add_le _ _).trans
    ((add_le_add ((norm_add_le _ _).trans (add_le_add temporal (spatial 0)))
      (spatial 1)).trans_eq (by ring))

theorem Budget.position_small (w : Budget) (i : Family) (hk : 0 < k) (M : ℝ) :
    ∃ C > (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ r c A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (_h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      0 < t₀ → 0 < r → a 0 = -r → b 0 = r →
      (∀ j : Fin 2, a j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
      Source u q₀ t₀ ε c k A a b → q₀.e = (fixedEigen i).scaled ε →
      (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε) →
      ContDiff ℝ 10 (fun z => PressureRows.label (Y z)) ∧
        ∀ z, ‖fderiv ℝ (fun z => PressureRows.label (Y z)) z‖ ≤ C*ε := by
  obtain ⟨H,hH,price⟩ := contact_speed_bound i M
  refine ⟨H+2*(1+|M|),by positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,price,w.profile_jet i hk,w.final_range i,w.time_c1 i]
    with ε he speed profile range reg
  intro ξ u q₀ a b t₀ κ r c A T Y h started hr left right lo up src row entry
  obtain ⟨label,time,_,_,_,place,der⟩ := profile h started hr left right lo up src
  refine ⟨place,?_⟩
  intro z
  let F := terminal T h.field (z,h.label z)
  let d := h.trial z
  let y := h.center z
  obtain ⟨X,Z,R,D,tr⟩ := (h.sheet z).dynamics.cusp
  rw [h.chart,h.map,h.time] at tr
  obtain ⟨_,eq,_⟩ := h.terminal_matches started z (h.phase z) tr
  have read : F = Z y := eq
  have zero : F.2.1.1 = 0 := by rw [read,tr.spacing]; exact h.zero z
  have close : dist (pressureArgs F) (MHD.rest,0) ≤ ε^5+M*ε := by
    have drift := (range d y (Z y) (tr.packed.tendsto_at y)).1
    apply (dist_triangle _ (q₀.args (atLabel t₀ y)) _).trans
    refine add_le_add ?_ (entry y)
    rw [read,← d.source_args y (src.smooth y) (src.field y)]
    exact (pressureArgs_dist _ (state d.q (d.F (atLabel 0 y)))).trans
      (by rwa [dist_eq_norm])
  have small : ‖fderiv ℝ T z‖ ≤ ε := by
    have mul : 4*κ ≤ 1 := by linarith only [h.small]
    have pow : ε^50 ≤ ε := by
      simpa using pow_le_pow_of_le_one he.1.le he.2.le (show 1 ≤ 50 by decide)
    exact ((reg h lo up).2.2.1 z).trans
      ((mul_le_of_le_one_left (by positivity) mul).trans pow)
  have formula := h.position_contact_deriv started (time.differentiable (by decide))
    (label.differentiable (by decide)) z (der _ (h.label_inside z)) zero
  rw [row] at formula
  exact placement_small he hH (speed F close) close small formula

theorem Budget.position_c1 (w : Budget) (i : Family) (hk : 0 < k) (M : ℝ) :
    ∃ C > (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ r c A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (_h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      0 < t₀ → 0 < r → a 0 = -r → b 0 = r →
      (∀ j : Fin 2, a j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
      Source u q₀ t₀ ε c k A a b → q₀.e = (fixedEigen i).scaled ε →
      (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε) →
      ContDiff ℝ 1 (fun z => PressureRows.label (Y z)) ∧
        ∀ z, ‖fderiv ℝ (fun z => PressureRows.label (Y z)) z‖ ≤ C := by
  obtain ⟨C,hC,price⟩ := w.position_small i hk M
  refine ⟨C,hC,?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,price] with ε he control
  intro ξ u q₀ a b t₀ κ r c A T Y h started hr left right lo up src row entry
  obtain ⟨place,dx⟩ := control h started hr left right lo up src row entry
  exact ⟨place.of_le (by decide),fun z => (dx z).trans (mul_le_of_le_one_right hC.le he.2.le)⟩

#print axioms CenteredPencil.position_contact_deriv
#print axioms Budget.position_small
#print axioms Budget.position_c1
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
