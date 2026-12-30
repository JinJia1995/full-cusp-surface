import MHDFourCusp.EntranceCellSample

/-!
# Uniform first derivatives of the reference in pressure coordinates

We estimate the time and longitudinal derivatives on the incoming
rectangle. In particular Φₜ is bounded even where its longitudinal
derivative J is very small.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (weighted jetAt Selection db dy HasD)
open MHD.CartesianEnergy (perturbedProblem)
open scoped ContDiff
variable {ρ L B : ℝ} {i : Family}
open MHD.PressureRows (D)
namespace Sample
variable (c : Sample i ρ L B)

local notation "Σ₀" => Sample i ρ L B
local notation "𝓕" => incoming i ρ L B
local notation "X" => PlaneEquations.Point

theorem εpow (n : ℕ) : Uniform 𝓕 (fun c : Σ₀ => c.ε^n) :=
  Uniform.tendsto (amplitude.pow n)

theorem tends_pow {n : ℕ} (hn : n ≠ 0) : Tendsto (fun c : Σ₀ => c.ε^n) 𝓕 (𝓝 0) := by
  simpa [hn] using (amplitude (i := i) (ρ := ρ) (L := L) (B := B)).pow n

theorem tderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E} {u : E}
    (hd : DifferentiableAt ℝ f c.v)
    (ht : HasDerivWithinAt (fun s => f (s,c.v.2)) u (Ioc c.start (c.τ i)) c.v.1) :
    D (1,0) f c.v = u := by
  have hh := (hasDerivAt_id' c.v.1).prodMk (hasDerivAt_const c.v.1 c.v.2)
  exact (hd.hasFDerivAt.comp_hasDerivAt (f := fun s => (s,c.v.2)) c.v.1 hh).unique
    (ht.hasDerivAt (Ioc_mem_nhds c.interior_time.1 c.interior_time.2))

theorem bderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E} {u : E}
    (hd : DifferentiableAt ℝ f c.v) (hb : HasDerivAt (fun s => f (c.v.1,s)) u c.v.2) :
    D (0,1) f c.v = u :=
  (hd.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const c.v.2 c.v.1).prodMk
    (hasDerivAt_id' c.v.2))).unique hb

theorem two {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Σ₀ → X → E}
    (hd : ∀ c, DifferentiableAt ℝ (f c) c.v)
    (hv : Uniform 𝓕 (fun c => f c c.v)) (ht : Uniform 𝓕 (fun c => D (1,0) (f c) c.v))
    (hb : Uniform 𝓕 (fun c => D (0,1) (f c) c.v)) (a : X) : Along 𝓕 v a f := by
  refine ⟨Eventually.of_forall hd,hv,?_⟩
  apply (((Uniform.const 𝓕 a.1).smul ht).add ((Uniform.const 𝓕 a.2).smul hb)).congr
  refine Eventually.of_forall fun c => ?_
  change a.1 • fderiv ℝ (f c) c.v (1,0) + a.2 • fderiv ℝ (f c) c.v (0,1) = _
  rw [← map_smul,← map_smul,← map_add,show a.1 • ((1,0):X) + a.2 • ((0,1):X) = a by
    ext <;> simp]
  rfl

theorem tend_Z : Tendsto (fun c : Σ₀ => c.w.Z c.v) 𝓕 (𝓝 rest) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht := amplitude (i := i) (ρ := ρ) (L := L) (B := B)
  exact squeeze_zero (g := fun c => L*c.ε) (fun _ => dist_nonneg) (fun c => by
    rw [dist_eq_norm]
    exact c.accuracy.state) (by simpa using ht.const_mul L)

theorem unif_σ : Uniform 𝓕 (fun c : Σ₀ => c.w.σ c.v) := by
  refine ((Uniform.const 𝓕 L).mul (εpow 2)).smaller (Eventually.of_forall fun c => ?_)
  exact (show ‖c.w.σ c.v‖ ≤ L*c.ε^2 by rw [Real.norm_eq_abs]; exact c.accuracy.drift).trans
    (le_abs_self _)

theorem unif_V : Uniform 𝓕 (fun c : Σ₀ => c.w.V c.v) :=
  ((Uniform.const 𝓕 L).mul (εpow 3)).smaller (Eventually.of_forall fun c =>
    c.accuracy.residual.trans (le_abs_self _))

theorem unif_J : Uniform 𝓕 (fun c : Σ₀ => c.w.J c.v) :=
  Uniform.of_le (C := price i ρ) (Eventually.of_forall fun c => by
    rw [Real.norm_eq_abs,abs_of_pos c.J_bounds.1]
    exact c.J_bounds.2)

theorem unif_N : Uniform 𝓕 (fun c : Σ₀ => c.w.N c.v) := by
  have hn := tend_Z (i := i) (ρ := ρ) (L := L) (B := B)
  have hv := Uniform.tendsto (((fixedSelection i).branch.smooth.self_of_nhds.2.1.continuousAt.tendsto).comp
    (hn.prodMk_nhds (tendsto_const_nhds (x := (0:PressureRows.Slopes)))))
  apply (((Uniform.tendsto amplitude).smul hv).add (unif_J.smul unif_V)).congr
  refine Eventually.of_forall fun c => ?_
  have hz : dist (c.w.Z c.v) rest < (fixedSelection i).r := by
    rw [dist_eq_norm]
    exact c.accuracy.state.trans_lt c.flat
  change c.ε • (fixedSelection i).e.vector (c.w.Z c.v,0) + _ = c.w.N c.v
  rw [c.w.N_eq c.box,((fixedSelection i).flat _ hz).2,← normalized_scale]
  rfl

theorem along_Z (a : X) : Along 𝓕 v a (fun c : Σ₀ => c.w.Z) := by
  refine two (f := fun c : Σ₀ => c.w.Z) (fun c => c.smooth c.w.smooth_Z) (Uniform.tendsto tend_Z) ?_ ?_ a
  · have ht := Uniform.tendsto ((smooth_transport i rest_oblique).continuousAt.tendsto.comp
      (tend_Z (i := i) (ρ := ρ) (L := L) (B := B)))
    apply ((ht.apply unif_V).sub (unif_σ.smul unif_N)).congr
    refine Eventually.of_forall fun c => ?_
    exact (congrArg (fun x => transport i (c.w.Z c.v) (c.w.V c.v) - c.w.σ c.v • x)
      (c.w.N_eq c.box)).trans (c.tderiv (c.smooth c.w.smooth_Z) (c.w.state_evolution c.box)).symm
  apply unif_N.congr
  exact Eventually.of_forall fun c =>
    (c.bderiv (c.smooth c.w.smooth_Z) (c.w.numerator c.box)).symm

theorem along_J (a : X) : Along 𝓕 v a (fun c : Σ₀ => c.w.J) := by
  refine two (f := fun c : Σ₀ => c.w.J) (fun c => c.smooth c.w.smooth_J) unif_J ?_ ?_ a
  · refine Uniform.of_le (C := 3*i.k/2) (Eventually.of_forall fun c => ?_)
    rw [c.tderiv (c.smooth c.w.smooth_J) (c.w.J_time c.box),Real.norm_eq_abs]
    obtain ⟨h₁,h₂⟩ := (c.hg.compression _ c.box.1 _ c.label.le).2
    change c.ε*i.k/2 ≤ -c.w.Jt c.v at h₁
    change -c.w.Jt c.v ≤ 3*c.ε*i.k/2 at h₂
    have h₃ := mul_le_mul_of_nonneg_right c.small i.k_pos.le
    rw [abs_of_nonpos (by linarith only [h₁,mul_pos c.pos i.k_pos])]
    linarith only [h₂,h₃]
  refine Uniform.of_le (C := L*(ρ+1)) (Eventually.of_forall fun c => ?_)
  rw [c.bderiv (c.smooth c.w.smooth_J) (c.w.J_label c.box),Real.norm_eq_abs]
  apply c.accuracy.first.trans
  refine mul_le_mul_of_nonneg_left (add_le_add c.label.le ?_) c.hg.cost.le
  exact (mul_le_of_le_one_left (sub_nonneg.mpr c.interior_time.2.le) c.small).trans
    (by change c.τ i-c.s ≤ 1; linarith only [c.time.1])

theorem velocity : Uniform 𝓕 (fun c : Σ₀ => D (1,0) c.w.Φ c.v) := by
  have hv := Uniform.tendsto ((eigenvalue_smooth i rest_oblique).continuousAt.tendsto.comp
    (tend_Z (i := i) (ρ := ρ) (L := L) (B := B)))
  apply (hv.sub (unif_J.mul unif_σ)).congr
  exact Eventually.of_forall fun c =>
    (c.tderiv (c.smooth c.w.smooth_Φ) (c.w.front c.box)).symm

theorem spatial_D (j : Fin 3) :
    HasD c.p (Divergence.dx j) c.G
      (if j = 0 then c.w.J c.v • db else Divergence.dx j) := by
  apply (c.G_D _).change
  cases j using Fin.cases with
  | zero =>
    rw [if_pos rfl,show planeProj (Divergence.dx 0) = _ from planeProj_long,
      c.bderiv (c.smooth c.w.smooth_Φ) (c.w.spacing c.box),
      show PressureRows.label (Divergence.dx 0) = 1 from PressureRows.label_b,
      sub_smul,one_smul,show Divergence.dx 0 = db from rfl,add_sub_cancel]
  | succ j =>
    rw [if_neg (Fin.succ_ne_zero j),show planeProj (Divergence.dx j.succ) = _ from planeProj_trans j,
      show PressureRows.label (Divergence.dx j.succ) = 0 from PressureRows.label_y j,
      D,map_zero,sub_zero,zero_smul,add_zero]

theorem time_D :
    HasD c.p Divergence.dt c.G (Divergence.dt + D (1,0) c.w.Φ c.v • db) := by
  apply (c.G_D _).change
  rw [show planeProj Divergence.dt = _ from planeProj_time,PressureRows.label_t,sub_zero]

end Sample

end MHDFourCusp.Terminal.EntranceCell
end
