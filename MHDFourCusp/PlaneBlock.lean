import MHDFourCusp.Rest
import MHDFourCusp.Branches
import MHDFourCusp.Projection
import MHDFourCusp.Divergence
import Mathlib.Tactic.FinCases

/-!
# The coplanar block and its four characteristic families

Section 3, equations `ip:system`, `ip:symbol` and `ip:column`.
We keep the ambient eight-dimensional state space. The plane conditions
on states are affine. Their derivatives belong to a fixed linear space,
on which the four physical dual rows recover every vector coefficient.
-/

set_option autoImplicit false

namespace MHDFourCusp.MHD.PlaneBlock

open scoped ContDiff
open Filter Topology
noncomputable section

/-- The normal induction and entropy are fixed. The two out-of-plane
components vanish. -/
def Plane (b : ℝ) (u : State) : Prop :=
  u (mag 0) = b ∧ u S = Real.log (3/5) ∧ u (v 2) = 0 ∧ u (mag 2) = 0

/-- The allowed first variations have components p, v₁, v₂, B₂. -/
def tangent : Submodule ℝ State where
  carrier := {z | z (mag 0) = 0 ∧ z S = 0 ∧ z (v 2) = 0 ∧ z (mag 2) = 0}
  zero_mem' := ⟨rfl, rfl, rfl, rfl⟩
  add_mem' := by
    rintro x y ⟨a,b,c,d⟩ ⟨e,f,g,h⟩
    simp only [Set.mem_setOf_eq, PiLp.add_apply, a,b,c,d,e,f,g,h,add_zero,and_self]
  smul_mem' := by
    rintro a x ⟨e,f,g,h⟩
    simp only [Set.mem_setOf_eq, PiLp.smul_apply, e,f,g,h,smul_zero,and_self]

theorem mem_tangent (z : State) :
    z ∈ tangent ↔ z (mag 0) = 0 ∧ z S = 0 ∧ z (v 2) = 0 ∧ z (mag 2) = 0 := Iff.rfl

variable {u z w : State} {b : ℝ}

theorem rho_plane (h : Plane b u) : rho u = (gamma * u p) ^ (3 / 5 : ℝ) := by
  rw [rho, h.2.1, Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 3/5)]
  congr 1
  unfold gamma
  ring

theorem tangent_preserved (h : u (mag 2) = 0) (hz : z ∈ tangent) :
    longitudinal u z ∈ tangent := by
  obtain ⟨hb,hs,hv,hm⟩ := (mem_tangent z).mp hz
  rw [mem_tangent]
  simp only [longitudinal, symbol_apply, coupling_magnetic, coupling_entropy,
    coupling_velocity, show (2 : Fin 3) ≠ 0 by decide, if_false, h,hb,hs,hv,hm]
  simp

/-- Record the four free components in the order of the plane matrix. -/
def read : State →ₗ[ℝ] (Fin 4 → ℝ) :=
  LinearMap.pi (fun i => (coord (![p, v 0, v 1, mag 1] i)).toLinearMap)

theorem read_apply (x : State) : read x = ![x p, x (v 0), x (v 1), x (mag 1)] := by
  funext j
  fin_cases j <;> rfl

theorem read_inj (hz : z ∈ tangent) (hw : w ∈ tangent) (he : read z = read w) : z = w := by
  obtain ⟨zb,zs,zv,zm⟩ := (mem_tangent z).mp hz
  obtain ⟨wb,ws,wv,wm⟩ := (mem_tangent w).mp hw
  apply PiLp.ext
  rintro (_ | j | j | _)
  · exact congrFun he 0
  · fin_cases j
    · exact congrFun he 1
    · exact congrFun he 2
    · exact zv.trans wv.symm
  · fin_cases j
    · exact zb.trans wb.symm
    · exact congrFun he 3
    · exact zm.trans wm.symm
  · exact zs.trans ws.symm

/-- The four rows of the matrix C in `ip:system`. -/
def action (u : State) (b : ℝ) (Z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![u (v 0) * Z 0 + gamma * u p * Z 1,
    Z 0 / rho u + u (v 0) * Z 1 + u (mag 1) * Z 3 / rho u,
    u (v 0) * Z 2 - b * Z 3 / rho u,
    u (mag 1) * Z 1 - b * Z 2 + u (v 0) * Z 3]

theorem read_symbol (hu : Plane b u) (hz : z ∈ tangent) :
    read (longitudinal u z) = action u b (read z) := by
  rw [read_apply, read_apply z]
  obtain ⟨hb,_,_,hm⟩ := (mem_tangent z).mp hz
  funext j
  fin_cases j <;>
    simp [action, longitudinal, symbol_apply, coupling_pressure, coupling_velocity,
      coupling_magnetic, total_apply, Fin.sum_univ_three, hb, hm, hu.1, div_eq_mul_inv] <;> ring

theorem reduced_iff (hu : Plane b u) (hw : w ∈ tangent) (hz : z ∈ tangent) :
    w + longitudinal u z = 0 ↔ read w + action u b (read z) = 0 := by
  rw [← read_symbol hu hz, ← map_add]
  constructor
  · intro he; rw [he, map_zero]
  · intro he
    exact read_inj (tangent.add_mem hw (tangent_preserved hu.2.2.2 hz)) tangent.zero_mem
      (he.trans (map_zero read).symm)

theorem metric_plane (hz : z ∈ tangent) (hw : w ∈ tangent) (u : State) :
    metric u z w = (gamma * u p)⁻¹ * (z p * w p) +
      rho u * (z (v 0) * w (v 0)) + rho u * (z (v 1) * w (v 1)) +
      z (mag 1) * w (mag 1) := by
  obtain ⟨hb,hs,hv,hm⟩ := (mem_tangent z).mp hz
  obtain ⟨hb',hs',hv',hm'⟩ := (mem_tangent w).mp hw
  rw [metric_blocks]
  simp only [Fin.sum_univ_three, hb,hs,hv,hm,hb',hs',hv',hm']
  ring

/-- The dispersion equation on the four-component plane. -/
theorem dispersion (i : Family) (h : Plane b u) (hu : u ∈ oblique) :
    (relSpeed i u ^ 2 - gamma * u p / rho u) * (relSpeed i u ^ 2 - b ^ 2 / rho u) =
    relSpeed i u ^ 2 * (u (mag 1) ^ 2 / rho u) := by
  rw [relSpeed_sq i hu]
  simpa only [sound, alfven, tang, h.1, h.2.2.2, sq, zero_mul, add_zero]
    using sqSpeed_eq i hu

theorem column_plane (i : Family) (h : Plane b u) :
    read (column i u) =
      ![gamma * u p, relSpeed i u,
        -(b * relSpeed i u) / (rho u * (sqSpeed i u - alfven u)) * u (mag 1),
        sqSpeed i u / (sqSpeed i u - alfven u) * u (mag 1)] := by
  rw [read_apply, column_p, column_v0, column_v i u (by decide : (1 : Fin 3) ≠ 0),
    column_mag i u (by decide : (1 : Fin 3) ≠ 0), h.1]

theorem column_mem (i : Family) (h : u (mag 2) = 0) : column i u ∈ tangent := by
  rw [mem_tangent, column_v i u (by decide : (2 : Fin 3) ≠ 0),
    column_mag i u (by decide : (2 : Fin 3) ≠ 0), h]
  simp

def synth (u : State) : (Family → ℝ) →ₗ[ℝ] State where
  toFun a := ∑ i, a i • column i u
  map_add' := by intros; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' := by intros; simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_smul,
    smul_eq_mul]

theorem synth_apply (u : State) (a : Family → ℝ) :
    synth u a = ∑ i, a i • column i u := rfl

theorem synth_mem (h : u (mag 2) = 0) (a : Family → ℝ) : synth u a ∈ tangent := by
  rw [synth_apply]
  exact tangent.sum_mem fun i _ => tangent.smul_mem (a i) (column_mem i h)

theorem row_synth (hu : u ∈ oblique) (a : Family → ℝ) (i : Family) :
    magnetosonicRow i u (synth u a) = a i := by
  rw [synth_apply, map_sum]
  simp only [map_smul, smul_eq_mul, magnetosonicRow_pair _ _ hu, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem columns_independent (hu : u ∈ oblique) :
    LinearIndependent ℝ (fun i => column i u) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a he i
  change synth u a = 0 at he
  rw [← row_synth hu a i, he, map_zero]

/-- Both index spaces have dimension four. Injectivity follows by testing
against the normalized magnetosonic rows, so every four-tuple occurs. -/
theorem read_synth_surjective (hu : u ∈ oblique) (h : u (mag 2) = 0) :
    Function.Surjective (read.comp (synth u)) := by
  have hd : Module.finrank ℝ (Family → ℝ) = Module.finrank ℝ (Fin 4 → ℝ) := by
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin]
    decide
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp
  intro a b he
  have he' := read_inj (synth_mem h a) (synth_mem h b) he
  funext i
  rw [← row_synth hu a i, ← row_synth hu b i, he']

/-- Every allowed variation, in particular any spatial derivative of a
plane state, has a unique expansion in the four physical columns. -/
theorem decompose (hu : u ∈ oblique) (h : u (mag 2) = 0) (hz : z ∈ tangent) :
    z = ∑ i, magnetosonicRow i u z • column i u := by
  obtain ⟨a, ha⟩ := read_synth_surjective hu h (read z)
  have he := read_inj (synth_mem h a) hz ha
  have hc (i : Family) : magnetosonicRow i u z = a i := he ▸ row_synth hu a i
  simp only [hc]
  exact he.symm

theorem columns_span (hu : u ∈ oblique) (h : u (mag 2) = 0) :
    Submodule.span ℝ (Set.range (fun i => column i u)) = tangent := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact column_mem i h
  · intro z hz
    rw [decompose hu h hz]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

theorem symbol_decompose (hu : u ∈ oblique) (h : u (mag 2) = 0) (hz : z ∈ tangent) :
    longitudinal u z = ∑ i, (eigenvalue i u * magnetosonicRow i u z) • column i u := by
  conv_lhs => rw [decompose hu h hz, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, column_eigen i hu, smul_smul, mul_comm]

/-- Smoothness refers to the ambient system, so this decomposition can
be differentiated even though the constrained state set is affine. -/
theorem smooth_mode (i : Family) (hu : u ∈ oblique) (z : State) :
    ContDiffAt ℝ ∞ (fun w => magnetosonicRow i w z • column i w) u :=
  ((magnetosonicRow_smooth i hu).clm_apply contDiffAt_const).smul (column_smooth i hu)

def characteristicEquiv (hu : u ∈ oblique) (h : u (mag 2) = 0) :
    (Family → ℝ) ≃ₗ[ℝ] tangent where
  toLinearMap := (synth u).codRestrict tangent (synth_mem h)
  invFun z i := magnetosonicRow i u z
  left_inv a := funext (row_synth hu a)
  right_inv z := Subtype.ext (decompose hu h z.property).symm

theorem tangent_finrank : Module.finrank ℝ tangent = 4 := by
  rw [← (characteristicEquiv rest_oblique rest_mag2).finrank_eq, Module.finrank_pi]
  decide

section Differentiation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : E → State} {x : E}

private theorem derivative_of_fixed (hU : DifferentiableAt ℝ U x) (k : Slot) {c : ℝ}
    (hc : ∀ᶠ y in 𝓝 x, U y k = c) (a : E) : fderiv ℝ U x a k = 0 := by
  have he : coord k ∘ U =ᶠ[𝓝 x] (fun _ => c) := hc
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [((coord k).hasFDerivAt.comp x hU.hasFDerivAt).fderiv, fderiv_const] at hd
  exact DFunLike.congr_fun hd a

theorem derivative_tangent (hU : DifferentiableAt ℝ U x)
    (hc : ∀ᶠ y in 𝓝 x, Plane b (U y)) (a : E) : fderiv ℝ U x a ∈ tangent :=
  ⟨derivative_of_fixed hU _ (hc.mono fun _ h => h.1) a,
   derivative_of_fixed hU _ (hc.mono fun _ h => h.2.1) a,
   derivative_of_fixed hU _ (hc.mono fun _ h => h.2.2.1) a,
   derivative_of_fixed hU _ (hc.mono fun _ h => h.2.2.2) a⟩

theorem derivative_decompose (hU : DifferentiableAt ℝ U x)
    (hc : ∀ᶠ y in 𝓝 x, Plane b (U y)) (hu : U x ∈ oblique) (a : E) :
    fderiv ℝ U x a =
      ∑ i, magnetosonicRow i (U x) (fderiv ℝ U x a) • column i (U x) :=
  decompose hu hc.self_of_nhds.2.2.2 (derivative_tangent hU hc a)

end Differentiation

theorem seed_mem : seed ∈ tangent := by simp [mem_tangent, seed]

theorem profile_mem (x : ℝ) : profile x ∈ tangent :=
  tangent.smul_mem _ seed_mem

theorem data_plane (ε x : ℝ) : Plane 1 (data ε x) := by
  obtain ⟨_,hv,hb,hs⟩ := data_components ε x
  simp [Plane, hv, hb, hs]

theorem data_derivative_mem (ε x : ℝ) : deriv (data ε) x ∈ tangent := by
  rw [(data_hasDerivAt ε x).deriv]
  exact tangent.smul_mem _ (tangent.smul_mem _ seed_mem)

/-- Projections at the fixed rest state recover the single prescribed
profile. There are no independent choices of data for the four families. -/
theorem profile_decompose (x : ℝ) :
    profile x = ∑ i : Family, (i.projection * Bump.ψ x) • column i rest := by
  have h := decompose rest_oblique rest_mag2 (profile_mem x)
  simpa only [← projected_eq, projected] using h

theorem data_derivative_rest (ε x : ℝ) :
    deriv (data ε) x = ∑ i : Family, (ε * deriv (projected i) x) • column i rest := by
  have h := decompose rest_oblique rest_mag2 (data_derivative_mem ε x)
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [(data_hasDerivAt ε x).deriv, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    projection_seed, projected_deriv, mul_comm (deriv Bump.ψ x)]

/-- At nonzero amplitude the rows and columns here are evaluated at the
actual datum, in contrast with the linearized expansion at rest. -/
theorem data_derivative (ε : ℝ) (hε : 0 ≤ ε) (x : ℝ) :
    deriv (data ε) x = ∑ i : Family,
      (ε * deriv Bump.ψ x * magnetosonicRow i (data ε x) seed) • column i (data ε x) := by
  have h := decompose (data_oblique hε x) (data_plane ε x).2.2.2 (data_derivative_mem ε x)
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [(data_hasDerivAt ε x).deriv, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]

section Lift

/-- Project a Cartesian spacetime point to (t,x). -/
def tx : Divergence.Point →L[ℝ] ℝ × ℝ :=
  (Cusp.Cartesian.time 2).prod (Cusp.Cartesian.longitudinal 2)

@[simp] theorem tx_dt : tx Divergence.dt = (1,0) := by
  ext <;> simp [tx, Cusp.Cartesian.time, Cusp.Cartesian.longitudinal, Divergence.dt,
    Cusp.Cartesian.e]

@[simp] theorem tx_dx : tx (Divergence.dx 0) = (0,1) := by
  ext <;> simp [tx, Cusp.Cartesian.time, Cusp.Cartesian.longitudinal, Divergence.dx,
    Cusp.Cartesian.e]

@[simp] theorem tx_transverse (j : Fin 2) : tx (Divergence.dx j.succ) = 0 := by
  ext <;> simp [tx, Cusp.Cartesian.time, Cusp.Cartesian.longitudinal, Divergence.dx,
    Cusp.Cartesian.e, Pi.single_apply]

variable {U : ℝ × ℝ → State} {q : Divergence.Point}

theorem lift_derivative (hU : DifferentiableAt ℝ U (tx q)) (a : Divergence.Point) :
    fderiv ℝ (U ∘ tx) q a = fderiv ℝ U (tx q) (tx a) := by
  rw [(hU.hasFDerivAt.comp q tx.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]

theorem lift_residual (hU : DifferentiableAt ℝ U (tx q)) :
    residual ((U ∘ tx) q) (fderiv ℝ (U ∘ tx) q Divergence.dt) (Divergence.spatial (U ∘ tx) q) =
      fderiv ℝ U (tx q) (1, 0) + longitudinal (U (tx q)) (fderiv ℝ U (tx q) (0, 1)) := by
  rw [residual_split]
  simp only [Divergence.spatial, lift_derivative hU, tx_dt, tx_dx, tx_transverse, map_zero,
    Finset.sum_const_zero, add_zero, Function.comp_apply]

theorem lift_constraint (hU : DifferentiableAt ℝ U (tx q))
    (hc : ∀ᶠ y in 𝓝 (tx q), Plane b (U y)) :
    Divergence.divB (U ∘ tx) q = 0 := by
  rw [Divergence.divB_eq (hU.comp q tx.differentiableAt), Fin.sum_univ_succ]
  have hb := ((mem_tangent _).mp (derivative_tangent hU hc (0,1))).1
  simp only [Divergence.spatial, lift_derivative hU, tx_transverse, tx_dx, map_zero, hb,
    PiLp.zero_apply, Finset.sum_const_zero, add_zero]

/-- Exactly the four rows in the manuscript are needed to solve the full
Cartesian evolution system with the induction constraint. No transverse
equation is imposed on the lifted field. -/
theorem lifted_system_iff (hU : DifferentiableAt ℝ U (tx q))
    (hc : ∀ᶠ y in 𝓝 (tx q), Plane b (U y)) (hu : U (tx q) ∈ Ω) :
    (Divergence.SolvesAt (U ∘ tx) q ∧ Divergence.divB (U ∘ tx) q = 0) ↔
      read (fderiv ℝ U (tx q) (1, 0)) +
        action (U (tx q)) b (read (fderiv ℝ U (tx q) (0, 1))) = 0 := by
  rw [Divergence.SolvesAt, lift_constraint hU hc, lift_residual hU,
    reduced_iff hc.self_of_nhds (derivative_tangent hU hc _) (derivative_tangent hU hc _)]
  simp only [Function.comp_apply, hu, true_and, and_true]

end Lift

end
end MHDFourCusp.MHD.PlaneBlock

