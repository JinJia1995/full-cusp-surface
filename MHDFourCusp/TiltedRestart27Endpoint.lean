import MHDFourCusp.TiltedRestart27Interchange
import MHDFourCusp.TiltedRestart27CoreModulus

/-!
# Limits of the signed two-sided error and the packed contact state

The branch and pressure row stay fixed while the smoothing index
changes. The argument for continuity of the eigenvector is on its
original spectral neighborhood. Both the terminal spacing and the
scaled residual are retained at the limiting state.
-/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology
open PressureWord (Q)
open PressureWord.Top.Joint.Fiber (pressureArgs)
open PressureWord.Top.Joint.Collar (fixedEigen)
open CubeTrace (signedRealCubeRoot)
open scoped ContDiff

variable {U : ℕ → State} {G : ℕ → ℝ} {ε t₀ τ K A x X H M β k B : ℝ}
    {i : Family} {v : State}

theorem trace_inequality {f : ℕ → ℝ → State} {u : ℝ → State}
    (start : t₀ < τ) (times : Tendsto G along (𝓝 τ))
    (data : ∀ᶠ j in along,
      (∀ t ∈ Ico t₀ (G j), ∀ s ∈ Ico t₀ (G j), ‖f j t-f j s‖^3 ≤ K*|t-s|) ∧
      Tendsto (f j) (𝓝[<] (G j)) (𝓝 (U j)))
    (limits : ∀ t ∈ Ioo t₀ τ, Tendsto (fun j => f j t) along (𝓝 (u t))) :
    Tendsto U along (𝓝 (limUnder (𝓝[<] τ) u)) ∧
    Tendsto u (𝓝[<] τ) (𝓝 (limUnder (𝓝[<] τ) u)) ∧
    ∀ t ∈ Ioo t₀ τ, ‖u t-limUnder (𝓝[<] τ) u‖^3 ≤ K*|t-τ| :=
  interchange start times
    (data.mono fun j hj t ht => endpoint_price ht (hj.1 t ht) hj.2) limits

theorem profile_limit {Z R : ℕ → State} {Y b : ℕ → ℝ} {z r : State}
    (hβ : 0 < β) (trace : Tendsto U along (𝓝 v))
    (state : Tendsto Z along (𝓝 z)) (ray : Tendsto R along (𝓝 r))
    (position : Tendsto Y along (𝓝 X)) (opening : Tendsto b along (𝓝 β))
    (estimate : ∀ᶠ j in along, ‖U j - Z j -
      (((b j)^((1:ℝ)/3))⁻¹ * signedRealCubeRoot (x-Y j)) • R j‖ ≤
      A*ε*|x-Y j|^(2/3:ℝ)) :
    ‖v-z-((β^((1:ℝ)/3))⁻¹ * signedRealCubeRoot (x-X)) • r‖ ≤
      A*ε*|x-X|^(2/3:ℝ) := by
  have op := (opening.rpow_const (Or.inl hβ.ne' : β ≠ 0 ∨ (0:ℝ) ≤ 1/3)).inv₀
    (Real.rpow_pos_of_pos hβ _).ne'
  have root := (root_continuous.tendsto _).comp (position.const_sub x)
  have pay := ((position.const_sub x).abs.rpow_const
    (Or.inr (by norm_num) : |x-X| ≠ 0 ∨ (0:ℝ) ≤ 2/3)).const_mul (A*ε)
  exact le_of_tendsto_of_tendsto ((trace.sub state).sub ((op.mul root).smul ray) |>.norm)
    pay estimate

theorem branch_near (i : Family) (M : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ v : Q,
      dist (pressureArgs v) (MHD.rest,0) ≤ ε^5+M*ε →
      ContinuousAt (fixedEigen i).vector (pressureArgs v) := by
  have reg : ContDiffAt ℝ ∞ (fixedEigen i).vector (MHD.rest,0) :=
    (Terminal.fixedSelection i).branch.smooth.self_of_nhds.2.1
  have live := (reg.of_le (show (0:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
  obtain ⟨δ,hδ,inside⟩ := Metric.eventually_nhds_iff.mp live
  have fee : ∀ᶠ ε : ℝ in 𝓝 0, ε^5 + M*ε < δ :=
    (show ContinuousAt (fun e : ℝ => e^5+M*e) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using hδ)
  filter_upwards [fee.filter_mono nhdsWithin_le_nhds] with ε room v hv
  exact (inside (hv.trans_lt room)).continuousAt

theorem packed_limit {Z : ℕ → Q} {Y : ℕ → ℝ}
    (near : ∀ v : Q, dist (pressureArgs v) (MHD.rest,0) ≤ ε^5+M*ε →
      ContinuousAt (fixedEigen i).vector (pressureArgs v))
    (bounds : ∀ j, Y j ∈ Icc (k/6) ((B+2)/6))
    (paid : ∀ j, ‖Z j‖ ≤ B+2 ∧ (Z j).2.1.1 = 0 ∧
      dist (pressureArgs (Z j)) (MHD.rest,0) ≤ ε^5+M*ε ∧ ‖(Z j).2.2.1‖ ≤ (B+1)*ε ∧
      let R := ε • (fixedEigen i).vector (pressureArgs (Z j))
      ((fixedEigen i).scaled ε).ℓ R = 1 ∧ ε ≤ ‖(fixedEigen i).ℓ‖*‖R‖ ∧ ‖R‖ ≤ H*ε) :
    ∃ β : ℝ, ∃ v : Q, β ∈ Icc (k/6) ((B+2)/6) ∧
      ‖v‖ ≤ B+2 ∧ v.2.1.1 = 0 ∧
      dist (pressureArgs v) (MHD.rest,0) ≤ ε^5+M*ε ∧ ‖v.2.2.1‖ ≤ (B+1)*ε ∧
      Tendsto Y along (𝓝 β) ∧ Tendsto Z along (𝓝 v) ∧
      let R := ε • (fixedEigen i).vector (pressureArgs v)
      Tendsto (fun j => ε • (fixedEigen i).vector (pressureArgs (Z j))) along (𝓝 R) ∧
      ((fixedEigen i).scaled ε).ℓ R = 1 ∧ ε ≤ ‖(fixedEigen i).ℓ‖*‖R‖ ∧ ‖R‖ ≤ H*ε := by
  let β := limUnder along Y
  let v := limUnder along Z
  have lim : Tendsto Z along (𝓝 v) := bounded (fun j (_ : ℝ) => Z j) 0
    (Eventually.of_forall fun j => (paid j).1)
  obtain ⟨lo,time⟩ := chosen (fun j (_ : ℝ) => Y j) 0 isCompact_Icc
    (Eventually.of_forall fun j => bounds j)
  have args : Tendsto (fun j => pressureArgs (Z j)) along (𝓝 (pressureArgs v)) :=
    lim.fst_nhds.prodMk_nhds lim.snd_nhds.fst_nhds.snd_nhds
  have place := le_of_tendsto (args.dist (tendsto_const_nhds (x := (MHD.rest,0))))
    (Eventually.of_forall fun j => (paid j).2.2.1)
  have ray := ((near v place).tendsto.comp args).const_smul ε
  refine ⟨β,v,lo,le_of_tendsto lim.norm (Eventually.of_forall fun j => (paid j).1),
    ?_,place,?_,time,lim,ray,?_,?_,?_⟩
  · exact tendsto_nhds_unique lim.snd_nhds.fst_nhds.fst_nhds
      (tendsto_const_nhds.congr' (Eventually.of_forall fun j => (paid j).2.1.symm))
  · exact le_of_tendsto lim.snd_nhds.snd_nhds.fst_nhds.norm (Eventually.of_forall fun j => (paid j).2.2.2.1)
  · exact tendsto_nhds_unique ((((fixedEigen i).scaled ε).ℓ.continuous.tendsto _).comp ray)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun j => (paid j).2.2.2.2.1.symm))
  · exact ge_of_tendsto (ray.norm.const_mul ‖(fixedEigen i).ℓ‖)
      (Eventually.of_forall fun j => (paid j).2.2.2.2.2.1)
  · exact le_of_tendsto ray.norm (Eventually.of_forall fun j => (paid j).2.2.2.2.2.2)

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.profile_limit
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.packed_limit
