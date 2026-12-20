import Bundle
import VBalance
import Speeds
import LabelG
import Transport
import Polarization

/-!
# From the two graph potentials to the normal system

Only U and Φ are evolved here. The remaining hypotheses define the
stored derivatives, the reference plane and the normalized eigenfield.
The formula for Vₐ will follow from commuting derivatives and projecting.
-/
namespace Cusp.FromGraph
open Frame Normal
open scoped ContDiff Topology
noncomputable section

variable {ι E κ D : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {s : Symbols ι E}
  {u v : D → Q ι E} {x : D} {Φ : D → ℝ}

/-- Local graph equations. The time derivative is taken with the label
and all transverse coordinates fixed. -/
structure Evolution (e : κ → D) (t a : κ) (y : ι → κ) (s : Symbols ι E)
    (u v : D → Q ι E) (Φ : D → ℝ) (x : D) : Prop extends Compatible e a y s u v Φ x where
  shifted : s.ShiftedAt (u x)
  state_t : Chain.mixed e [t] (fun z => (u z).1) =ᶠ[𝓝 x]
    fun z => -Compatible.flux s (u z) - (s.coeff (u z)).σ • longitudinal s (u z)
  phi_t : Chain.mixed e [t] Φ =ᶠ[𝓝 x]
    fun z => s.Λ (Symbols.uk (u z)) - (u z).2.1.1 * (s.coeff (u z)).σ

namespace Evolution
variable (h : Evolution e t a y s u v Φ x)
include h

set_option maxHeartbeats 1600000 in
/-- Compare the two material derivatives of Uₐ before projecting. -/
theorem v_equation :
    VRow (s.coeff (u x)) (s.model (u x))
      (jet e t a y (fun z => (s.coeff (u z)).σ) u v x) := by
  let σ := fun z => (s.coeff (u z)).σ
  let J := fun z => (u z).2.1.1
  let K := fun i z => (u z).2.1.2 i
  let b := jet e t a y σ u v x
  let F := longitudinal s ∘ u
  let G₀ := Compatible.flux s ∘ u
  let DJ := Chain.mixed e [t] J x + σ x * Chain.mixed e [a] J x
  let DK := fun i => Chain.mixed e [t] (K i) x + σ x * Chain.mixed e [a] (K i) x
  let DF := Chain.mixed e [t] F x + σ x • Chain.mixed e [a] F x
  let Ga := Chain.mixed e [a] G₀ x
  have hj : DifferentiableAt ℝ J x := h.toCompatible.graph_at.snd.fst.fst
  have hk (i : ι) : DifferentiableAt ℝ (K i) x :=
    (hasFDerivAt_pi'.mp h.toCompatible.graph_at.hasFDerivAt.snd.fst.snd i).differentiableAt
  have hv : VBalance (s.coeff (u x)) (s.model (u x)) b DJ DK DF Ga := by
    refine ⟨?_, ?_, h.toCompatible.label_G h.shifted t, ?_, ?_, h.toCompatible.compat⟩
    · exact transport_F h.graph.fst h.toCompatible.longitudinal_at h.toCompatible.flux_at
        h.toCompatible.sigma_at h.state_a h.state_t
    · exact h.toCompatible.material_F t (σ x) (G₀ x) h.state_t.self_of_nhds
    · have he := transport_J h.potential hj h.toCompatible.speed_at h.toCompatible.sigma_at
        h.phi_a h.phi_t
      rw [h.toCompatible.speed_a] at he
      exact he
    · intro i
      have he := transport_K h.potential hj (hk i) h.toCompatible.speed_at
        h.toCompatible.sigma_at h.phi_a (h.phi_y i) h.phi_t
      rw [h.toCompatible.speed_y i] at he
      exact he
  exact hv.row

/-- Supply every differential hypothesis of the normal solve. -/
theorem onGraph : NormalRows.OnGraph e t a y s.coeff s.model u v x := by
  have hp := h.plane.self_of_nhds.1
  exact ⟨h.regular.inputs h.shifted h.toCompatible.graph_at h.toCompatible.reference_at
      h.plane h.toCompatible.transverse,
    h.toCompatible.raw t h.v_equation, h.toCompatible.unit,
    congrArg Prod.fst hp, fun i => congrFun (congrArg Prod.snd hp) i⟩

end Evolution
end
end Cusp.FromGraph
