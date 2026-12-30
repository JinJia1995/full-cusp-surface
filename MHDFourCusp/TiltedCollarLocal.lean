import MHDFourCusp.TiltedCollarDatum
import MHDFourCusp.CollarExteriorLocal

/-!
# Genuine small physical cylinders for the shrinking side strips

The only data bound in the existence theorem is a spatial one on the
incoming ball. The time, field bounds and smallness threshold are
chosen before the centre, initial field and integer scale. Neither an
old spacetime collar nor any energy bound at positive time is assumed.
-/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 8200
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
open Cusp Set Filter Topology Cartesian
open Fiber (atLabel)
open Divergence (Field SolvesAt)
open Terminal.EntranceCell (exterior_local_from_germs)
open scoped ContDiff

variable {η B ε ρ : ℝ} {m L : ℕ}

structure LocalPatch (v : Field) (f : Strip.Point 2 → State) (s : ℝ)
    (x : Strip.Point 2) (σ τ ε η A : ℝ) (m : ℕ) : Prop where
  smooth : ContDiff ℝ ∞ v
  periodic : ∀ j : Fin 2, Function.Periodic v ((2*Real.pi) • e (some j.succ))
  trace : ∀ p : Point, time 2 p = s → ‖spaceProj 2 p-x‖ < σ/2 → v p = f (spaceProj 2 p)
  patch : ∀ p : Point, |time 2 p-s| < τ → |Cartesian.longitudinal 2 p-x 0| < σ →
    v p ∈ Metric.ball MHD.rest η ∧ SolvesAt v p ∧
      ∀ β : Word, β.length ≤ m → ‖jet β v p‖ ≤ A/ε^(8*β.length)

private theorem long_lt {x : Strip.Point 2} {p : Point} {r : ℝ}
    (h : ‖spaceProj 2 p-x‖ < r) : |Cartesian.longitudinal 2 p-x 0| < r := by
  have h₀ := (norm_le_pi_norm (spaceProj 2 p-x) 0).trans_lt h
  rw [Real.norm_eq_abs] at h₀
  exact h₀

private theorem convert_time {t s r : ℝ} (hL : 0 < (L:ℝ))
    (h : |t-s| < r*(L:ℝ)⁻¹) : |(L:ℝ)*(t-s)| < r := by
  rw [abs_mul,abs_of_pos hL,mul_comm,← lt_div_iff₀ hL,div_eq_mul_inv]
  exact h

private theorem convert_long {t s : ℝ} (hL : 0 < (L:ℝ))
    (h : |t-s| < (L:ℝ)⁻¹) : |(L:ℝ)*(t-s)| < 1 :=
  convert_time hL (by rwa [one_mul])

theorem local_patch (hB : 0 ≤ B) (hη : 0 < η)
    (hΩ : Metric.ball MHD.rest η ⊆ MHD.Ω) (m : ℕ) :
    ∃ ρ > (0:ℝ), ∃ A ≥ (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ (L : ℕ) (s : ℝ) (x : Strip.Point 2) (f : Strip.Point 2 → State),
      0 < (L:ℝ) → ε^8/2 ≤ (L:ℝ)⁻¹ → Ready (m+6) B ε L x f →
      ∃ v : Field, LocalPatch v f s x (L:ℝ)⁻¹ (ρ*(L:ℝ)⁻¹) ε η A m := by
  obtain ⟨H,hH,folded⟩ := folded_budget hB (m+6)
  obtain ⟨a,ha,_,ρ,hρ,C,hC,solve⟩ := exterior_local_from_germs hB hH zero_lt_one hη hΩ m
  refine ⟨ρ,hρ,decodeCost C m,decodeCost_nonneg hC _,?_⟩
  filter_upwards [Ioc_mem_nhdsGT ha,Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with ε hε hu
  intro L s x f hL hs ready
  obtain ⟨sm,words,per,range⟩ := folded ε L x f hu ready
  obtain ⟨v,hv,hper,trace,hv'⟩ := solve (foldedData f x L) ε 0 0 hε
    (fun _ _ => sm.contDiffAt) (fun z _ => words z)
    (fun z _ => per 1 z) (fun z _ => per 2 z) (fun z _ => range z)
  let T := blow (atLabel s x) L
  refine ⟨v ∘ T,hv.comp (blow_smooth _ _),fun j => blow_shift _ _ (hper j),?_,?_⟩
  · intro p ht hp
    have hl := long_lt (hp.trans (half_lt_self (inv_pos.mpr hL)))
    refine (trace (T p) ?_ ?_).trans (central_trace hL f s hp)
    · rw [blown_time,ht,sub_self,mul_zero]
    · rw [sub_zero,blown_long]
      exact convert_long hL hl
  · intro p ht hp
    have rect : T p ∈ CollarScaled.rectangle 0 0 ρ 1 := by
      change |time 2 (blow (atLabel s x) L p)-0| < ρ ∧
        |Cartesian.longitudinal 2 (blow (atLabel s x) L p)-0| < 1
      rw [sub_zero,sub_zero,blown_time,blown_long]
      exact ⟨convert_time hL ht,convert_long hL hp⟩
    obtain ⟨safe,sol,bd⟩ := hv' (T p) rect
    exact ⟨safe,blow_solves (hv.differentiable (by simp) (T p)) sol,
      fun α hα => blow_estimate hu hL hs hv hC α hα (bd α hα)⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.local_patch
