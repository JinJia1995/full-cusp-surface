import MHDFourCusp.TiltedCollarInterior
import MHDFourCusp.TiltedCollarRescale

/-!
# Restart without coupling the datum amplitude to the radius

For the complete first slice even a radius of order ε^30 is large
compared to the remaining time. For a noncentral point on the final
section we may instead need an arbitrarily small fixed disk. We record
the actual cost of undoing the dilation by the integer L in both cases.
-/
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
open Cusp Set Filter Topology Cartesian
open Fiber (atLabel)
open Divergence (Field SolvesAt)
open Terminal.EntranceCell (exterior_local_from_germs)
open scoped ContDiff

variable {η B ε ρ C : ℝ} {m L : ℕ}

theorem unrestricted_word {v : Field} {o x : Point}
    (he : ε ∈ Ioc (0:ℝ) 1) (hv : ContDiff ℝ ∞ v) (hc : 0 ≤ C)
    (α : Word) (ha : α.length ≤ m)
    (paid : ‖jet α (unitField ε v) (blow o L x)‖ ≤ C) :
    ‖jet α (v ∘ blow o L) x‖ ≤ ((1+L:ℝ)^m*(C+‖MHD.rest‖))/1^(8*α.length) := by
  rw [one_pow,div_one]
  have hε := he.1
  have b : ‖jet α (fun y => (v ∘ blow o L) y - MHD.rest) x‖ ≤ (L:ℝ)^α.length*C := by
    rw [blow_word he.1.ne' hv,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_mul (mul_le_of_le_one_left (by positivity) he.2) paid
      (norm_nonneg _) (by positivity)
  have one : 1 ≤ (1+L:ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  by_cases hp : 0 < α.length
  · rw [Fiber.jet_sub_constant_of_pos _ _ _ hp] at b
    exact b.trans (mul_le_mul
      ((pow_le_pow_left₀ (Nat.cast_nonneg L) (le_add_of_nonneg_left zero_le_one) _).trans
        (pow_le_pow_right₀ one ha)) (le_add_of_nonneg_right (norm_nonneg _)) hc (by positivity))
  have hn : α = [] := List.length_eq_zero_iff.mp (by omega)
  subst α
  change ‖(v ∘ blow o L) x - MHD.rest‖ ≤ (L:ℝ)^0*C at b
  rw [pow_zero,one_mul] at b
  have low := norm_add_le ((v ∘ blow o L) x - MHD.rest) MHD.rest
  rw [sub_add_cancel] at low
  exact low.trans ((add_le_add b le_rfl).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ one)))

private theorem axis_lt {x : Strip.Point 2} {p : Point} {r : ℝ}
    (h : ‖spaceProj 2 p-x‖ < r) : |Cartesian.longitudinal 2 p-x 0| < r := by
  have h₀ := (norm_le_pi_norm (spaceProj 2 p-x) 0).trans_lt h
  rw [Real.norm_eq_abs] at h₀
  exact h₀

private theorem scale_time {t s r : ℝ} (hL : 0 < (L:ℝ))
    (h : |t-s| < r*(L:ℝ)⁻¹) : |(L:ℝ)*(t-s)| < r := by
  rw [abs_mul,abs_of_pos hL,mul_comm,← lt_div_iff₀ hL,div_eq_mul_inv]
  exact h

private theorem scale_axis {t s : ℝ} (hL : 0 < (L:ℝ))
    (h : |t-s| < (L:ℝ)⁻¹) : |(L:ℝ)*(t-s)| < 1 :=
  scale_time hL (by rwa [one_mul])

theorem independent_patch (hB : 0 ≤ B) (hη : 0 < η)
    (hΩ : Metric.ball MHD.rest η ⊆ MHD.Ω) (m : ℕ) :
    ∃ ρ > (0:ℝ), ∃ A ≥ (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ (L : ℕ) (s : ℝ) (x : Strip.Point 2) (f : Strip.Point 2 → State),
      0 < (L:ℝ) → Ready (m+6) B ε L x f →
      ∃ v : Field, LocalPatch v f s x (L:ℝ)⁻¹ (ρ*(L:ℝ)⁻¹) 1 η ((1+L:ℝ)^m*A) m := by
  obtain ⟨H,hH,folded⟩ := folded_budget hB (m+6)
  obtain ⟨a,ha,_,ρ,hρ,C,hC,solve⟩ := exterior_local_from_germs hB hH zero_lt_one hη hΩ m
  refine ⟨ρ,hρ,C+‖MHD.rest‖,by positivity,?_⟩
  filter_upwards [Ioc_mem_nhdsGT ha,Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with ε hε hu
  intro L s x f hL ready
  obtain ⟨sm,words,per,range⟩ := folded ε L x f hu ready
  obtain ⟨v,hv,hper,trace,hv'⟩ := solve (foldedData f x L) ε 0 0 hε
    (fun _ _ => sm.contDiffAt) (fun z _ => words z)
    (fun z _ => per 1 z) (fun z _ => per 2 z) (fun z _ => range z)
  let T := blow (atLabel s x) L
  refine ⟨v ∘ T,hv.comp (blow_smooth _ _),fun j => blow_shift _ _ (hper j),?_,?_⟩
  · intro p ht hp
    have hl := axis_lt (hp.trans (half_lt_self (inv_pos.mpr hL)))
    refine (trace (T p) ?_ ?_).trans (central_trace hL f s hp)
    · rw [blown_time,ht,sub_self,mul_zero]
    · rw [sub_zero,blown_long]
      exact scale_axis hL hl
  · intro p ht hp
    have rect : T p ∈ CollarScaled.rectangle 0 0 ρ 1 := by
      change |time 2 (blow (atLabel s x) L p)-0| < ρ ∧
        |Cartesian.longitudinal 2 (blow (atLabel s x) L p)-0| < 1
      rw [sub_zero,sub_zero,blown_time,blown_long]
      exact ⟨scale_time hL ht,scale_axis hL hp⟩
    obtain ⟨safe,sol,bd⟩ := hv' (T p) rect
    exact ⟨safe,blow_solves (hv.differentiable (by simp) (T p)) sol,
      fun α hα => unrestricted_word hu hv hC α hα (bd α hα)⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.independent_patch
