import MHDFourCusp.EntranceChart

/-!
# Changing the pressure label on a whole entrance interval

At fixed time and fixed transverse point evaluate the new pressure
at the old physical positions. Its derivative in the old label is
the ratio of the old and new spacings. Consequently the local
inverse patches select a unique physical point over each new label
in an interval independent of ε.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Linearized MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (weighted jetAt Selection)
open MHD.CartesianEnergy (Arrival perturbedProblem openRoof clock spaceJet Word)
open RegularCost (lowered)
open scoped ContDiff

variable {ε D r R ρ L F ζ s b : ℝ} {N q p P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}

open MHD.PressureRows (pressureX forward db)

variable {y : Y 2}

theorem base_derivative (hy : (s,b) ∈ outgoing (Ioc ((timingData i).time ε-1) (τ i)) R)
    (w : Reference ε 1 R U τ a x i) (y : Y 2) :
    HasDerivAt (fun z => w.base (s,z) y) (w.J (s,b) • db) b := by
  have h : HasDerivAt (fun z => w.Φ (s,z)) (w.J (s,b)) b := w.spacing hy
  exact ((h.smul_const db).const_add (s • e (n := 2) none)).add_const (liftY y)

theorem Entered.change (h : Entered u d w t s b y N q)
    (hy : (s,b) ∈ outgoing (Ioc ((timingData i).time ε-1) (τ i)) R) :
    HasDerivAt (pressureLevel u w s y)
      (w.J (s,b) * pressureX t.e.ℓ (jetAt u.sol (w.base (s,b) y))) b ∧
      1/2 < w.J (s,b) * pressureX t.e.ℓ (jetAt u.sol (w.base (s,b) y)) ∧
      w.J (s,b) * pressureX t.e.ℓ (jetAt u.sol (w.base (s,b) y)) < 2 := by
  constructor
  · have hv := (h.smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt b
      (base_derivative hy w y)
    have ht := ((row (denom i ε)).hasFDerivAt.comp_hasDerivAt b hv).sub_const w.origin
    rw [map_smul,map_smul,smul_eq_mul] at ht
    rw [t.branch.signed]
    exact ht
  obtain ⟨Φ,hΦ,_,h₁,h₂⟩ := h.inverse
  have hp := hΦ.pressure_pos
  have hev := hΦ.spacing (h.smooth.differentiableAt (by simp)) hp.ne'
  dsimp only [PressureRows.Chart.J] at hev hp
  rw [level_eq u w t s b y] at hev
  rw [hev,← one_div,lt_div_iff₀ hp] at h₁
  rw [hev,← one_div,div_lt_iff₀ hp] at h₂
  constructor <;> linarith only [h₁,h₂]

structure LevelMap (f : ℝ → ℝ) (ρ δ : ℝ) : Prop where
  positive : 0 < ρ
  small : δ < ρ/2
  error : ∀ b, |b| ≤ ρ → |f b - b| ≤ δ
  derivative : ∀ b, |b| ≤ ρ → ∃ v ∈ Ioo (1/2:ℝ) 2, HasDerivAt f v b

namespace LevelMap
variable {f : ℝ → ℝ} {δ l : ℝ} (h : LevelMap f ρ δ)
include h

theorem continuous : ContinuousOn f (Icc (-ρ) ρ) := by
  intro b hb
  obtain ⟨v,_,hv⟩ := h.derivative b (abs_le.mpr hb)
  exact hv.continuousAt.continuousWithinAt

theorem strict : StrictMonoOn f (Icc (-ρ) ρ) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) h.continuous ?_
  intro b hb
  obtain ⟨v,hv,hd⟩ := h.derivative b (abs_le.mpr (show b ∈ Icc (-ρ) ρ from interior_subset hb))
  rw [hd.deriv]
  exact lt_trans (by norm_num) hv.1

theorem unique (hl : |l| ≤ ρ/2) :
    ∃ b, |b| < ρ ∧ f b = l ∧ |b-l| ≤ δ ∧
      ∀ z, |z| ≤ ρ → f z = l → z = b := by
  have hr := h.positive
  have hlo := (abs_le.mp (h.error (-ρ) (by simp [abs_of_pos hr]))).2
  have hhi := (abs_le.mp (h.error ρ (by simp [abs_of_pos hr]))).1
  have h₁ : f (-ρ) < l := by linarith only [hlo,(abs_le.mp hl).1,h.small]
  have h₂ : l < f ρ := by linarith only [hhi,(abs_le.mp hl).2,h.small]
  obtain ⟨b,hb,he⟩ := intermediate_value_Icc (neg_le_self hr.le)
    h.continuous (show l ∈ Icc (f (-ρ)) (f ρ) from ⟨h₁.le,h₂.le⟩)
  have ha : |b-l| ≤ δ := by rw [abs_sub_comm,← he]; exact h.error _ (abs_le.mpr hb)
  have hm := abs_sub_le b l 0
  rw [sub_zero,sub_zero] at hm
  exact ⟨b,by linarith only [hm,ha,hl,h.small],he,ha,
    fun _ hz hz' => h.strict.injOn (abs_le.mp hz) hb (hz'.trans he.symm)⟩

end LevelMap

theorem level_map (he : EntranceTime ε C τ) (hs : s ∈ Times ε τ i)
    (hρ : ρ ∈ Ioo (0:ℝ) (R/4)) (hd : rowCost i / ε * (ε^q/2) < ρ/2)
    (h : ∀ b, |b| ≤ ρ → Entered u d w t s b y N q) :
    LevelMap (pressureLevel u w s y) ρ (rowCost i / ε * (ε^q/2)) := by
  refine ⟨hρ.1,hd,fun b hb => (h b hb).displacement,?_⟩
  intro b hb
  have hv := (h b hb).change (he.point hs hρ.2 hb)
  exact ⟨_,hv.2,hv.1⟩

end MHDFourCusp.Terminal
end
