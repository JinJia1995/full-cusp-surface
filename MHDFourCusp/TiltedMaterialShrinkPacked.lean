import MHDFourCusp.TiltedMaterialShrinkWindow
import Extension
import OrderBalance
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Shrinking prefixes in the packed physical variables

All norms and weights use the literal strip density and the two physical
changes of units. The spatial chart is left as a parameter so that the
proof does not depend on the long Cartesian and solution construction.
The smoothness input is local on the child. Only its uncut integral is
used, even for subrectangles whose faces meet those of the parent.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

noncomputable section
namespace MHDFourCusp.MaterialShrink
open Cusp Cusp.Chain Cusp.Cell Set Filter Topology MeasureTheory
open scoped ContDiff

variable {X D κ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

private abbrev Geo := Normal.Geometry (Fin 2)
private abbrev Residual (X : Type*) := Normal.State (Fin 2) X

/-- In the density only the geometry is multiplied by the amplitude. -/
def energyUnits (ε : ℝ) : Frame.Q (Fin 2) X →L[ℝ] Frame.Q (Fin 2) X :=
  (ContinuousLinearMap.fst ℝ X (Geo × Residual X)).prod
    (((ε • ContinuousLinearMap.fst ℝ Geo (Residual X)).prod
      (ContinuousLinearMap.snd ℝ Geo (Residual X))).comp
      (ContinuousLinearMap.snd ℝ X (Geo × Residual X)))

/-- In normalized state coordinates only the residual is divided by it. -/
def normalUnits (ε : ℝ) : Frame.Q (Fin 2) X →L[ℝ] Frame.Q (Fin 2) X :=
  (ContinuousLinearMap.fst ℝ X (Geo × Residual X)).prod
    (((ContinuousLinearMap.fst ℝ Geo (Residual X)).prod
      (ε⁻¹ • ContinuousLinearMap.snd ℝ Geo (Residual X))).comp
      (ContinuousLinearMap.snd ℝ X (Geo × Residual X)))

theorem energyUnits_lower {ε : ℝ} (he : 0 < ε) (he₁ : ε ≤ 1) (w : Frame.Q (Fin 2) X) :
    ε * ‖w‖ ≤ ‖energyUnits ε w‖ := by
  change ε * ‖w‖ ≤ ‖(w.1, ε • w.2.1, w.2.2)‖
  simp only [Prod.norm_def, norm_smul, Real.norm_eq_abs, abs_of_pos he]
  rw [mul_max_of_nonneg _ _ he.le, mul_max_of_nonneg _ _ he.le]
  exact max_le_max (mul_le_of_le_one_left (by positivity) he₁)
    (max_le_max le_rfl (mul_le_of_le_one_left (by positivity) he₁))

theorem normalUnits_upper {ε : ℝ} (he : 0 < ε) (he₁ : ε ≤ 1) (w : Frame.Q (Fin 2) X) :
    ε * ‖normalUnits ε w‖ ≤ ‖w‖ := by
  change ε * ‖(w.1, w.2.1, ε⁻¹ • w.2.2)‖ ≤ ‖w‖
  simp only [Prod.norm_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr he)]
  rw [mul_max_of_nonneg _ _ he.le, mul_max_of_nonneg _ _ he.le,
    ← mul_assoc, mul_inv_cancel₀ he.ne', one_mul]
  exact max_le_max (mul_le_of_le_one_left (by positivity) he₁)
    (max_le_max (mul_le_of_le_one_left (by positivity) he₁) le_rfl)

theorem smooth_on_slice [FiniteDimensional ℝ D] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : Strip.Point 2} {L : Strip.Point 2 →L[ℝ] D} {v : D} {f : D → F}
    (h : ∀ y : Icc a b, ∀ᶠ x in 𝓝 (v + L y.val), ContDiffAt ℝ ∞ f x) :
    ∃ g : D → F, ContDiff ℝ ∞ g ∧ ∀ y : Icc a b, g =ᶠ[𝓝 (v + L y.val)] f := by
  let φ := fun y : Icc a b => v + L y.val
  have hφ : Continuous φ := continuous_const.add (L.continuous.comp continuous_subtype_val)
  let U := interior {x | ContDiffAt ℝ ∞ f x}
  have hsub : range φ ⊆ U := by
    rintro _ ⟨y,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (h y)
  have hf : ContDiffOn ℝ ∞ f U := fun x hx =>
    (show ContDiffAt ℝ ∞ f x from interior_subset hx).contDiffWithinAt
  obtain ⟨g,hg,hEq⟩ := Extension.extension_given_cutoff
    ⟨Real.smoothTransition,Real.smoothTransition.contDiff,
      fun _ => Real.smoothTransition.zero_of_nonpos,fun _ => Real.smoothTransition.one_of_one_le⟩
    (isCompact_range hφ) isOpen_interior hsub hf
  exact ⟨g,hg,fun y => hEq (φ y) ⟨y,rfl⟩⟩

variable [Fintype κ] [DecidableEq κ]

/-- The hierarchy contains every positive word through N. The position
slot is free: its square has a favorable sign in the very same sum. -/
def packed (e : κ → D) (t : κ) (f : D → Frame.Q (Fin 2) X)
    (J : D → ℝ) (position : List κ → D → ℝ) (ε m : ℝ) (N : ℕ) (x : D) :=
  ∑ α ∈ (StripNorm.lowWords κ N).erase [] ∪ StripNorm.topWords κ N,
    m^(2 * StripNorm.lowPower 3 t α) *
      StripNorm.density N α.length (J x) (energyUnits ε (mixed e α f x)) (position α x)

/-- For every fixed energy budget and relative longitudinal width,
the same window B₀+1 works. The prefix end, the whole spatial box,
the derivative order and the physical fields can depend on ε. -/
theorem packed_window [FiniteDimensional ℝ D] [CompleteSpace X]
    (A B : Strip.Point 2) (L : Strip.Point 2 →L[ℝ] D)
    (e : κ → D) (t : κ) (p : Fin 3 → κ)
    (hspace : ∀ i, p i ≠ t) (hL : ∀ i, L (Pi.single i 1) = e (p i))
    (E H c₀ Δ P B₀ : ℝ) (hH : 0 ≤ H) (hc₀ : 0 < c₀)
    (hd : 0 < Δ) (hp : 0 < P) (hB₀ : 0 ≤ B₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ a b : Strip.Point 2, Icc a b ⊆ Icc A B → (∀ i, a i < b i) →
      Δ*ε^2 ≤ b 0 - a 0 → P ≤ (b 1 - a 1) * (b 2 - a 2) →
    ∀ (s₀ s₁ c : ℝ) (m : ℝ → ℝ) (N : ℕ) (f : D → Frame.Q (Fin 2) X)
      (J : D → ℝ) (position : List κ → D → ℝ),
      ε ≤ 1 → c₀*ε ≤ c → 16 ≤ N → m s₀ ≤ H*ε^50 → Time.Clock m s₀ s₁ c →
      (∀ s ∈ Icc s₀ s₁, ∀ y : Icc a b, J (s • e t + L y.val) ∈ Icc (m s) 1) →
      (∀ s ∈ Icc s₀ s₁, ∀ y : Icc a b,
        ∀ᶠ x in 𝓝 (s • e t + L y.val), ContDiffAt ℝ ∞ f x) →
      (∀ s ∈ Icc s₀ s₁,
        let d := fun y : Icc a b => packed e t f J position ε (m s) N (s • e t + L y.val)
        Integrable d (cellVolume a b) ∧ (∫ y, d y ∂cellVolume a b) ≤ E) →
      (∀ y : Icc a b, ∀ β : List κ, β.length ≤ 13 →
        ‖mixed e β (normalUnits ε ∘ f) (s₀ • e t + L y.val)‖ ≤ B₀) →
      ∀ s ∈ Icc s₀ s₁, ∀ y : Icc a b, ∀ β : List κ,
        let x := s • e t + L y.val
        let x₀ := s₀ • e t + L y.val
        let g := normalUnits ε ∘ f
        (β.length ≤ 13 → ‖mixed e β f x - mixed e β f x₀‖ ≤ ε^5 ∧
          ‖mixed e β g x - mixed e β g x₀‖ ≤ ε^4) ∧
        (2*β.length ≤ N+1 → (m s) ^ low t β * ‖mixed e β g x‖ ≤ B₀+1) := by
  filter_upwards [self_mem_nhdsWithin,
    window (F := Frame.Q (Fin 2) X) A B L e t p hspace hL E H c₀ Δ P B₀ hH hc₀ hd hp hB₀]
    with ε he hwin
  change 0 < ε at he
  intro a b hsub hab hw ht s₀ s₁ c m N f J position he₁ hc hN hcap hclock hJ hnear hsum hinit
  have hgerm (s : ℝ) (hs : s ∈ Icc s₀ s₁) :=
    smooth_on_slice (a := a) (b := b) (L := L) (v := s • e t) (hnear s hs)
  have hjet (s : ℝ) (hs : s ∈ Icc s₀ s₁) (y : Icc a b) (β : List κ) :
      mixed e β (normalUnits ε ∘ f) (s • e t + L y.val) =
        normalUnits ε (mixed e β f (s • e t + L y.val)) := by
    obtain ⟨g,hg,hEq⟩ := hgerm s hs
    have heq : normalUnits ε ∘ g =ᶠ[𝓝 (s • e t + L y.val)] normalUnits ε ∘ f :=
      (hEq y).mono fun _ h => congrArg (normalUnits ε) h
    rw [← (Germ.mixed_eventuallyEq e β heq).self_of_nhds,linear_mixed e _ _ hg,
      (Germ.mixed_eventuallyEq e β (hEq y)).self_of_nhds]
  have hmass (s : ℝ) (hs : s ∈ Icc s₀ s₁) :
      Mass a b L e t (s • e t) f (energyUnits ε) (m s) E N := by
    refine mass_of_strip a b L e t (s • e t) f (energyUnits ε) (m s) E N
      ((StripNorm.lowWords κ N).erase [] ∪ StripNorm.topWords κ N)
      (fun y => J (s • e t + L y.val)) (fun α y => position α (s • e t + L y.val))
      (hclock.pos s hs).le (fun y => (hJ s hs y).1) (fun y => (hJ s hs y).2) ?_ (hsum s hs)
    intro α hα hn
    rcases hn.eq_or_lt with heq | hlt
    · exact Finset.mem_union_right _ (StripNorm.mem_topWords.mpr heq)
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr
        ⟨List.length_pos_iff.mp hα,StripNorm.mem_lowWords.mpr hlt⟩)
  have hs₀ : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl,hclock.ordered⟩
  have hentrance (y : Icc a b) (β : List κ) (hβ : β.length ≤ 13) :=
    (hjet s₀ hs₀ y β) ▸ hinit y β hβ
  intro s hs y β
  dsimp only
  rw [hjet s hs y β,hjet s₀ hs₀ y β]
  exact hwin a b hsub hab hw ht s₀ s₁ c m N f (energyUnits ε) (normalUnits ε)
    he₁ hc hN hcap hclock (energyUnits_lower he he₁) (normalUnits_upper he he₁)
    hgerm hmass hentrance s hs y β

end MHDFourCusp.MaterialShrink
end

#print axioms MHDFourCusp.MaterialShrink.packed_window
