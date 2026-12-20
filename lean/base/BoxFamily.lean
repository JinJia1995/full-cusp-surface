import BoxSetup

/-!
# Spatial directions and boundary terms on a common period cell

Each coordinate axis must occur among the directions used by the
spatial derivatives. For a family of regular intervals, the same
choice of transverse coordinates and label cutoff then gives a
single face relation and a single coefficient of the label flux.
-/
namespace Cusp.StripNorm.BoxSetup
open Set Strip Frame

variable {n : ℕ} {κ ι D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {l u : Point n} {e : κ → D} {t a : κ} {y : ι → κ}
  {X : ℝ → Icc l u → D} {r : D → Q ι E} {χ : Icc l u → ℝ}
  {left right : Set (Icc l u)} {t₀ j width : ℝ}

/-- Read each coordinate derivative as one of the allowed derivatives.
This only needs coverage of the axes. -/
theorem spatial_frame {J : ℝ → Icc l u → ℝ} {q : D → Q ι E} {t₁ : ℝ}
    (g : BoxSetup l u J e t a y X q r χ left right t₀ t₁ j width)
    (hta : a ≠ t) (hy : ∀ i, y i ≠ t)
    (full : ∀ k, k = g.label ∨ ∃ h, k = g.transverse h) :
    ∃ p : Fin (n+1) → κ, (∀ k, p k ≠ t) ∧ ∀ k, g.L (Pi.single k 1) = e (p k) := by
  have axis (k : Fin (n+1)) : ∃ i, i ≠ t ∧ g.L (Pi.single k 1) = e i := by
    rcases full k with rfl | ⟨h,rfl⟩
    · exact ⟨a,hta,g.normal⟩
    · exact ⟨y h,hy h,g.tangent h⟩
  choose p hp he using axis
  exact ⟨p,hp,he⟩

variable [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type*} [Nonempty I] {endTime : I → ℝ} {J : I → ℝ → Icc l u → ℝ}
  {q : I → D → Q ι E}

/-- Fix the spatial terms before the choice of solution and right endpoint. -/
theorem family_ready
    (boxes : ∀ i, BoxSetup l u (J i) e t a y X (q i) r χ left right t₀ (endTime i) j width)
    (label : Fin (n+1)) (transverse : ι → Fin (n+1)) (profile rate : ℝ → ℝ)
    (hlabel : ∀ i, (boxes i).label = label)
    (htrans : ∀ i, (boxes i).transverse = transverse)
    (hprofile : ∀ i, (boxes i).profile = profile)
    (hrate : ∀ i, (boxes i).rate = rate)
    (hw : 0 < width)
    (hl : ∀ i, ∀ s ∈ Icc t₀ (endTime i), ∀ z ∈ left ∪ right, j ≤ J i s z) :
    ∃ (face : ι → Icc l u → Icc l u → Prop) (cut : Icc l u → ℝ),
      Continuous cut ∧ (∀ z, z ∉ left ∪ right → cut z = 0) ∧
      (∀ i, StripIntegration (Cell.cellVolume l u) e a y X χ cut t₀ (endTime i) face) ∧
      (∀ i, Periodic face e (q i) r X t₀ (endTime i)) ∧
      (∀ i, ∀ τ ∈ Icc t₀ (endTime i), ∀ z, J i τ z < j → ∀ k, k ≠ t →
        ∀ s ∈ Icc (-width) width, ∃ z', SpacingMatch e k (fun v => (q i v).2.1.1)
          (X τ z + s • e k) (X τ z')) := by
  let i₀ := Classical.arbitrary I
  refine ⟨fun h => cellPair l u (transverse h),
    fun z => 2 * profile (z.val label) * rate (z.val label),
    ?_, ?_, ?_, ?_, fun i => (boxes i).segments hw (hl i)⟩
  · have hc : Continuous (fun z : Icc l u => z.val label) :=
      (continuous_apply label).comp continuous_subtype_val
    have hm (z : Icc l u) : z.val label ∈ Icc (l label) (u label) :=
      ⟨z.property.1 _, z.property.2 _⟩
    have hp : ContinuousOn profile (Icc (l label) (u label)) := by
      rw [← hprofile i₀, ← hlabel i₀]
      exact fun x hx => ((boxes i₀).deriv x hx).continuousAt.continuousWithinAt
    have hd : ContinuousOn rate (Icc (l label) (u label)) := by
      rw [← hrate i₀, ← hlabel i₀]
      exact (boxes i₀).cont
    exact (continuous_const.mul (hp.comp_continuous hc hm)).mul (hd.comp_continuous hc hm)
  · intro z hz
    have h := (boxes i₀).support z hz
    rw [hrate i₀, hlabel i₀] at h
    simp only [h, mul_zero]
  · intro i
    have hs := StripIntegration.of_cell (boxes i).ordered (boxes i).lower (boxes i).upper
      (boxes i).deriv (boxes i).cont (boxes i).origin (boxes i).transverse
      (boxes i).distinct (boxes i).normal (boxes i).tangent t₀ (endTime i)
    rw [← (boxes i).chart, ← (boxes i).cutoff, htrans i, hlabel i, hprofile i, hrate i] at hs
    exact hs
  · intro i
    have hp := Periodic.of_cell (e := e) (boxes i).origin (boxes i).transverse
      (boxes i).graph_period (boxes i).ref_period t₀ (endTime i)
    rw [← (boxes i).chart, htrans i] at hp
    exact hp

end Cusp.StripNorm.BoxSetup
