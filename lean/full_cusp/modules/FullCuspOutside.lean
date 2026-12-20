import FullCuspFoliation

/-!
# Restart data on the exterior of the compression

The uniform cylinder bound is available for smooth augmented
comparison fields on the entire cylinder. Projection can only decrease
the norm of every spatial derivative. Convergence to the actual field
is needed solely outside the fixed interval about the plane cusp.
-/
namespace Cusp.FullClock
open Set Filter Cartesian Chain SimpleWave Strip StripNorm Branch FullAtlas FullAtlas.Cuts
open Entry Weights MeasureTheory
open scoped ContDiff Topology
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ}
  {g : Setup A D B Ω f w x₀ ℓ} {N : ℕ} {center radius τ K ν C : ℝ}
  {b : FrameData g N center radius τ} {J : Init E}

set_option maxRecDepth 2800
theorem project_slice {n : ℕ} {period : Fin n → ℝ} {hp : ∀ j, 0 < period j}
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (L : U →L[ℝ] E) (small : ∀ u, ‖L u‖ ≤ ‖u‖)
    {F Y : Space n → U} (hF : ContDiff ℝ ∞ F)
    (hY : ContDiff ℝ ∞ Y) {H : Set U} {R s : ℝ} {hr : 0 < R}
    (hb : SliceBound (axes hr period hp) (cylinderVolume hr period hp) F H Y s C) :
    SliceBound (axes hr period hp) (cylinderVolume hr period hp)
      (L ∘ F) (L '' H) (L ∘ Y) s C := by
  refine ⟨fun z => ⟨_,hb.1 z,rfl⟩,?_⟩
  let d := 2*sob (n+1)+1
  let ax := axes hr period hp
  let X := ax.cylinder s
  have major (z) : spatialDensity e none d (L ∘ Y) (L ∘ F) (X z) ≤
      spatialDensity e none d Y F (X z) := by
    unfold spatialDensity
    refine Finset.sum_le_sum ?_
    intro α _
    rw [ValuePair.project e α hY L,ValuePair.project e α hF L,← map_sub]
    exact pow_le_pow_left₀ (norm_nonneg _) (small _) _
  have cont : Continuous (fun z => spatialDensity e none d (L ∘ Y) (L ∘ F) (X z)) :=
    (Reg.spatial_cont _ _ _ (L.contDiff.comp hY) (L.contDiff.comp hF)).comp
      (ax.cylinder_continuous.comp (continuous_const.prodMk continuous_id))
  have int : Integrable (fun z => spatialDensity e none d (L ∘ Y) (L ∘ F) (X z))
      (cylinderVolume hr period hp) := by
    refine hb.2.1.mono' cont.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (spatialDensity_nonneg _ _ _ _ _ _)]
    exact major z
  exact ⟨int,(integral_mono int hb.2.1 major).trans hb.2.2⟩

def FrameData.outerPhysical (b : FrameData g N center radius τ) :=
  FullShear.Aug.physical '' b.outer

theorem FrameData.outerCompact (b : FrameData g N center radius τ) :
    IsCompact b.outerPhysical := b.outcomp.image FullShear.Aug.physical.continuous

theorem FrameData.outerInside (b : FrameData g N center radius τ) :
    b.outerPhysical ⊆ Ω := by
  rintro _ ⟨v,hv,rfl⟩
  exact (b.outsafe hv).1

namespace Foliation
variable (s : Foliation b J K ν C)

def flatTime : ℝ := (s.c (flat s.positive)).S

def outsideData (n : ℕ) : Space 2 → E :=
  FullShear.Aug.physical ∘ (s.c (flat s.positive)).graph.Yᵢ n

theorem outside_smooth (n : ℕ) : ContDiff ℝ ∞ (s.outsideData n) :=
  (FullShear.Aug.physical (E := E) (W := W)).contDiff.comp ((s.c (flat s.positive)).graph.hy n)

theorem outside_periodic (n : ℕ) (j : Fin 2) :
    Function.Periodic (s.outsideData n) ((axes g.ref.width per per_pos).period j) := by
  intro x
  exact congrArg FullShear.Aug.physical ((s.c (flat s.positive)).graph.hper n j x)

theorem outside_slice (hf : ContDiff ℝ ∞ f) {t : ℝ}
    (ht : t ∈ Ioo (Plane.T w x₀ - τ) s.flatTime) (n : ℕ) :
    SliceBound (axes g.ref.width per per_pos) (cylinderVolume g.ref.width per per_pos)
      (f ∘ longitudinal 2) b.outerPhysical (s.outsideData n) t b.Dext := by
  let c := s.c (flat s.positive)
  have live : t ∈ Icc (Plane.T w x₀ - τ) (Plane.T w x₀ + τ) :=
    ⟨ht.1.le,ht.2.le.trans c.graph.htb⟩
  let F : Space 2 → V E := (FullShear.Aug.lift ∘ f) ∘ longitudinal 2
  have hF : ContDiff ℝ ∞ F := ((FullShear.Aug.lift (W := W)).contDiff.comp hf).comp (longitudinal 2).contDiff
  have h := project_slice (hr := g.ref.width) (hp := per_pos)
    (FullShear.Aug.physical (E := E) (W := W)) FullShear.Aug.physical_norm hF (c.graph.hy n) (c.graph.hslab n t live)
  rw [show FullShear.Aug.physical ∘ F = f ∘ longitudinal 2 from rfl] at h
  exact h

theorem outside_value {x : Space 2}
    (ht : time 2 x ∈ Ioo (Plane.T w x₀ - τ) s.flatTime)
    (far : 2*b.d < |longitudinal 2 x - (x₀+Plane.T w x₀*w x₀)|) :
    Tendsto (fun n => s.outsideData n x) atTop (𝓝 (field s.covered x)) := by
  let i := flat s.positive
  let c := s.c i
  have reg : time 2 x ∈ Ico 0 c.S := ⟨(c.graph.hs.trans ht.1).le,ht.2⟩
  have same : field s.covered x = FullShear.Aug.physical (c.F x) := by
    have live : time 2 x ∈ Ico 0 (s.k.H i (transverse x)) := by
      rw [s.matchData.top]
      change time 2 x ∈ Ico 0 ((s.c (flat s.positive)).H (transverse x))
      rw [flat_height]
      exact reg
    rw [field_eq s.covered i x live,s.matchData.field]
    simp [i,Cut.U,u,FullCurrent.toTilt,c]
  have val := c.graph.sol.values x reg
  have center : g.ref.track (Plane.T w x₀) 0 = x₀+Plane.T w x₀*w x₀ := by
    simp only [Reference.track,Function.comp_apply,g.ref.center]
  rw [← center] at far
  rw [same]
  apply ((FullShear.Aug.physical (E := E) (W := W)).continuous.tendsto _ |>.comp val).congr'
  filter_upwards [c.graph.lim.eventually (lt_mem_nhds ht.2)] with n hn
  change FullShear.Aug.physical (Reg.full (time 2) (Plane.T w x₀ - τ)
      (c.graph.Uᵢ n) (c.graph.Wᵢ n) x) = FullShear.Aug.physical (c.graph.Yᵢ n x)
  rw [Reg.full,if_neg (not_le.mpr ht.1)]
  exact congrArg FullShear.Aug.physical (c.graph.hfar n x ⟨ht.1.le,hn⟩ far).eq_of_nhds

end Foliation

/-- A single comparison time and compact state range work for all
perturbations. Only the lower trace is identified here. Agreement on
a spacetime neighborhood follows by physical comparison. -/
def ExteriorStep (b : FrameData g N center radius τ) (r : ℝ) (H : Set E) : Prop :=
  ∀ {J : Init E} {K ν C : ℝ} (s : Foliation b J K ν C) (t : ℝ),
    t ∈ Ioo (Plane.T w x₀ - τ) (s.c (flat s.positive)).S →
    ∃ U : Space 2 → E,
      (∀ j, Function.Periodic U (per j • e (some j.succ))) ∧
      (∀ x, time 2 x ∈ Ioo (t-r) (t+r) →
        U x ∈ H ∧ ContDiffAt ℝ 1 U x ∧ equation A D U x) ∧
      (∀ x, time 2 x = t →
        2*b.d < |longitudinal 2 x - (x₀+Plane.T w x₀*w x₀)| → U x = field s.covered x)

def ExteriorProblem (b : FrameData g N center radius τ) (r : ℝ) (H : Set E) : Prop :=
  ∀ t : ℝ, ∀ Y : ℕ → Space 2 → E, (∀ n, ContDiff ℝ ∞ (Y n)) →
    (∀ n j, Function.Periodic (Y n) ((axes g.ref.width per per_pos).period j)) →
    (∀ n, SliceBound (axes g.ref.width per per_pos) (cylinderVolume g.ref.width per per_pos)
      (f ∘ longitudinal 2) b.outerPhysical (Y n) t (max b.Dext 0)) →
    ∃ U : Space 2 → E,
      (∀ x, time 2 x ∈ Ioo (t-r) (t+r) →
        U x ∈ H ∧ ContDiffAt ℝ 1 U x ∧ equation A D U x) ∧
      (∀ x, time 2 x = t → ∀ v, Tendsto (fun n => Y n x) atTop (𝓝 v) → U x = v) ∧
      ∀ j, Function.Periodic U ((axes g.ref.width per per_pos).period j)

theorem exterior_of_restart {r : ℝ} {H : Set E} (hf : ContDiff ℝ ∞ f)
    (solve : ExteriorProblem b r H) : ExteriorStep b r H := by
  intro J K ν C s t ht
  have data (n) := s.outside_slice hf ht n
  obtain ⟨U,hU,trace,period⟩ := solve t s.outsideData s.outside_smooth s.outside_periodic
    (fun n => ⟨(data n).1,(data n).2.1,(data n).2.2.trans (le_max_left _ _)⟩)
  refine ⟨U,?_,hU,?_⟩
  · simpa only [axes_period] using period
  · intro x hx far
    exact trace x hx _ (s.outside_value (hx.symm ▸ ht) far)

#print axioms project_slice
#print axioms Foliation.outside_value
#print axioms exterior_of_restart

end
end Cusp.FullClock
