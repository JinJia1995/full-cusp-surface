import MHDFourCusp.TiltedRestart27Fibre

/-!
# Pressure brackets for a moving reference and any constant scaled pressure row
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.GraphVector.FixedWall
open Cusp Set Filter Topology FullAtlas
open PressureRows (Chart jetAt label pressureX pressureY)
open PressureRows.Chart (restartRayAt)
open Divergence (Point Field)
open scoped ContDiff

structure SectionAt (U : State) (q : Chart) (u : Field) (t : ℝ) (y : Y 2)
    (a b c l r W κ ε : ℝ) : Prop where
  margin : Margin (fun x => q.e.ℓ (u (FullAtlas.event t x y)))
    (fun x => pressureX q.e.ℓ (jetAt u (FullAtlas.event t x y)))
    (l-ε^20) (r+ε^20) (a+c) (b+c) (1/2) (ε^20/4)
  spectral : ∀ x ∈ Icc (l-ε^20) (r+ε^20),
    1/2 ≤ pressureX q.e.ℓ (jetAt u (FullAtlas.event t x y)) ∧ dist (u (FullAtlas.event t x y)) U ≤ κ ∧
    ‖pressureY q.e.ℓ (jetAt u (FullAtlas.event t x y))‖ ≤ κ*pressureX q.e.ℓ (jetAt u (FullAtlas.event t x y))
  roots : ∀ v ∈ Icc a b, q.Φ (FullAtlas.event t v y) ∈ Ioo (l-ε^20) (r+ε^20)
  flat : ∀ x ∈ Icc (l-ε^20) (r+ε^20), |x-(l+r)/2| ≤ (r-l)/2+W/4
  range : Icc (l-ε^20) (r+ε^20) ⊆ Ioo (l-W/2) (r+W/2)
  cover : ∀ x, |x-(l+r)/2| ≤ (r-l)/2+W →
    (|x-l| ≤ W ∨ |x-r| ≤ W) ∨
    (|x-(l+r)/2| ≤ (r-l)/2+W/4 ∧ ∃ v ∈ Icc a b, q.graph (FullAtlas.event t v y) = FullAtlas.event t x y)

/-- The entrance discrepancy is O(ε²⁶); the extra displacement on
the side roots is O(ε⁴¹). We only use words of lengths one and two
on the actual cylinders centered at l₀,r₀. -/
theorem section_at (A D κ B : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hD : 0 ≤ D) (hκ : 0 < κ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (U : State) (q : Chart) (u : Field) (t : ℝ) (y : Y 2)
      (a b c l r l₀ r₀ scale : ℝ),
      ε^8/2 ≤ scale → a < b → ‖q.e.ℓ‖ ≤ B / ε →
      |l₀-l| ≤ D*ε^26 → |r₀-r| ≤ D*ε^26 →
      |q.Φ (FullAtlas.event t a y)-l₀| ≤ D*ε^41 → |q.Φ (FullAtlas.event t b y)-r₀| ≤ D*ε^41 →
      (∀ v ∈ Icc a b, let p := FullAtlas.event t v y
        q.Valid p ∧ q.u =ᶠ[𝓝 (q.graph p)] u ∧ q.e.ℓ (q.U p) = v+c ∧ q.J p ≤ 1 ∧
        dist (q.U p) U ≤ κ/2 ∧ ‖fun j => q.K j p‖ ≤ κ/2) →
      (∀ x, |x-l₀| ≤ scale/2 ∨ |x-r₀| ≤ scale/2 →
        ContDiffAt ℝ 2 u (FullAtlas.event t x y) ∧
        ∀ β : PressureWord.Word, 0 < β.length → β.length ≤ 2 →
          ‖PressureWord.jet β u (FullAtlas.event t x y)‖ ≤ A / ε^(8*β.length)) →
      SectionAt U q u t y a b c l r (scale/8) κ ε := by
  filter_upwards [wall_threshold ((1+B)*A) κ D hκ] with ε hh
  obtain ⟨he,he₁,hw,hd,small⟩ := hh
  intro U q u t y a b c l r l₀ r₀ scale hs ab row hl hr hl' hr' hold hside
  have hw' : ε^20 ≤ scale/8/4 := by linarith only [hw,hs]
  have hw₁ : ε^20 ≤ scale/8 := by linarith only [hw',pow_pos he 20]
  have shift : D*ε^26 ≤ ε^20/2 := by
    linarith only [hd,mul_nonneg hD (pow_nonneg he.le 41)]
  have left : |q.Φ (FullAtlas.event t a y)-l| ≤ ε^20/2 :=
    (abs_sub_le _ l₀ _).trans (by linarith only [hl,hl',hd])
  have right : |q.Φ (FullAtlas.event t b y)-r| ≤ ε^20/2 :=
    (abs_sub_le _ r₀ _).trans (by linarith only [hr,hr',hd])
  have old (v : ℝ) (hv : v ∈ Icc a b) : OldRoot q u (FullAtlas.event t 0 y) U (κ/2) c v := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hold v hv
    constructor <;> rw [ray_event] <;> assumption
  have sides (x : ℝ) (hx : |x-l| ≤ scale/8 ∨ |x-r| ≤ scale/8) :
      SideJets u A ε (restartRayAt (FullAtlas.event t 0 y) x) := by
    have hx' := hx.imp (inside_cylinder hs hw (hl.trans shift))
      (inside_cylinder hs hw (hr.trans shift))
    rw [ray_event]
    exact SideJets.of_words (hside x hx').1 (hside x hx').2
  obtain ⟨margin,pencil,roots⟩ := of_physical he he₁ hA hB hκ row hw₁ small ab
    (by rw [ray_event]; exact left) (by rw [ray_event]; exact right) old sides
  unfold value normal at margin
  rw [ray_event] at margin roots
  refine ⟨margin,?_,roots,fun _ hx => plateau hw' hx,?_,?_⟩
  · intro x hx
    have p := pencil x hx
    unfold normal transverse at p
    rw [ray_event] at p
    exact ⟨p.slope,p.state,p.ratio⟩
  · intro x hx
    exact ⟨by linarith only [hx.1,hw',pow_pos he 20],by linarith only [hx.2,hw',pow_pos he 20]⟩
  · intro x hx
    have hcont : ContinuousOn (fun v => q.Φ (FullAtlas.event t v y)) (Icc a b) := by
      have h := HasDerivAt.continuousOn (fun v hv =>
        ((old v hv).on_chart (half_pos hκ).le).1)
      rw [ray_event] at h
      exact h
    rcases cut_coverage ab.le hcont hw' left right hx with ext|⟨flat,v,hv,hv'⟩
    · exact Or.inl ext
    · refine Or.inr ⟨flat,v,hv,?_⟩
      have g := graph_ray q (FullAtlas.event t 0 y) v
      rw [ray_event,hv'] at g
      exact g

theorem SectionAt.old_bracket {U : State} {q : Chart} {u : Divergence.Field}
    {R T : Space → ℝ} {a s k v₁ v₂ c l r W κ ε d : ℝ} {y : FullAtlas.Y 2}
    (cut : SectionAt U q u (a+s*k) y v₁ v₂ c l r W κ ε)
    (flat : ∀ x ∈ Icc (l-ε^20) (r+ε^20),
      R (normalPoint x y) = a+s*k ∧ T (normalPoint x y)-R (normalPoint x y) = d) :
    OldRestartBracket u R T q.e.ℓ a s k (normalPoint 0 y)
      (l-ε^20) (r+ε^20) (v₁+c) (v₂+c) d (ε^20/4) (1/2) := by
  have eq : pressureOnLine u q.e.ℓ (a+s*k) (normalPoint 0 y) =
      fun x => q.e.ℓ (u (FullAtlas.event (a+s*k) x y)) := by
    funext x
    rw [pressureOnLine,normalPoint_pressureLine,event_normalPoint]
  refine ⟨cut.margin.width,?_,?_,?_,?_⟩
  · intro x hx
    rw [normalPoint_pressureLine]
    exact flat x hx
  · rw [eq]
    exact cut.margin.leftRoom
  · rw [eq]
    exact cut.margin.rightRoom
  · rw [eq]
    exact cut.margin.derivative

end MHDFourCusp.MHD.GraphVector.FixedWall
end
#print axioms MHDFourCusp.MHD.GraphVector.FixedWall.section_at
#print axioms MHDFourCusp.MHD.GraphVector.FixedWall.SectionAt.old_bracket
