import MHDFourCusp.TiltedChartWallCover
import MHDFourCusp.TiltedChartWallPhysical
import FullCuspAtlas

/-!
# A single smallness threshold for all old cut fibres

The reference endpoints, chart, physical time and angular representative
are quantified *after* the threshold. In particular the bounds are
uniform as the cut approaches its limiting height. The comparison
endpoints l,r are not pressure labels.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace MHDFourCusp.MHD.GraphVector.FixedWall
open Cusp Set Filter Topology FullAtlas
open PressureRows (Chart jetAt label pressureX pressureY)
open PressureRows.Chart (restartRayAt)
open Divergence (Point Field)
open scoped ContDiff

theorem ray_event (t : ℝ) (y : Y 2) :
    restartRayAt (event t 0 y) = fun x => event t x y := by
  funext x
  rw [restartRayAt,label,long_event,sub_zero]
  change event t 0 y + x • Cartesian.e (some 0) = event t x y
  rw [event,event,zero_smul,add_zero,add_right_comm]

/-- The bracket and pencil have exactly the numerical fields required
at the old time in a physical pressure restart. The last alternative
is also the sampling rule for the wider spatial cutoff. -/
structure FixedSection (q : Chart) (u : Field) (t : ℝ) (y : Y 2)
    (a b c l r W κ ε : ℝ) : Prop where
  margin : Margin (fun x => q.e.ℓ (u (event t x y)))
    (fun x => pressureX q.e.ℓ (jetAt u (event t x y)))
    (l-ε^20) (r+ε^20) (a+c) (b+c) (1/2) (ε^20/4)
  spectral : ∀ x ∈ Icc (l-ε^20) (r+ε^20),
    1/2 ≤ pressureX q.e.ℓ (jetAt u (event t x y)) ∧ dist (u (event t x y)) rest ≤ κ ∧
    ‖pressureY q.e.ℓ (jetAt u (event t x y))‖ ≤ κ*pressureX q.e.ℓ (jetAt u (event t x y))
  roots : ∀ v ∈ Icc a b, q.Φ (event t v y) ∈ Ioo (l-ε^20) (r+ε^20)
  flat : ∀ x ∈ Icc (l-ε^20) (r+ε^20), |x-(l+r)/2| ≤ (r-l)/2+W/4
  range : Icc (l-ε^20) (r+ε^20) ⊆ Ioo (l-W/2) (r+W/2)
  cover : ∀ x, |x-(l+r)/2| ≤ (r-l)/2+W →
    (|x-l| ≤ W ∨ |x-r| ≤ W) ∨
    (|x-(l+r)/2| ≤ (r-l)/2+W/4 ∧ ∃ v ∈ Icc a b, q.graph (event t v y) = event t x y)

/-- The entrance discrepancy is O(ε²⁶); the extra displacement on
the side roots is O(ε⁴¹). We only use words of lengths one and two
on the actual cylinders centered at l₀,r₀. -/
theorem section_threshold (i : Family) (A D κ : ℝ) (hA : 0 ≤ A)
    (hD : 0 ≤ D) (hκ : 0 < κ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (q : Chart) (u : Field) (t : ℝ) (y : Y 2)
      (a b c l r l₀ r₀ scale : ℝ),
      ε^8/2 ≤ scale → a < b → q.e.ℓ = Pressure.row (ε * Pressure.slope i) →
      |l₀-l| ≤ D*ε^26 → |r₀-r| ≤ D*ε^26 →
      |q.Φ (event t a y)-l₀| ≤ D*ε^41 → |q.Φ (event t b y)-r₀| ≤ D*ε^41 →
      (∀ v ∈ Icc a b, let p := event t v y
        q.Valid p ∧ q.u =ᶠ[𝓝 (q.graph p)] u ∧ q.e.ℓ (q.U p) = v+c ∧ q.J p ≤ 1 ∧
        dist (q.U p) rest ≤ κ/2 ∧ ‖fun j => q.K j p‖ ≤ κ/2) →
      (∀ x, |x-l₀| ≤ scale/2 ∨ |x-r₀| ≤ scale/2 →
        ContDiffAt ℝ 2 u (event t x y) ∧
        ∀ β : PressureWord.Word, 0 < β.length → β.length ≤ 2 →
          ‖PressureWord.jet β u (event t x y)‖ ≤ A / ε^(8*β.length)) →
      FixedSection q u t y a b c l r (scale/8) κ ε := by
  let B := ‖Pressure.row (Pressure.slope i)‖
  have hB : 0 ≤ B := norm_nonneg _
  filter_upwards [wall_threshold ((1+B)*A) κ D hκ] with ε hh
  obtain ⟨he,he₁,hw,hd,small⟩ := hh
  intro q u t y a b c l r l₀ r₀ scale hs ab hrow hl hr hl' hr' hold hside
  have row : ‖q.e.ℓ‖ ≤ B/ε := by rw [hrow,row_norm i he]
  have hw' : ε^20 ≤ scale/8/4 := by linarith only [hw,hs]
  have hw₁ : ε^20 ≤ scale/8 := by linarith only [hw',pow_pos he 20]
  have shift : D*ε^26 ≤ ε^20/2 := by
    linarith only [hd,mul_nonneg hD (pow_nonneg he.le 41)]
  have left : |q.Φ (event t a y)-l| ≤ ε^20/2 :=
    (abs_sub_le _ l₀ _).trans (by linarith only [hl,hl',hd])
  have right : |q.Φ (event t b y)-r| ≤ ε^20/2 :=
    (abs_sub_le _ r₀ _).trans (by linarith only [hr,hr',hd])
  have old (v : ℝ) (hv : v ∈ Icc a b) : OldRoot q u (event t 0 y) rest (κ/2) c v := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hold v hv
    constructor <;> rw [ray_event] <;> assumption
  have sides (x : ℝ) (hx : |x-l| ≤ scale/8 ∨ |x-r| ≤ scale/8) :
      SideJets u A ε (restartRayAt (event t 0 y) x) := by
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
    have hcont : ContinuousOn (fun v => q.Φ (event t v y)) (Icc a b) := by
      have h := HasDerivAt.continuousOn (fun v hv =>
        ((old v hv).on_chart (half_pos hκ).le).1)
      rw [ray_event] at h
      exact h
    rcases cut_coverage ab.le hcont hw' left right hx with ext|⟨flat,v,hv,hv'⟩
    · exact Or.inl ext
    · refine Or.inr ⟨flat,v,hv,?_⟩
      have g := graph_ray q (event t 0 y) v
      rw [ray_event,hv'] at g
      exact g

end MHDFourCusp.MHD.GraphVector.FixedWall
end

#print axioms MHDFourCusp.MHD.GraphVector.FixedWall.section_threshold
