import MHDFourCusp.GeneralRestartBound
import MHDFourCusp.GeneralRestartGlue
import MHDFourCusp.GeneralGraphExtend

/-!
# Advancing the graph fraction by a uniform positive amount
-/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field SolvesAt)
open CartesianEnergy
open scoped ContDiff
variable {R G T : ℝ → ℝ} {θ β ε r D B m L s F c : ℝ} {n N p P q k : ℕ}
  {τ : Family → ℝ} {U : PlaneRays.Profile} {V W : Field} {g ξ : Space → State}
  {d : PlaneBounds} {φ : ℝ → State}
variable {K : Set State} {b : ℝ}

def Reaches (β : ℝ) (R : ℝ → ℝ) (g : Space → State) (θ : ℝ) := ∃ V, Stage β R θ g V

theorem StepBound.advance (hβ : β ∈ fields) (h : StepBound β K b R g) (hr : Roof ε G R)
    (hk : IsCompact K) (safe : GraphStep.Safe K) (hb : 0 ≤ b) :
    ∃ d > (0:ℝ), ∀ θ, 0 < θ → Reaches β R g θ → Reaches β R g (min (θ+d) 1) := by
  obtain ⟨l,u,hl,hu,hm⟩ := hr.bounds
  obtain ⟨r,hp,J,_,_,step⟩ :=
    GraphStep.Centered.uniform_extension (background β) isOpen_univ hk safe (subset_univ K) hb
  let d := r/(4*u)
  have hd : 0 < d := by unfold d; positivity
  have hd' : (2*d)*u < r := by
    have eq : 2*d*u = r/2 := by unfold d; field_simp; ring
    exact eq.trans_lt (half_lt_self hp)
  refine ⟨d,hd,?_⟩
  rintro θ hθ ⟨V,v⟩
  let s := max 0 (θ-d)
  have hs : s < θ := max_lt hθ (sub_lt_self θ hd)
  have hs₀ : s ∈ Icc 0 θ := ⟨le_max_left _ _,hs.le⟩
  have ho := v.restrict hr.toRegion hs₀
  have hsm : ContDiff ℝ ∞ (fun y => s*R y) := contDiff_const.mul hr.smooth_all
  obtain ⟨W,w,extend⟩ := step _ _ hsm
    (restrictGraph_smooth hr.smooth_all (fun _ => v.smooth.contDiffAt))
    (v.periodic.slice R s) (h.slice ho)
  let δ := min (r/2) ((θ-s)*l)
  have hδ : 0 < δ := lt_min (half_pos hp) (mul_pos (sub_pos.mpr hs) hl)
  have hδ' : δ ≤ (θ-s)*l := min_le_right _ _
  have ha := v.onBand hr hs₀ (fun y => (hm y).1) hδ' safe (h.values v)
  obtain ⟨Y,hY,hY',left,right⟩ := extend δ hδ ((min_le_left _ _).trans_lt
    (half_lt_self hp)) V ha (fun z => by rw [restrictGraph,push_event])
  refine ⟨Y,v.extend hβ hr hs₀ ⟨le_min (add_nonneg hθ.le hd.le) zero_le_one,min_le_right _ _⟩
    hδ ?_ ?_ w hY hY' left right⟩
  · intro y
    have hy := hδ'.trans (mul_le_mul_of_nonneg_left (hm y).1 (sub_nonneg.mpr hs.le))
    linarith only [hy]
  · intro y
    have hx : min (θ+d) 1 - s ≤ 2*d := by
      linarith only [show θ-d ≤ s from le_max_right _ _,min_le_left (θ+d) (1:ℝ)]
    exact (mul_le_mul hx (hm y).2 (hr.positive y) (by positivity)).trans_lt hd'

theorem StepBound.finish (hβ : β ∈ fields) (h : StepBound β K b R g) (hr : Roof ε G R)
    (hk : IsCompact K) (safe : GraphStep.Safe K) (hb : 0 ≤ b)
    (hp : 0 < θ) (seed : Reaches β R g θ) : Reaches β R g 1 := by
  obtain ⟨d,hd,advance⟩ := h.advance hβ hr hk safe hb
  have prop (n : ℕ) : Reaches β R g (min (θ+n*d) 1) := by
    induction n with
    | zero => simpa [min_eq_left seed.choose_spec.time.2] using seed
    | succ n ih =>
      by_cases hx : θ+n*d ≤ 1
      · rw [min_eq_left hx] at ih
        rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
        exact advance _ (by positivity) ih
      · rw [min_eq_right (le_of_not_ge hx)] at ih
        rw [Nat.cast_succ,add_mul,one_mul,min_eq_right (by linarith only [hx,hd])]
        exact ih
  obtain ⟨n,hn⟩ := exists_nat_ge (1/d)
  have hl := (div_le_iff₀ hd).mp hn
  simpa only [min_eq_right (by linarith only [hl,hp] : 1 ≤ θ+n*d)] using prop n

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.StepBound.advance
#print axioms MHDFourCusp.MHD.General.Comparison.StepBound.finish
