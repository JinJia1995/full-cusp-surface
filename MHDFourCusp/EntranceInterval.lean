import MHDFourCusp.EntranceLabels

/-!
# The common interval in pressure and in physical space

We invert the new label on a fixed interval. The old map to physical
space is strictly increasing on the larger interval. This identifies
the entire range in which the new inverse is unique.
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

open MHD.PressureRows (pressureX forward db label)
variable {y : Y 2} {l : ℝ}

structure EntranceStrip (N q : ℕ) (ρ : ℝ) (u : Development (perturbedProblem ε ξ))
    (d : Development (planeProblem ε)) (w : Reference ε 1 R U τ a x i)
    (t : Selection i (w.ch.state (τ i,a i)) (denom i ε)) : Prop where
  size : ρ ∈ Ioo (0:ℝ) (R/4)
  error : rowCost i / ε * (ε^q/2) < ρ/2
  incoming : ∀ s ∈ Times ε τ i, s ∈ Ioo ((timingData i).time ε-1) (τ i)
  points : ∀ s ∈ Times ε τ i, ∀ b, |b| ≤ ρ → ∀ y : Y 2, Entered u d w t s b y N q

namespace EntranceStrip

variable (g : EntranceStrip N q ρ u d w t)
include g

theorem box (hs : s ∈ Times ε τ i) (hb : |b| ≤ ρ) :
    (s,b) ∈ outgoing (Ioc ((timingData i).time ε-1) (τ i)) R :=
  ⟨Ioo_subset_Ioc_self (g.incoming _ hs),abs_lt.mp (hb.trans_lt g.size.2)⟩

theorem levels (hs : s ∈ Times ε τ i) (y : Y 2) :
    LevelMap (pressureLevel u w s y) ρ (rowCost i / ε * (ε^q/2)) := by
  refine ⟨g.size.1,g.error,fun b hb => (g.points _ hs _ hb y).displacement,?_⟩
  intro b hb
  have hv := (g.points _ hs _ hb y).change (g.box hs hb)
  exact ⟨_,hv.2,hv.1⟩

theorem position_cont (hs : s ∈ Times ε τ i) :
    ContinuousOn (fun b => w.Φ (s,b)) (Icc (-ρ) ρ) :=
  fun _ hb => (w.spacing (g.box hs (abs_le.mpr hb))).continuousAt.continuousWithinAt

theorem position_strict (hs : s ∈ Times ε τ i) :
    StrictMonoOn (fun b => w.Φ (s,b)) (Icc (-ρ) ρ) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (g.position_cont hs) ?_
  intro b hb
  have hy := g.box hs (b := b) (abs_le.mpr (show b ∈ Icc (-ρ) ρ from interior_subset hb))
  exact (w.J_pos hy (g.incoming s hs).2).trans_eq (w.spacing hy).deriv.symm

theorem ends_cont (hs : s ∈ Times ε τ i) (hb : |b| ≤ ρ) :
    ContinuousAt (fun v => w.Φ (v,b)) s := by
  have ho : outgoing (Ioc ((timingData i).time ε-1) (τ i)) R ∈ 𝓝 (s,b) :=
    prod_mem_nhds (Ioc_mem_nhds (g.incoming s hs).1 (g.incoming s hs).2)
      (isOpen_Ioo.mem_nhds (g.box hs hb).2)
  exact (w.smooth_Φ.continuousOn.continuousAt ho).comp (f := fun v : ℝ => (v,b))
    (continuousAt_id.prodMk_nhds continuousAt_const)

theorem represented (hs : s ∈ Times ε τ i) {z : ℝ}
    (hz : z ∈ Icc (w.Φ (s,-ρ)) (w.Φ (s,ρ))) :
    ∃ b, |b| ≤ ρ ∧ w.Φ (s,b) = z := by
  obtain ⟨b,hb,he⟩ := intermediate_value_Icc (neg_le_self g.size.1.le) (g.position_cont hs) hz
  exact ⟨b,abs_le.mpr hb,he⟩

theorem interior_position (hs : s ∈ Times ε τ i) (hb : |b| < ρ) :
    w.Φ (s,b) ∈ Ioo (w.Φ (s,-ρ)) (w.Φ (s,ρ)) := by
  have hh := neg_le_self g.size.1.le
  have hx := abs_le.mp hb.le
  exact ⟨g.position_strict hs (left_mem_Icc.mpr hh) hx (abs_lt.mp hb).1,
    g.position_strict hs hx (right_mem_Icc.mpr hh) (abs_lt.mp hb).2⟩

end EntranceStrip

/-- The choice is used only where the preimage is proved unique. -/
def oldLabel (u : Development (perturbedProblem ε ξ))
    (w : Reference ε 1 R U τ a x i) (ρ s l : ℝ) (y : Y 2) :=
  Classical.epsilon fun b => |b| ≤ ρ ∧ pressureLevel u w s y b = l

def actualPosition (u : Development (perturbedProblem ε ξ))
    (w : Reference ε 1 R U τ a x i) (ρ : ℝ) (z : Space 2) :=
  w.Φ (time 2 z,oldLabel u w ρ (time 2 z) (label z) (FullAtlas.transverse z))

theorem actual_event (u : Development (perturbedProblem ε ξ))
    (w : Reference ε 1 R U τ a x i) (ρ s l : ℝ) (y : Y 2) :
    actualPosition u w ρ (event s l y) = w.Φ (s,oldLabel u w ρ s l y) := by
  simp [actualPosition,PressureRows.label]

namespace EntranceStrip

variable (g : EntranceStrip N q ρ u d w t)
include g

theorem old (hs : s ∈ Times ε τ i) (hl : |l| ≤ ρ/2) (y : Y 2) :
    |oldLabel u w ρ s l y| < ρ ∧ pressureLevel u w s y (oldLabel u w ρ s l y) = l ∧
    |oldLabel u w ρ s l y-l| ≤ rowCost i / ε * (ε^q/2) := by
  obtain ⟨b,hb,he,hδ,hu⟩ := (g.levels hs y).unique hl
  have h₁ : |oldLabel u w ρ s l y| ≤ ρ ∧ pressureLevel u w s y (oldLabel u w ρ s l y) = l :=
    Classical.epsilon_spec (show ∃ b, |b| ≤ ρ ∧ pressureLevel u w s y b = l from ⟨b,hb.le,he⟩)
  rw [hu _ h₁.1 h₁.2]
  exact ⟨hb,he,hδ⟩

theorem pin (hs : s ∈ Times ε τ i) (hl : |l| ≤ ρ/2) (y : Y 2) {z : ℝ}
    (hz : z ∈ Icc (w.Φ (s,-ρ)) (w.Φ (s,ρ)))
    (hp : t.e.ℓ (u.sol (event s z y)) = l + w.origin) :
    actualPosition u w ρ (event s l y) = z := by
  obtain ⟨b,hb,he⟩ := g.represented hs hz
  have hm : pressureLevel u w s y b = l := by
    rw [pressureLevel,Window.base,he,← t.branch.signed,hp,add_sub_cancel_right]
  have ho := g.old hs hl y
  rw [actual_event,(g.levels hs y).strict.injOn (abs_le.mp ho.1.le) (abs_le.mp hb)
    (ho.2.1.trans hm.symm),he]

end EntranceStrip
end MHDFourCusp.Terminal
end
