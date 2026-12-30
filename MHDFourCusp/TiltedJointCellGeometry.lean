import MHDFourCusp.TiltedJointEntryBox
import MHDFourCusp.TiltedJointEntryClock
import MHDFourCusp.TiltedJointRestriction
import MHDFourCusp.TiltedJointRegular

/-!
# The geometry of the restricted incoming cell

The clock change and translation alter only time, so the label bound
holds throughout the slab.  The parent cell and the transverse area
are fixed before ε is chosen; only the label interval shrinks.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set Filter Topology
open PressureEnergy (Box event Space)
open PressureRows (Axis db dy D)
open Divergence (dt)
open CartesianEnergy (bottom)
open MHDFourCusp.Terminal.ClockVariation (box cutoff)
open MHDFourCusp.Terminal.EntranceCell.Compression (ReadyFace)
open scoped ContDiff

variable {k : Cut} {b B : Box} {i : Family} {ψ : Point → ℝ} {δ Δ ε K G d s : ℝ}

private theorem zero_on_entry {t : Point →L[ℝ] ℝ}
    (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0) (z : Space) :
    t (event 0 z) = 0 := by
  have hz : (∑ j : Fin 3, z j • (Pi.single j 1 : Space)) = z := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  have hzero (j : Fin 3) : t (Cartesian.e (some j)) = 0 := by
    cases j using Fin.cases with
    | zero => exact hb
    | succ j => exact hy j
  rw [event,zero_smul,zero_add,← hz,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_smul,Cartesian.spatial_single,map_smul,hzero,smul_zero]

namespace EntryData

theorem of_ready (hd : 0 < δ) (hs : 0 ≤ s) (face : ReadyFace i B k.q δ ε K)
    (ht : k.t dt = 1) (hb : k.t db = 0) (hy : ∀ j : Axis, k.t (dy j) = 0)
    (ho : k.d₀ = B.start • dt) (hl : k.g = lowerLapse ψ ε)
    (hψ : ContDiff ℝ ∞ ψ) (hfixed : ∀ x, D dt ψ x = 0)
    (hbound : ∀ z ∈ CartesianEnergy.cell δ, |ψ (event 0 z)| ≤ G)
    (hchart : (entryBox hd hs).On (fun x => ∀ᶠ y in 𝓝 x, Smooth k.q (k.F y))) :
    k.EntryData (entryBox hd hs) B i ψ δ ε K G := by
  refine ⟨face,?_,?_,ht,fun z => zero_on_entry hb hy z,hl,hψ,hfixed,
    fun z => hbound z z.property,hchart⟩
  · rw [face.left,face.right]
    rfl
  · change k.d₀ = (B.start - 0) • dt
    rwa [sub_zero]

theorem cell_sides (h : k.EntryData b B i ψ δ ε K G) :
    b.lo = bottom δ ∧ b.hi = CartesianEnergy.top δ := by
  have hl : b.lo ∈ Icc B.lo B.hi := h.cell ▸ left_mem_Icc.mpr b.sides
  have hu : b.hi ∈ Icc B.lo B.hi := h.cell ▸ right_mem_Icc.mpr b.sides
  have hl' : B.lo ∈ Icc b.lo b.hi := h.cell.symm ▸ left_mem_Icc.mpr B.sides
  have hu' : B.hi ∈ Icc b.lo b.hi := h.cell.symm ▸ right_mem_Icc.mpr B.sides
  exact ⟨(le_antisymm hl'.1 hl.1).trans h.face.left,
    (le_antisymm hu.2 hu'.2).trans h.face.right⟩

theorem periodic (h : k.EntryData b B i ψ δ ε K G) (hy : ∀ j : Axis, k.t (dy j) = 0)
    (hper : ∀ j : Axis, Function.Periodic ψ ((2*Real.pi) • dy j))
    (hΦ : ∀ j : Axis, Function.Periodic k.q.Φ ((2*Real.pi) • dy j))
    (hu : ∀ j : Axis, Function.Periodic k.q.u ((2*Real.pi) • dy j)) :
    k.Periodic b := by
  obtain ⟨hl,hr⟩ := h.cell_sides
  have hshift (j : Axis) : b.shift j = (2*Real.pi) • dy j := by
    rw [Box.shift,hr,hl,CartesianEnergy.top_y,CartesianEnergy.bottom_y,sub_zero]
    rfl
  constructor
  · intro j
    rw [hshift,map_smul,hy,smul_zero]
  · intro j
    rw [hshift,h.lapse]
    intro x
    simp only [lowerLapse,hper j x]
  · intro j
    rw [hshift]
    exact hΦ j
  · intro j
    rw [hshift]
    exact hu j

theorem cell_geometry (h : k.EntryData b B i ψ (Δ*ε^2) ε K G) (hr : Δ*ε^2 ≤ d) :
    b.On (fun x => |k.F x (some 0)| ≤ Δ*ε^2) ∧
    Icc b.lo b.hi ⊆ Icc (bottom d) (CartesianEnergy.top d) ∧
    Δ*ε^2 ≤ b.hi 0 - b.lo 0 ∧
    (2*Real.pi)^2 ≤ (b.hi 1 - b.lo 1)*(b.hi 2 - b.lo 2) := by
  obtain ⟨hl,hu⟩ := h.cell_sides
  have hc : Icc b.lo b.hi = CartesianEnergy.cell (Δ*ε^2) := by rw [hl,hu]; rfl
  refine ⟨?_,?_,?_,?_⟩
  · intro s _ z hz
    have hz' : z ∈ CartesianEnergy.cell (Δ*ε^2) := hc ▸ hz
    change |k.F (event s z) (some 0)| ≤ Δ*ε^2
    rw [F,affineClock,PressureRows.clockChange,h.origin]
    simpa [dt,event,PressureEnergy.vec,Cartesian.e] using (CartesianEnergy.mem_cell.mp hz').1
  · rw [hc]
    exact CartesianEnergy.cells hr
  · have hside := b.sides 0
    rw [hl,hu,CartesianEnergy.bottom_zero,CartesianEnergy.top_zero] at hside ⊢
    linarith only [hside]
  · have period (j : Fin 2) : b.hi j.succ - b.lo j.succ = 2*Real.pi := by
      rw [hu,hl,CartesianEnergy.top_y,CartesianEnergy.bottom_y,sub_zero]
    rw [pow_two]
    exact (congrArg₂ (· * ·) (period 0) (period 1)).symm.le

theorem shrinking_geometry (Δ : ℝ) (hd : 0 < d) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {k : Cut} {b B : Box} {i : Family} {ψ : Point → ℝ} {K G : ℝ},
      k.EntryData b B i ψ (Δ*ε^2) ε K G →
      b.On (fun x => |k.F x (some 0)| ≤ Δ*ε^2) ∧
      Icc b.lo b.hi ⊆ Icc (bottom d) (CartesianEnergy.top d) ∧
      Δ*ε^2 ≤ b.hi 0 - b.lo 0 ∧
      (2*Real.pi)^2 ≤ (b.hi 1 - b.lo 1)*(b.hi 2 - b.lo 2) := by
  have hδ : ∀ᶠ ε : ℝ in 𝓝 0, Δ*ε^2 < d :=
    (show ContinuousAt (fun x : ℝ => Δ*x^2) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using hd)
  filter_upwards [hδ.filter_mono nhdsWithin_le_nhds] with ε hε
  intro k b B i ψ K G h
  exact h.cell_geometry hε.le

end EntryData
end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.EntryData.of_ready
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.EntryData.periodic
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.EntryData.shrinking_geometry
