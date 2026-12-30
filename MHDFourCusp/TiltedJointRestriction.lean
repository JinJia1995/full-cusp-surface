import MHDFourCusp.CylinderBounds
import MHDFourCusp.HighRate
import MHDFourCusp.LowerMatrixTrace

/-!
# Transfer of the actual incoming data to the shrinking cell

The new label aperture is Δ ε². All transverse periods and the
incoming time are unchanged. The pressure minimum is the same number,
not merely another upper bound of the correct order.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Compression
open Cusp Set Filter Topology
open MHD
open MHD.PressureEnergy (Box event)
open MHD.PressureWord.Top (μ level)
open MHD.CartesianEnergy (bottom top narrow_face)
open ClockVariation (box)

def restrictFace (B : Box) {r : ℝ} (hr : 0 < r) : Box :=
  { box 0 0 hr with start := B.start, stop := B.stop, time := B.time }

private theorem minimum_image (B : Box) (q : MHD.PressureRows.Chart) :
    μ B q B.start = sInf ((fun z => q.J (event B.start z)) '' Icc B.lo B.hi) := by
  unfold μ
  congr 1
  ext v
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z,z.property,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z,hz⟩,rfl⟩

theorem narrow_incoming (i : Family) {Δ δ : ℝ} (hΔ : 0 < Δ) (hδ : 0 < δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ hr : 0 < Δ*ε^2,
      ∀ (B : Box) (q : MHD.PressureRows.Chart) (R A K : ℝ),
        ReadyFace i B q δ ε K → PressureTrace i B q ε R A →
        let b := restrictFace B hr
        Icc b.lo b.hi ⊆ Icc B.lo B.hi ∧
        μ b q b.start = μ B q B.start ∧
        ReadyFace i b q (Δ*ε^2) ε K ∧ PressureTrace i b q ε R A := by
  filter_upwards [self_mem_nhdsWithin,narrow_face (H := (51/50)*i.k) hΔ
    (lower_pos i) hδ] with ε he hn
  change 0 < ε at he
  have hr := mul_pos hΔ (pow_pos he 2)
  refine ⟨hr,?_⟩
  intro B q R A K ready trace b
  let J := fun z => q.J (event B.start z)
  have eq : Icc B.lo B.hi = MHD.CartesianEnergy.cell δ := by
    rw [ready.left,ready.right]
    rfl
  obtain ⟨sub,low,same⟩ := hn J (by rw [← eq]; exact trace.floor)
    (by rw [← eq]; exact trace.low)
  rw [← eq] at sub same
  have incl : Icc b.lo b.hi ⊆ Icc B.lo B.hi := sub
  have hm : μ b q b.start = μ B q B.start := by
    rw [minimum_image,minimum_image]
    exact same
  refine ⟨incl,hm,⟨⟨?_,?_⟩,rfl,rfl,hm.le.trans ready.low⟩,⟨⟨?_,?_⟩,?_,low⟩⟩
  · exact fun z hz => ready.upper z (incl hz)
  · exact fun z hz => ready.derivative z (incl hz)
  · exact fun z hz => trace.state_bound z (incl hz)
  · exact fun z hz => trace.derivative z (incl hz)
  · exact fun z hz => trace.floor z (incl hz)

end MHDFourCusp.Terminal.EntranceCell.Compression
end
#print axioms MHDFourCusp.Terminal.EntranceCell.Compression.narrow_incoming
