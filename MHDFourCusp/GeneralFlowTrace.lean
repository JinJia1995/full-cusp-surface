import MHDFourCusp.TiltedJointRestriction
import MHDFourCusp.TiltedJointEntryCollar

/-!
# Restriction and collar estimates with a variable quadratic lower bound
-/
set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 9600
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set Filter Topology
open PressureEnergy (Box event)
open MHDFourCusp.Terminal.EntranceCell.Compression (ReadyFace restrictFace)
open CartesianEnergy (narrow_face)
open MHDFourCusp.Terminal.ClockVariation (cutoff)
open MHDFourCusp.Terminal.EntranceCell (cutoff_collar_label)

/-- The quadratic lower bound is a parameter of the incoming family. -/
structure FieldTrace (κ : ℝ) (i : Family) (B : Box) (q : PressureRows.Chart)
    (ε R A : ℝ) : Prop extends MHDFourCusp.Terminal.EntranceCell.NormalFace B q ε R A where
  floor : LowerMatrix.Face B q κ
  low : ∃ z ∈ Icc B.lo B.hi, q.J (event B.start z) ≤ (51/50)*i.k*ε^51

variable {κ : ℝ}

private theorem minimum_set (B : Box) (q : MHD.PressureRows.Chart) :
    μ B q B.start = sInf ((fun z => q.J (event B.start z)) '' Icc B.lo B.hi) := by
  unfold μ
  congr 1
  ext v
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z,z.property,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z,hz⟩,rfl⟩

theorem narrow_fields (hκ : 0 < κ) (i : Family) {Δ δ : ℝ} (hΔ : 0 < Δ) (hδ : 0 < δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ hr : 0 < Δ*ε^2,
      ∀ (B : Box) (q : MHD.PressureRows.Chart) (R A K : ℝ),
        ReadyFace i B q δ ε K → FieldTrace κ i B q ε R A →
        let b := restrictFace B hr
        Icc b.lo b.hi ⊆ Icc B.lo B.hi ∧
        μ b q b.start = μ B q B.start ∧
        ReadyFace i b q (Δ*ε^2) ε K ∧ FieldTrace κ i b q ε R A := by
  filter_upwards [self_mem_nhdsWithin,narrow_face (H := (51/50)*i.k) hΔ
    hκ hδ] with ε he hn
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
    rw [minimum_set,minimum_set]
    exact same
  refine ⟨incl,hm,⟨⟨?_,?_⟩,rfl,rfl,hm.le.trans ready.low⟩,⟨⟨?_,?_⟩,?_,low⟩⟩
  · exact fun z hz => ready.upper z (incl hz)
  · exact fun z hz => ready.derivative z (incl hz)
  · exact fun z hz => trace.state_bound z (incl hz)
  · exact fun z hz => trace.derivative z (incl hz)
  · exact fun z hz => trace.floor z (incl hz)


def fieldFloor (κ Δ : ℝ) := LowerMatrix.floor κ (Δ/2)

theorem fieldFloor_pos (hκ : 0 < κ) {Δ : ℝ} (hΔ : 0 < Δ) : 0 < fieldFloor κ Δ :=
  LowerMatrix.floor_pos hκ (half_pos hΔ)

private theorem field_quadratic {a Δ ε ρ x J : ℝ} (ha : 0 < a) (hΔ : 0 < Δ)
    (hw : Δ*ε^2 ≤ ρ) (hx : ρ/2 ≤ |x|) (hf : a*x^2 ≤ J) :
    2*(a*(Δ/2)^2/2)*ε^4 ≤ J := by
  have hl : Δ*ε^2/2 ≤ |x| := (div_le_div_of_nonneg_right hw (by norm_num)).trans hx
  have hs := pow_le_pow_left₀ (by positivity) hl 2
  rw [sq_abs] at hs
  exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left hs ha.le).trans hf)

variable {k : Cut} {b B : Box} {i : Family} {ψ : Point → ℝ}
  {δ ε K G Δ ρ η : ℝ}

namespace EntryData
variable (h : k.EntryData b B i ψ δ ε K G)
include h

theorem field_initial (hκ : 0 < κ) (he : 0 < ε) (hΔ : 0 < Δ) (hw : Δ*ε^2 ≤ ρ)
    (hχ : b.χ = cutoff ρ) (hf : LowerMatrix.Face B k.q κ) :
    ∀ z ∈ Icc b.lo b.hi, b.weight z < 1 ∨ b.slope z ≠ 0 →
      2*fieldFloor κ Δ*ε^4 ≤ k.q.J (event B.start z) := by
  intro z hz hn
  have hr := (mul_pos hΔ (pow_pos he 2)).trans_le hw
  exact field_quadratic hκ hΔ hw (cutoff_collar_label hr hχ hn) (hf z (h.cell ▸ hz))

theorem field_collar (hκ : 0 < κ) {R A : ℝ} (he : 0 < ε) (he₁ : ε ≤ 1)
    (hsmall : ((1+G)*K + G*i.k)*ε^2 + ε^5 ≤ (3/1000:ℝ)*i.k*ε)
    (hmargin : fastFactor i * (((51/50)*i.k)/clockFactor i) * ε^46 ≤ fieldFloor κ Δ)
    (hd : b.On (fun x => k.FirstDrift x ε)) (hΔ : 0 < Δ) (hw : Δ*ε^2 ≤ ρ)
    (hχ : b.χ = cutoff ρ) (hf : FieldTrace κ i B k.q ε R A) :
    ∀ s ∈ Icc b.start b.stop, ∀ z ∈ Icc b.lo b.hi, b.weight z < 1 ∨ b.slope z ≠ 0 →
      fieldFloor κ Δ*ε^4 ≤ k.q.J (k.F (event s z)) :=
  fun s hs z hz hn => h.collar_label he he₁ hsmall hmargin hd s hs ⟨z,hz⟩
    (h.field_initial hκ he hΔ hw hχ hf.floor z hz hn)

end EntryData

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.narrow_fields
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.fieldFloor_pos
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.EntryData.field_initial
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.EntryData.field_collar
