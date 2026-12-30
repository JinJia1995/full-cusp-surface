import MHDFourCusp.GeneralEntranceIndex

/-!
# Simultaneous physical and energy units on every selected entrance
-/
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Entry
open Cusp Set Filter Topology Regional
open PressureWord (Point Index Word step jet jet_smooth jet_zero jet_cons jet_congr jet_linear normalIndex sideIndex)
open PressureWord.Ordinary (SmoothJetBound PositiveJetBound Bound)
open scoped ContDiff
open PlaneRays (X Profile Background)
open PlaneEquations (CharacteristicAt SolutionAt pulled amplitude weak)
open Interaction (spacing graph)
open Cusp.FullAtlas (event)
open PressureRows (db)
open Divergence (Field)
variable {c : PlaneBounds} {i : Family} {B J : ℝ} {N k n : ℕ}

namespace Sample
local notation (name := entryBothFaces) "Σ₁" => Sample c i B J N k n

open PressureRows (Eigen Chart Axis dy)
open PressureEnergy (Box Space)
open PressureWord.Top (Cell)
open PressureWord.Top.Joint
open PressureWord.Top.Joint.Fiber (uniformClockCost torusPencil)
open PressureWord.Top.Joint.EntryEnergy (charge)
open PressureWord.Top.Joint.Cut (PaidAtWidth)
open FullBoundary (Development Greatest)
variable {S : Set State} {g : Cauchy.Datum} {v : Development (Cauchy.problem S g)}
    {e : Eigen} {u : State} {r δ ε η a κ τ P : ℝ}
open PressureWord.Top.Joint.EntryEnergy (FieldFace rateCost)
open MHDFourCusp.Terminal.EntranceCell.Compression (physicalPrefixes)
variable {B₁ J₁ w₁ : ℝ} {j : ℕ}

structure Site.Front (s : Site c i B₁ J₁ P) (v : Development (Cauchy.problem S g))
    (b : Box) (q : Chart) (δ ε η A : ℝ) (j : ℕ) : Prop where
  positive : 0 < b.start
  later : b.start < b.stop
  physical : b.stop ∈ physicalPrefixes (Cauchy.problem S g) b q
  range : η ∈ Icc ε (s.τ*ε)
  row : q.e = (s.e.scaled s.d).scaled η
  actual : Initial s.p i s.u b q (reserve B₁ J₁) δ ε ε s.r s.a
  energy : Initial s.p i s.u b q (reserve B₁ J₁) δ ε η s.r s.a
  high : FaceJets b q η j A

def Site.unit (s : Site c i B₁ J₁ P) (x : Σ₁) := gauge i x.b/s.d*x.ε

theorem Site.both_faces (s : Site c i B₁ J₁ P) (B : ℝ)
    (hJ : 1 < J) (hk : j+1 ≤ k) (hN : j ≤ N) (h₂ : 14 ≤ k)
    (hn : 51*(j+1)+3 ≤ n) :
    ∃ A ≥ (0:ℝ), ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ hδ : 0 < δ, ∀ᶠ ε in 𝓝[>] (0:ℝ),
    ∀ x : Sample c i B J N k n, x.ε = ε →
      (⟨x.b,x.ready.inlet.hb⟩ : fields) ∈ s.patch →
      δ < x.ρ/2 → ∀ {w₁ : ℝ}, x.Order B₁ J₁ w₁ 13 14 717 →
      ∀ {S : Set State} {g : Cauchy.Datum} {v : Development (Cauchy.problem S g)},
        x.Attached v → s.Front v (x.face hδ) (x.full v s.e) δ ε (s.unit x) A j := by
  obtain ⟨A,hA,both⟩ := s.supply.assemble s.lens.toWindow s.scale s.radius s.τ B hJ hk hN h₂ hn
  refine ⟨A,hA,?_⟩
  filter_upwards [both,s.supply s.a s.radius 1] with δ high low
  obtain ⟨hd,high⟩ := high
  obtain ⟨_,low⟩ := low
  refine ⟨hd,?_⟩
  filter_upwards [high,low] with ε high low
  rintro x rfl hb hr w₁ o S g v av
  have b := high x rfl hb hr o av
  obtain ⟨near,scale⟩ := x.nearby_scale hb
  have ac := low (x.reduce o) rfl near hr x.ε ⟨le_rfl,by rw [one_mul]⟩
  exact ⟨x.face_positive hd,x.face_later hd,b.start.physical,scale,b.row,
    ac.transfer b.start.matched b.start.position,b.data,b.high⟩

theorem Site.Front.physical_row {s : Site c i B₁ J₁ P}
    {b : Box} {q : Chart} {A : ℝ} (h : s.Front v b q δ ε η A j) (he : 0 < ε) :
    ∃ f : Eigen, q.e = f.scaled ε ∧
      NormalRows.Region (PressureWord.symbols f) (spectralSet s.u s.r s.p.R)
        (spectralOpen s.u s.r) := by
  have pos := he.trans_le h.range.1
  let d := η*s.d/ε
  have ne : d ≠ 0 := div_ne_zero (mul_ne_zero pos.ne' s.scale) he.ne'
  refine ⟨s.e.scaled d,?_,(s.lens.region ne s.p.R).1⟩
  rw [h.row,scaled_twice,scaled_twice,show ε*d = η*s.d from mul_div_cancel₀ _ he.ne']

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.Site.both_faces
#print axioms MHDFourCusp.MHD.General.Entry.Sample.Site.Front.physical_row
