import MHDFourCusp.GeneralEntranceSlopeCover

/-!
# Finite spectral choices with a common lower bound on the energy order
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
local notation (name := entrySites) "Σ₁" => Sample c i B J N k n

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

/-- Only upper bounds on the spatial aperture are used to select the order.
The exterior alternative is unnecessary since the full entrance is angularly small. -/
structure Site (c : PlaneBounds) (i : Family) (B J P : ℝ) where
  e : Eigen
  u : State
  r : ℝ
  p : Prices
  d : ℝ
  τ : ℝ
  a : ℝ
  n : ℕ
  hκ : 0 < reserve B J
  tilt : 0 < P
  lens : Lens i e u r
  supply : Supply c i B J e u r p
  covered : (p.cover i hκ).threshold i ≤ P
  scale : d ≠ 0
  room : ScaleRoom i (6*P) τ
  radius : 0 < a
  order : 32 ≤ n
  flow : ∀ N ≥ n, ∀ δ > (0:ℝ), δ ≤ 1 →
    PaidAtWidth hκ i (e.scaled d) (spectralSet u r p.R) (torusPencil P)
      p.D p.two_nonneg 1 a δ N

def Site.patch (s : Site c i B J P) : Set fields := nearby i s.u s.r s.d s.τ

theorem Site.patch_open (s : Site c i B J P) : IsOpen s.patch :=
  nearby_open _ _ _ _ _

theorem local_site {hκ : 0 < reserve B J} (hP : 0 < P)
    (low : HasSlope c B J hκ i P) (b : fields) :
    ∃ s : Site c i B J P, b ∈ s.patch := by
  obtain ⟨e,u,r,p,lens,near,supply,covered⟩ := low b
  obtain ⟨τ,room⟩ := scale_room i (show 0 ≤ 6*P by positivity)
  obtain ⟨d,hd,unit⟩ := choose_unit i b lens.pos room.above
  obtain ⟨reg,domain⟩ := lens.region hd p.R
  obtain ⟨a,ha,n,hn,flow⟩ :=
    Cut.maximal_paid_fields_on_subcells hκ i (e.scaled d) (torusPencil P)
      reg domain p.hD p.two_nonneg zero_lt_one zero_lt_one
  refine ⟨⟨e,u,r,p,d,τ,a,n,hκ,hP,lens,supply,covered,hd,room,ha,hn,flow⟩,?_⟩
  exact ⟨near,unit.2⟩

theorem finite_sites (c : PlaneBounds) (hB : 0 < B) (hJ : 1 < J) :
    ∃ P > (0:ℝ), ∃ s : ∀ i, Finset (Site c i B J P),
      ∀ i, ∀ b : fields, ∃ v ∈ s i, b ∈ v.patch := by
  classical
  obtain ⟨P,hP,low⟩ := common_slope c hB hJ
  choose v hv using fun i b => local_site hP (low i) b
  choose t cover using fun i =>
    finite_backgrounds (fun b => (v i b).patch_open) (hv i)
  refine ⟨P,hP,fun i => (t i).image (v i),?_⟩
  intro i b
  obtain ⟨y,hy,hb⟩ := cover i b
  exact ⟨v i y,Finset.mem_image_of_mem _ hy,hb⟩

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.Site.patch_open
#print axioms MHDFourCusp.MHD.General.Entry.Sample.local_site
#print axioms MHDFourCusp.MHD.General.Entry.Sample.finite_sites
