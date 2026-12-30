import MHDFourCusp.GeneralEntranceSupply

/-!
# Uniform entrance estimates for the periodic chart of the physical solution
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
local notation (name := entryAssemble) "Σ₁" => Sample c i B J N k n

open PressureRows (Eigen Chart)
open PressureEnergy (Box Space)
open PressureWord.Top (Cell)
open PressureWord.Top.Joint.Cut (FieldTrace)
open PressureWord.Top.Joint.Fiber (EntryWords)
open PressureWord.Top.Joint.EntryEnergy (FieldFace rateCost shift_ready shift_trace match_curvature)
open MHDFourCusp.Terminal.EntranceCell (MatchesFace)
open MHDFourCusp.Terminal.EntranceCell.Compression (ReadyFace)
open PressureWord.Hierarchy (curvature)
open FullBoundary (Development)
variable {S : Set State} {g : Cauchy.Datum} {v : Development (Cauchy.problem S g)}
    {e : Eigen} {u : State} {r δ ε η a κ τ : ℝ}
open PressureWord.Top.Joint.EntryEnergy (jets_match)
variable {B₁ J₁ d : ℝ} {p : Prices} {j : ℕ}

structure Provided (p : Prices) (s : Σ₁) (v : Development (Cauchy.problem S g))
    (e : Eigen) (u : State) (r a d κ A : ℝ) (j : ℕ) (hd : 0 < δ) : Prop where
  start : s.Start v e hd
  row : (s.full v e).e = (e.scaled d).scaled (gauge i s.b/d*s.ε)
  data : Initial p i u (s.face hd) (s.full v e) κ δ s.ε (gauge i s.b/d*s.ε) r a
  high : FaceJets (s.face hd) (s.full v e) (gauge i s.b/d*s.ε) j A

theorem Supply.assemble (h : Supply c i B₁ J₁ e u r p) (w : Window i e u r)
    (hd : d ≠ 0) (ha : 0 < a) (τ B : ℝ)
    (hJ : 1 < J) (hk : j+1 ≤ k) (hN : j ≤ N) (h₂ : 14 ≤ k)
    (hn : 51*(j+1)+3 ≤ n) :
    ∃ A ≥ (0:ℝ), ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ hδ : 0 < δ, ∀ᶠ ε in 𝓝[>] (0:ℝ),
    ∀ s : Sample c i B J N k n, s.ε = ε →
      (⟨s.b,s.ready.inlet.hb⟩ : fields) ∈ nearby i u r d τ →
      δ < s.ρ/2 → ∀ {w₁ : ℝ}, s.Order B₁ J₁ w₁ 13 14 717 →
      ∀ {S : Set State} {g : Cauchy.Datum} {v : Development (Cauchy.problem S g)},
        s.Attached v → Provided p s v e u r a d (reserve B₁ J₁) A j hδ := by
  obtain ⟨A,hA,high⟩ := w.face_jets c B hJ hk hN (by omega) hn
  refine ⟨A,hA,?_⟩
  filter_upwards [h a ha τ] with δ low
  obtain ⟨hδ,low⟩ := low
  refine ⟨hδ,?_⟩
  filter_upwards [low,high,w.start c B N hJ (show 2 ≤ k by omega)
    (show 2 ≤ n by omega)] with ε low high start
  rintro s rfl hb hr w₁ o S g v av
  obtain ⟨near,scale⟩ := s.nearby_scale hb
  have near' : dist (background s.b) u ≤ r/2 := near.trans (by linarith only [w.pos])
  have m := start s rfl near' hδ hr av
  have z := low (s.reduce o) rfl near hr _ scale
  have y := high s rfl near' hδ hr _ scale.1
  exact ⟨m,s.change_unit e hd,z.transfer m.matched m.position,jets_match m.matched m.position y⟩

theorem Provided.inputs {s : Sample c i B J N k n} {hδ : 0 < δ} {A : ℝ}
    (h : Provided p s v e u r a d κ A j hδ) :
    FieldFace (s.face hδ) (s.full v e) (gauge i s.b/d*s.ε) a p.D p.V p.L A j
      (spectralSet u r p.R) := h.data.fields_high h.high

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.Supply.assemble
#print axioms MHDFourCusp.MHD.General.Entry.Sample.Provided.inputs
