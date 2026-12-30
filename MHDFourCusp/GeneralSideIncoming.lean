import MHDFourCusp.GeneralSideFoot

/-!
# The actual incoming state is close to the moving magnetic background
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
open Cusp Set Filter Topology
open FullCover (Angles Slope)
open PressureRows (Chart Eigen Axis)
open PressureEnergy (Box event Space)
open Divergence (dt)
open Fiber (uniformClockCost torusProfile torusProfile_smooth entranceClock_smooth entranceClock_zero
  torus_clock_jet_uniform torus_clock_jet_uniform_of_pos)
open General.Entry.Sample (Static FaceJets)
open MHDFourCusp.Terminal.EntranceCell (MatchesFace)
open LowerMatrix (normalized normalized_smooth)
open Cut (canonicalCut entryBox)
open scoped ContDiff

variable {B b : Box} {q f : Chart} {e : Eigen} {K : Set Q}
    {η D r A M H E Y ρ T L V B₀ G L₁ H₁ c Λ ν₀ Δ d : ℝ} {N j : ℕ}
    {cut : ℝ → ℝ} {v : Slope}

open FullBoundary (Development Greatest)
open PressureRows (db dy)
open MHDFourCusp.Terminal.EntranceCell.Compression.Tilted (Lapse atlas position)
open General.Entry.Sample (Site spectralSet ScaleRoom)
open Cut (HighField)
open Fiber (HighPencil Trial fieldBudget)
variable {R ε δ : ℝ} {i : Family} {S : Set State} {g : Cauchy.Datum}
    {u : Development (Cauchy.problem S g)} {c₀ : General.PlaneBounds} {B₁ J₁ : ℝ}
    {s : Site c₀ i B₁ J₁ R} {m : ℕ}
open General.Entry (Sample)
open General.Entry.Sample (world resolved_centered target)
open PressureWord.Ordinary (SmoothJetBound)
open Fiber (atLabel)
open Fiber.CollarInverse (chart_foot_data incoming_lift fundamental_shift label_translate shift_graph)
open General (background fields)
open General.Entry.Sample (reserve)
open MHDFourCusp.Terminal.EntranceCell.Compression (physical_prefix_representation)
variable {β : ℝ}
variable {F J w₁ : ℝ} {k n j₀ : ℕ}

structure Incoming (s : Site c₀ i B₁ J₁ R) (u : Development (Cauchy.problem S g))
    (B : Box) (q : Chart) (β δ ε η A D : ℝ) (N : ℕ) : Prop where
  front : s.Front u B q δ ε η A N
  field : β ∈ fields
  eq : ∀ p ∈ u.dom, q.u p = u.sol p
  near : ∀ y ∈ Icc B.lo B.hi, ∀ᶠ p in 𝓝 (q.graph (event B.start y)), ContDiffAt ℝ ∞ q.u p
  close : ∀ y ∈ Icc B.lo B.hi, dist (q.U (event B.start y)) (background β) ≤ D*η

theorem Incoming.lower (h : Incoming s u B q β δ ε η A D m) (hm : N ≤ m) :
    Incoming s u B q β δ ε η A D N := by
  have high : FaceJets B q η N A := by
    refine ⟨fun z hz => ?_,fun z hz α ha => h.front.high.scaled z hz α (ha.trans hm)⟩
    have est := h.front.high.ordinary z hz
    exact ⟨fun α ha => est.packed α (ha.trans hm),fun α ha => est.position α (by omega)⟩
  exact ⟨{h.front with high := high},h.field,h.eq,h.near,h.close⟩

theorem face_close (s : Site c₀ i B₁ J₁ R) (F : ℝ) (hJ : 1 < J)
    (N : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) :
    ∃ D ≥ (0:ℝ), ∀ x : Sample c₀ i F J N k n, ∀ {δ : ℝ} (hd : 0 < δ), δ < x.ρ/2 →
      ∀ {S : Set State} {g : Cauchy.Datum} {u : Development (Cauchy.problem S g)} {A η : ℝ} {m : ℕ},
        x.Attached u → s.Front u (x.face hd) (x.full u s.e) δ x.ε η A m →
        Incoming s u (x.face hd) (x.full u s.e) x.b δ x.ε η A D m := by
  have est : SmoothJetBound target 0 (fun (x : Sample c₀ i F J N k n) y =>
      x.ε⁻¹ • (x.resolved y - background x.b)) :=
    resolved_centered (by omega) (by omega) hn hJ hk
  obtain ⟨D,hD,cover⟩ := est.2 [] le_rfl
  refine ⟨D,hD,?_⟩
  intro x δ hd hr S g u A η m attached h
  refine ⟨h,x.ready.inlet.hb,?_,attached.open_face hk s.lens.row hd hr,?_⟩
  · intro z hz
    change world u z = _
    simp only [world,if_pos hz]
  intro z hz
  rw [x.face_target hd hr z hz]
  let y := x.onFace hd hr z hz
  have av : y.Attached u := attached.atPoint _ _ _
  have germ := av.germ hk s.lens.row
  change dist ((y.full u s.e).U y.target) (background y.b) ≤ _
  rw [PressureRows.Chart.U,germ.graph.eq_of_nhds,germ.field.eq_of_nhds,dist_eq_norm]
  have fee : ‖y.ε⁻¹ • (y.resolved y.target - background y.b)‖ ≤ D := cover y
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr y.pos),inv_mul_le_iff₀ y.pos,mul_comm] at fee
  exact fee.trans (mul_le_mul_of_nonneg_left h.range.1 hD)

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.Incoming.lower
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.face_close
