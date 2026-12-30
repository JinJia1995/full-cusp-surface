import MHDFourCusp.GeneralSideData
import MHDFourCusp.GeneralSideAtlas
import MHDFourCusp.GeneralSideRead

/-!
# One contact bound for all physical approximations at a site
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
open General (background fields)
open General.Entry.Sample (scaled_twice across_units)
variable {β C κ : ℝ}
open General.Entry.Sample (Atlas Levels)
open General.Entry (Sample)
variable {t : Atlas c₀ B₁ J₁ R} {F J : ℝ} {k n M₁ : ℕ}
open General (gauge)
open Fiber (Budget)

open Fiber (PencilBounds MeasuredPencil BranchBounds branch_cost)
open General.Entry (eventually_small)
open General.Entry.Sample (placement reserve)
open General.Comparison (Sampled)
variable {σ w₁ : ℝ}

def Readings (s : Site c₀ i B₁ J₁ R) (d : PencilBounds) (δ F J ρ : ℝ)
    (M₁ k n m : ℕ) (ε : ℝ) : Prop :=
  ∀ b : fields, b ∈ s.patch → ∃ H ≥ (0:ℝ),
    ∀ {τ x σ w₁ : ℝ} {S : Set State} {g : Cauchy.Datum}
      {u : Development (Cauchy.problem S g)}, δ < σ/2 → Greatest u → S ⊆ Ω →
      Metric.ball (background b) ρ ⊆ S → Sampled c₀ i F J M₁ k n B₁ J₁ w₁ b ε σ τ x u →
      ∃ T Y, Nonempty (MeasuredPencil u i d (s.e.scaled (gauge i b)) b ε τ x m H T Y)

theorem ContactBounds.read (a : ContactBounds s δ) (F : ℝ) (hJ : 1 < J)
    (hk : 12 ≤ k) (hN : 11 ≤ M₁) (hn : 112 ≤ n) (ρ : ℝ) (m N : ℕ) :
    ∃ d : PencilBounds, d.w = a.cost ∧ d.k = reserve B₁ J₁/2 ∧ d.M = 2*(a.D+1) ∧
    ∀ᶠ ε in 𝓝[>] (0:ℝ), a.Works F J ρ M₁ k n m N ε → Readings s d δ F J ρ M₁ k n m ε := by
  have nonneg := a.hD
  obtain ⟨d,eq,curv,size,ev⟩ := read_site s a.cost (2*(a.D+1)) F (by positivity) hJ hk hN hn
  refine ⟨d,eq,curv,size,?_⟩
  filter_upwards [ev,Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)] with ε read he
  intro paid b hb
  obtain ⟨H,hH,get⟩ := paid b hb
  refine ⟨H,hH,?_⟩
  rintro τ x σ w₁ S g u hr hu press room ⟨z,hz,hb',rfl,rfl,rfl,ord,att⟩
  obtain ⟨aligned,full⟩ := get z hz hb' hr ord hu press room att
  have hx : (⟨z.b,z.ready.inlet.hb⟩ : fields) ∈ s.patch := by
    rwa [show (⟨z.b,z.ready.inlet.hb⟩ : fields) = b from Subtype.ext hb']
  have cap := aligned.front.range.2.trans (mul_le_mul_of_nonneg_right s.room.bound he.1.le)
  have short : s.unit z ∈ Ioc 0 1 :=
    ⟨he.1.trans_le aligned.front.range.1,cap.trans (by linarith [he.2])⟩
  rw [← hb']
  refine read z hz hx a.hd hr hu press aligned.front ?_ full
  intro y hy
  exact (aligned.start short a.hD y hy).trans
    ((mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ a.D+1)).trans_eq (by ring))

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.ContactBounds.read
