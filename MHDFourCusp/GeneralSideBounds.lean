import MHDFourCusp.GeneralSideSolve

/-!
# Choosing common cut widths and costs before the perturbation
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
open GraphVector.Centered (Branch Room)
open GraphVector.FixedWall (restart_threshold_at)
variable {β C κ : ℝ}
open General.Entry.Sample (Atlas Levels)
open General.Entry (Sample)
variable {t : Atlas c₀ B₁ J₁ R} {F J : ℝ} {k n M₁ : ℕ}
open General (gauge)
open Fiber (Budget)

structure ContactBounds (s : Site c₀ i B₁ J₁ R) (δ : ℝ) where
  A : ℝ
  D : ℝ
  Δ : ℝ
  E : ℝ
  hd : 0 < δ
  hA : 0 ≤ A
  hD : 0 ≤ D
  hΔ : 0 < Δ

namespace ContactBounds
variable (a : ContactBounds s δ)

def cost : Budget := s.p.paid i s.hκ δ a.hΔ a.E R

def Works (F J ρ : ℝ) (M₁ k n m N : ℕ) (ε : ℝ) : Prop :=
  ∀ b : fields, b ∈ s.patch → ∃ H ≥ (0:ℝ),
    ∀ x : Sample c₀ i F J M₁ k n, x.ε = ε → x.b = b → δ < x.ρ/2 →
      ∀ {w₁ : ℝ}, x.Order B₁ J₁ w₁ 13 14 717 →
      ∀ {S : Set State} {g : Cauchy.Datum} {u : Development (Cauchy.problem S g)},
        Greatest u → S ⊆ Ω → Metric.ball (background b) ρ ⊆ S → x.Attached u →
        let B := x.face a.hd
        let q := x.full u s.e
        Aligned s u B q x.b δ ε (s.unit x) a.A a.D (2*N+7) ∧
        Contacts u B q i ε R a.cost N m H

end ContactBounds

theorem costs (h : Levels t m N) (site : s ∈ t.sites i) (F : ℝ) (hJ : 1 < J)
    (hr : 0 < ρ) (safe : General.Slab.Safe ρ)
    (hk : 2*N+8 ≤ k) (hM : 2*N+7 ≤ M₁) (hn : 51*(2*N+8)+3 ≤ n) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ a : ContactBounds s δ, ∀ᶠ ε in 𝓝[>] (0:ℝ),
      a.Works F J ρ M₁ k n m N ε := by
  have order := h.order
  obtain ⟨A,hA,D,hD,all⟩ := prepare s F hJ hk hM (by omega) (by omega) hn
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,all] with δ hd ready
  obtain ⟨pos,start⟩ := ready
  obtain ⟨Δ,hΔ,E,finish⟩ := solve h site hd hr safe hA hD
  let a : ContactBounds s δ := ⟨A,D,Δ,E,pos,hA,hD,hΔ⟩
  refine ⟨a,?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,start,finish] with ε he beginAt endAt
  intro b hb
  let η := gauge i b/s.d*ε
  have range : η ∈ Icc ε (s.τ*ε) :=
    ⟨le_mul_of_one_le_left he.1.le hb.2.1.le,mul_le_mul_of_nonneg_right hb.2.2.le he.1.le⟩
  obtain ⟨H,hH,get⟩ := endAt η range
  refine ⟨H,hH,?_⟩
  intro x hx xb small w₁ lo S g u hu press sub attached
  have eq : (⟨x.b,x.ready.inlet.hb⟩ : fields) = b := Subtype.ext xb
  have ok := beginAt x hx (eq.symm ▸ hb) small lo attached
  have unit : s.unit x = η := by unfold Site.unit η; rw [hx,xb]
  rw [unit] at ok
  rw [← xb] at sub
  exact ⟨unit.symm ▸ ok,get hu press sub ok⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.costs
