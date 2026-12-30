import MHDFourCusp.GeneralEntranceRunRecord

/-!
# From the actual two-scale face to all clocks, conditional only on the side strips and restart
-/
set_option autoImplicit false
set_option maxHeartbeats 17400000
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
open General.Entry (eventually_small)
open General.Entry.Sample (across_units)
open Fiber (torusPencil_mem torusPencil_invariant torusProfile_bound)

set_option synthInstance.maxHeartbeats 280000

theorem launch (s : Site c₀ i B₁ J₁ R)
    (hN : s.n ≤ N) (hd : δ ∈ Ioc (0:ℝ) 1)
    (hm : 23 ≤ m) (hmN : m ≤ N) (tiny : Higher.level N m*m ≤ 1/10) :
    ∃ (Δ : ℝ) (hΔ : 0 < Δ), ∀ A : ℝ, ∀ Y ≥ (0:ℝ), ∃ E : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ η ∈ Icc ε (s.τ*ε), ∃ H ≥ (0:ℝ),
      ∀ {S : Set State} {g : Cauchy.Datum} {u : Development (Cauchy.problem S g)}
        {B : Box} {q : Chart}, Greatest u → s.Front u B q δ ε η A N →
        (∀ w : Run u B q η Δ R N, w.Regular Y) →
        (∀ w : Run u B q η Δ R N, w.Regular Y → w.Extends) →
        HighPencil u q B.start i ε R (s.p.paid i s.hκ δ hΔ E 0)
          (s.p.paid i s.hκ δ hΔ E R) B.lo B.hi N m H := by
  obtain ⟨reg,hΩ⟩ := s.lens.region s.scale s.p.R
  obtain ⟨M,H,test⟩ := StripNorm.uniform_test (S := Top.form) reg
    (fun z hz => ((metric_smooth (hΩ z hz)).comp z contDiffAt_fst).continuousAt.continuousWithinAt)
    (fun z hz => metric_pos (hΩ z hz)) (fun z _ => metric_comm z.1)
  obtain ⟨ν,Δ,_,hΔ,_,plan,prices⟩ :=
    s.flow N hN δ hd.1 hd.2 m hm hmN tiny s.p.budget s.p.covered
      δ 1 1 1 1 hd.1 le_rfl le_rfl
  refine ⟨Δ,hΔ,?_⟩
  intro A Y hY
  obtain ⟨E,next⟩ := prices 1 Y zero_lt_one hY
  refine ⟨E,?_⟩
  have unit : ∀ᶠ a : ℝ in 𝓝[>] 0, a ∈ Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  have fee := initial_small N M H (uniformClockCost N A) Δ zero_lt_one
  have tilt := eventually_small R (by norm_num : (0:ℝ) < 1/12)
  filter_upwards [s.room.rate s.p.K,across_units next s.τ,across_units fee s.τ,unit,
    across_units unit s.τ,across_units tilt s.τ,
    eventually_small s.p.C (div_pos i.k_pos (by norm_num : (0:ℝ) < 50))]
    with ε rate run cost he upper slope small
  intro η hη
  have pos := he.1.trans_le hη.1
  obtain ⟨hw,cut,profile,J,hJ,build⟩ := run η pos hη.2
  refine ⟨J,hJ,?_⟩
  intro S g u B q greatest h side extend
  refine on_pencil hw he.1 hη.1 s.tilt.le (s.p.paid i s.hκ δ hΔ E) ?_
  intro b z D hD d hd v hv α clock
  have cap := hd.trans hD
  have mem := torusPencil_mem z cap hv
  obtain ⟨ht,hb,hper⟩ := torusPencil_invariant R mem
  have bound (x : Point) : |torusProfile z d v x| ≤ 6*R :=
    (torusProfile_bound z hv x).trans (mul_le_mul_of_nonneg_left cap (by norm_num))
  have shift : η*d ≤ 1/12 := (mul_le_mul_of_nonneg_left cap pos.le).trans
    ((mul_comm _ _).trans_le (slope η pos hη.2))
  obtain ⟨sub,hg,c,φ,hT,stop,matched,germ,runs,finish⟩ :=
    build _ _ (rate η hη) _ mem (fun _ _ _ _ => bound _) ht hb hper
      u B q B.stop s.p.V s.p.V greatest h.positive h.later h.physical h.row
      (h.energy.rescaled he.1 hη.1) h.energy.trace h.energy.curve
  let w : Run u B q η Δ R N :=
    ⟨z,d,cap,v,hv,shift,hw,sub,hg,c,φ,_,hT,stop,matched,germ,runs⟩
  have regular := side w
  have inputs := w.inputs h (upper η pos hη.2) (hm.trans hmN) plan profile test
    (cost η pos hη.2).le regular
  obtain ⟨paid,_,per,trial,high,F,last,_⟩ := finish inputs (extend w regular)
  obtain ⟨t,tq,tF,tT,tn,_⟩ := trial _ (Or.inl rfl) α clock
  exact ⟨sub,w.recorded h he small hΔ hd α clock t tq tF tT tn paid per high last⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.launch
