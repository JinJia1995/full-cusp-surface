import MHDFourCusp.GeneralPencilMeasured
import MHDFourCusp.GeneralSideSlopes
import MHDFourCusp.GeneralSideFront
import MHDFourCusp.GeneralEntrancePlacement

/-!
# Physical coordinates from a general smooth entrance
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

theorem read_site (s : Site c₀ i B₁ J₁ R) (w : Budget) (M F : ℝ) (hp : 0 ≤ M)
    (hJ : 1 < J) (hk : 12 ≤ k) (hN : 11 ≤ M₁) (hn : 112 ≤ n) :
    ∃ d : PencilBounds, d.w = w ∧ d.k = reserve B₁ J₁/2 ∧ d.M = M ∧
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ x : Sample c₀ i F J M₁ k n, x.ε = ε →
      (⟨x.b,x.ready.inlet.hb⟩ : fields) ∈ s.patch →
      ∀ {δ : ℝ} (hd : 0 < δ), δ < x.ρ/2 →
      ∀ {S : Set State} {g : Cauchy.Datum} {u : Development (Cauchy.problem S g)}
        {A H : ℝ} {j N m : ℕ}, Greatest u → S ⊆ Ω →
        let B := x.face hd
        let q := x.full u s.e
        s.Front u B q δ ε (s.unit x) A j →
        (∀ y ∈ Icc B.lo B.hi, dist (q.args (event B.start y)) (background x.b,0) ≤ M*ε) →
        Contacts u B q i ε R w N m H →
        ∃ T Y, Nonempty (MeasuredPencil u i d (s.e.scaled (gauge i x.b)) x.b ε x.t x.x m H T Y) := by
  obtain ⟨L,base⟩ := branch_cost (e := s.e.scaled s.d) (U := s.u) s.lens.pos
    (fun _ hz => s.lens.signed_spectrum s.scale hz)
  let d : PencilBounds :=
    ⟨w,s.u,s.r,2*L,reserve B₁ J₁/2,M,s.lens.pos,mul_pos two_pos base.cost,half_pos s.hκ,hp⟩
  refine ⟨d,rfl,rfl,rfl,?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,w.coordinates_at i (half_pos s.hκ) base,
    tilt_words c₀ i F hJ hk hN hn,placement (c := c₀) (i := i) (N := M₁) (k := k) (n := n) F J,
    eventually_small s.p.C (div_pos i.k_pos (by norm_num : (0:ℝ) < 50))]
    with ε he read tilt near small
  rintro x rfl hx δ hd hr S g u A H j N m hu press B q h close ⟨T,Y,lo,hi,low,cap,graph,
    a,b,l,width,sub,left,right,down,up,p,high⟩
  have src := (source_face h hu he.1 small).2.restrict sub
  have row : q.e = (s.e.scaled (gauge i x.b)).scaled x.ε := (scaled_twice _ _ _).symm
  have ratio : gauge i x.b/s.d ∈ Icc (1:ℝ) 2 :=
    ⟨hx.2.1.le,hx.2.2.le.trans s.room.bound⟩
  have branch := base.scale ratio
  rw [scaled_twice,div_mul_cancel₀ _ s.scale] at branch
  have entry (y : Icc a b) := face_margin h y (sub y.property)
  have angle := read (τ := x.t) (x := x.x) p press h.positive width left right down up src
    branch row rfl entry (fun y => tilt x rfl hd hr s.e u y (sub y.property))
    (fun y => near x rfl hd hr y (sub y.property)) low cap graph
  exact ⟨T,Y,⟨⟨q,a,b,l,x.ε*R,i.k/2,s.p.words,lo,hi,h.positive,width,left,right,down,up,src,
    branch,row,entry,fun y => close y (sub y.property),low,cap,graph,angle,p,
    fun z => (high z).2⟩⟩⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.read_site
