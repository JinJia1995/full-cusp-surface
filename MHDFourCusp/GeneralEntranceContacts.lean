import MHDFourCusp.GeneralEntranceSourceFace

/-!
# Tilted contact at every angle, with the higher order on the selected charts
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
open Fiber (Budget ContactGraph CenteredPencil)
open General.Entry (eventually_small)

def Contacts {P : FullBoundary.Problem 2 State} (u : Development P) (B : Box) (q : Chart)
    (i : Family) (ε R : ℝ) (w : Budget) (N m : ℕ) (H : ℝ) : Prop :=
  ∃ (T : Angles → ℝ) (X : Angles → Point), ∃ lo hi : ℝ, 0 < lo ∧ hi ≤ 2*ε^50 ∧
    ContactGraph u q B.start (ε*R) lo hi T X ∧
    ∃ a b : Space, ∃ r > (0:ℝ), Icc a b ⊆ Icc B.lo B.hi ∧ a 0 = -r ∧ b 0 = r ∧
      (∀ j : Axis, a j.succ = 0) ∧ (∀ j : Axis, b j.succ = 2*Real.pi) ∧
      ∃ x : CenteredPencil u q B.start i ε (ε*R) w a b T X,
        ∀ z, (x.trial z).N = N ∧
          HighField a b (x.trial z).q (x.trial z).F ε (x.trial z).T m H

theorem contacts (s : Site c₀ i B₁ J₁ R) (δ : ℝ) (hΔ : 0 < Δ) (E : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {S : Set State} {g : Cauchy.Datum}
      {u : Development (Cauchy.problem S g)} {B : Box} {q : Chart} {η A H : ℝ} {N m : ℕ},
      Greatest u → s.Front u B q δ ε η A N →
      HighPencil u q B.start i ε R (s.p.paid i s.hκ δ hΔ E 0)
        (s.p.paid i s.hκ δ hΔ E R) B.lo B.hi N m H →
      Contacts u B q i ε R (s.p.paid i s.hκ δ hΔ E R) N m H := by
  let setup := s.p.setup i s.hκ δ hΔ E
  let tilted := s.p.paid i s.hκ δ hΔ E R
  have size : setup.prices.threshold i ≤ R := s.covered
  filter_upwards [self_mem_nhdsWithin,setup.cover_periodic i size tilted,
    eventually_small s.p.C (div_pos i.k_pos (by norm_num : (0:ℝ) < 50))]
    with ε he cover small
  intro S g u B q η A H N m hu h pencil
  obtain ⟨per,src⟩ := source_face h hu he small
  obtain ⟨data,sub,_,flat,every⟩ := pencil.select (w := setup) h.positive
    (fun _ => rfl) per src
  obtain ⟨hi,T,X,cap,graph,x,actual⟩ := cover data flat (fun z p hp => (every z p hp).2.2)
  refine ⟨T,X,data.flat.T,hi,data.flat.pos,cap,graph,data.a,data.b,data.r,data.positive,
    sub,data.left,data.right,data.lo,data.up,x,?_⟩
  intro z
  rw [actual z]
  exact ⟨(every z _ _).1,(every z _ _).2.1⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.contacts
