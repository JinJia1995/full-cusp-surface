import MHDFourCusp.GeneralSideWalls

/-!
# The actual angular pressure tilt and oscillation of the physical entrance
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

open General.Entry (eventually_small)
open General.Entry.Sample (scaled_slopes)
open Fiber (transverse_oscillation)

structure Aligned (s : Site c₀ i B₁ J₁ R) (u : Development (Cauchy.problem S g))
    (B : Box) (q : Chart) (β δ ε η A D : ℝ) (N : ℕ) : Prop extends
    Incoming s u B q β δ ε η A D N where
  center : dist (background β) s.u ≤ s.r/4
  tilt : ∀ y ∈ Icc B.lo B.hi, ‖fun j => q.K j (event B.start y)‖ ≤ η^53
  change : ∀ y z : Cell B, y.val 0 = z.val 0 →
    |q.Φ (event B.start y)-q.Φ (event B.start z)| ≤ η^52

theorem Incoming.align (h : Incoming s u B q β δ ε η A D N)
    (hβ : dist (background β) s.u ≤ s.r/4)
    (fee : 4*Real.pi*(1*η^53) ≤ 1*η^52)
    (tilt : ∀ y ∈ Icc B.lo B.hi, ‖fun j => q.K j (event B.start y)‖ ≤ η^53) :
    Aligned s u B q β δ ε η A D N := by
  refine ⟨h,hβ,tilt,?_⟩
  have width (j : Axis) : B.hi j.succ - B.lo j.succ ≤ 2*Real.pi := by
    rw [h.front.actual.rate.left,h.front.actual.rate.right,
      CartesianEnergy.bottom_y,CartesianEnergy.top_y,sub_zero]
  have smooth (z) (hz : z ∈ Icc B.lo B.hi) :
      DifferentiableAt ℝ q.Φ (event B.start z) :=
    ((face_reg h.front).1 _ (left_mem_Icc.mpr B.time) z hz).graph.differentiableAt (by simp)
  intro y z hz
  simp only [one_mul] at fee
  refine (transverse_oscillation (f := q.Φ) (s := B.start) width smooth ?_ y z hz).trans fee
  intro w hw j
  exact (norm_le_pi_norm (fun j => q.K j (event B.start w)) j).trans (tilt w hw)

theorem angle_small (c₀ : General.PlaneBounds) (i : Family) (F : ℝ) (hJ : 1 < J) (N : ℕ)
    (hk : 2 ≤ k) (hn : 55 ≤ n) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x : Sample c₀ i F J N k n, x.ε = ε →
    ∀ {δ : ℝ} (hd : 0 < δ), δ < x.ρ/2 → ∀ η ≥ ε, ∀ (e : Eigen)
      {S : Set State} {g : Cauchy.Datum} (u : Development (Cauchy.problem S g)),
      let B := x.face hd
      ∀ z ∈ Icc B.lo B.hi, ‖fun j => (x.full u e).K j (event B.start z)‖ ≤ η^53 := by
  have raw := scaled_slopes (c := c₀) (i := i) (B := F) (N := N) (a := 54) (j := 0)
    (show 0+1 ≤ k by omega) (by omega) hn hJ hk
  obtain ⟨C,_,bound⟩ := raw.2 [] le_rfl
  filter_upwards [eventually_small C zero_lt_one] with ε small
  rintro x rfl δ hd hr η hη e S g u B z hz
  rw [x.face_target hd hr z hz]
  let y := x.onFace hd hr z hz
  have b : ‖(y.ε^54)⁻¹ • (fun j => y.cross j y.target : PressureRows.Slopes)‖ ≤ C := bound y
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pow_pos y.pos 54)),
    inv_mul_le_iff₀ (pow_pos y.pos 54)] at b
  have eq (j : Axis) : (x.full u e).K j y.target = y.cross j y.target :=
    DFunLike.congr_fun (y.cut_germ.fderiv_eq (𝕜 := ℝ)) _
  rw [funext eq]
  apply b.trans
  change x.ε^54*C ≤ η^53
  rw [pow_succ,mul_assoc,mul_comm x.ε C]
  exact (mul_le_of_le_one_right (pow_pos x.pos 53).le small).trans (pow_le_pow_left₀ x.pos.le hη _)

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.Incoming.align
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.angle_small
