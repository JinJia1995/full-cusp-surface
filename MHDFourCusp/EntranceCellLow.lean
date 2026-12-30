import MHDFourCusp.EntranceCellStrip

/-!
# Low order multiplier on the pressure strip

The speed derivative along the signed right vector is negative at
rest. Its strict margin survives the transverse tilt and the change
of pressure units. Use the increasing pressure label for the
multiplier, retaining the spatial cutoff in the cell integral.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (weighted jetAt Selection db)
open MHD.CartesianEnergy (Arrival perturbedProblem spaceJet Word)
open ClockVariation
open MHD.PressureEnergy (Box)
open MHD.PressureWord.Top (μ dJ)
open scoped ContDiff

variable {ε D r R ρ L F ζ s b l δ κ : ℝ} {N q p₀ P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}


open MHD.PressureRows (Eigen Args Slopes)
open MHD.PressureEnergy (Graph partialD)
open MHD.PressureEnergy.Solution (graph Bounds)
variable {η M H K : ℝ} {B : Box}

def compression (i : Family) (z : Args) : ℝ :=
  let e := (fixedSelection i).e
  fderiv ℝ e.speed z (e.vector z,0)

theorem at_rest (i : Family) : compression i (rest,0) = -i.k := by
  let e := (fixedSelection i).e
  let a := ContinuousLinearMap.inl ℝ State Slopes
  have hb := (fixedSelection i).branch
  have hf : e.speed ∘ a =ᶠ[𝓝 rest] eigenvalue i := hb.flat.mono fun _ h => h.1
  have hd : DifferentiableAt ℝ e.speed (a rest) :=
    hb.smooth.self_of_nhds.2.2.1.speed
  have he : fderiv ℝ e.speed (rest,0) (column i rest,0) = genuine i rest := by
    change _ = fderiv ℝ (eigenvalue i) rest (column i rest)
    rw [← hf.fderiv_eq (𝕜 := ℝ),fderiv_comp rest hd a.differentiableAt,a.fderiv]
    rfl
  rw [compression,hb.flat.self_of_nhds.2,normalized_rest,
    show (slope i • column i rest,(0:Slopes)) = slope i • (column i rest,(0:Slopes))
      by rw [Prod.smul_mk,smul_zero],map_smul,smul_eq_mul,mul_comm]
  exact (congrArg (· * slope i) he).trans (slope_compression i)

theorem near_rest (i : Family) :
    ∀ᶠ z in 𝓝 (rest,(0:Slopes)), compression i z < -fraction i := by
  obtain ⟨hs,hv,_⟩ := (fixedSelection i).branch.smooth.self_of_nhds
  have hh : ContDiffAt ℝ ∞ (compression i) (rest,0) :=
    (hs.fderiv_right (m := ∞) (by simp)).clm_apply (hv.prodMk contDiffAt_const)
  apply hh.continuousAt.eventually_lt continuousAt_const
  rw [at_rest,fraction]
  linarith only [i.k_pos]

structure LowRadius (i : Family) (κ H : ℝ) : Prop extends Radius i κ H where
  speed : ∀ v : Args, dist v (rest,0) ≤ κ → ∀ j, PressureEnergy.axis v.1 j ≤ 2
  slope : κ ≤ 1
  sign : ∀ v : Args, dist v (rest,0) ≤ κ → compression i v ≤ -fraction i

theorem low_radius (i : Family) : ∃ κ H, LowRadius i κ H := by
  obtain ⟨r,H,hr⟩ := radius i
  obtain ⟨a,ha,_,hs⟩ := ConeSpeed.closed_ball_speed
    (show Real.sqrt 3 < 2 by rw [Real.sqrt_lt' two_pos]; norm_num)
  obtain ⟨b,hb,hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (near_rest i)
  let κ := min (min r a) (min b 1)
  have h₁ : κ ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : κ ≤ a := (min_le_left _ _).trans (min_le_right _ _)
  have h₃ : κ ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hp := hr.pos
  refine ⟨κ,H,⟨by unfold κ; positivity,hr.bound,
    (mul_le_mul_of_nonneg_left h₁ (by norm_num)).trans hr.small,
    fun hv => hr.spectral (hv.trans (mul_le_mul_of_nonneg_left h₁ (by norm_num))),
    fun _ hv => hr.transverse _ (hv.trans h₁)⟩,?_,
    (min_le_right _ _).trans (min_le_right _ _),?_⟩
  · intro v hv j
    rw [Prod.dist_eq,max_le_iff] at hv
    exact (hs v.1 (Metric.mem_closedBall.mpr (hv.1.trans h₂)) j).le
  intro v hv
  exact (@hd v (Metric.mem_closedBall.mpr (hv.trans h₃))).le

theorem LowRadius.scaled_sign {f : PressureRows.Chart} {z : Space 2}
    (h : LowRadius i κ H) (he : 0 < ε) (hf : f.e = branch i ε)
    (ha : dist (f.args z) (rest,0) ≤ κ) :
    (f.frame z).ΛU (f.frame z).R ≤ -(fraction i * ε) := by
  change fderiv ℝ f.e.speed (f.args z) (f.e.vector (f.args z),0) ≤ _
  rw [hf]
  let e := (fixedSelection i).e
  change fderiv ℝ e.speed (f.args z) (ε • e.vector (f.args z),0) ≤ _
  rw [show (ε • e.vector (f.args z),(0:Slopes)) = ε • (e.vector (f.args z),(0:Slopes))
    by rw [Prod.smul_mk,smul_zero],map_smul,smul_eq_mul,mul_comm,← neg_mul]
  exact mul_le_mul_of_nonneg_right (h.sign _ ha) he.le

def test (δ : ℝ) := 1 / (48*δ)

/-- Compactness will be used only to bound these four expressions.
All are evaluated before the first zero of the spacing. -/
def quantities (g : Graph) (z : Space 2) : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ × ℝ :=
  (fun j => g.d j z,fun j => partialD (.y j) g.fields.J z / Real.sqrt (g.fields.J z),
    (g.q z).ΛU (g.q z).V - partialD .a g.fields.σ z,
    (g.q z).ΛU (g.q z).V - ∑ j, partialD (.y j) (g.d j) z)

theorem quantities_cont {g : Graph} {z : Space 2} (h : g.FrameC1 z)
    (hj : 0 < g.fields.J z) : ContinuousAt (quantities g) z := by
  have hh : ContinuousAt (fun x => (g.q x).ΛU (g.q x).V) z :=
    (h.ΛU.clm_apply (h.V.of_le (by decide))).continuousAt
  have hd : ContDiffAt ℝ 0 (fun x => ∑ j, partialD (.y j) (g.d j) x) z :=
    ContDiffAt.sum fun j _ => Graph.FrameC1.partial0 (.y j) (h.d j)
  exact (continuousAt_pi.mpr (fun j => (h.d j).continuousAt)).prodMk_nhds
    ((continuousAt_pi.mpr (fun j => (Graph.FrameC1.partial0 (.y j) h.J).continuousAt.div
      h.J.continuousAt.sqrt (Real.sqrt_pos.mpr hj).ne')).prodMk_nhds
      ((hh.sub (Graph.FrameC1.partial0 .a h.drift).continuousAt).prodMk_nhds
        (hh.sub hd.continuousAt)))

theorem compress {g : Graph} {z : Space 2} {c L : ℝ}
    (hs : (g.q z).ΛU (g.q z).R ≤ -c) (hj : 0 < g.fields.J z)
    (ha : ‖quantities g z‖ ≤ L) : g.Compression c L z := by
  simp only [quantities,Prod.norm_def,max_le_iff,Real.norm_eq_abs] at ha
  refine ⟨hs,fun j => ?_,fun j => ?_,(le_abs_self _).trans ha.2.2.1,
    (le_abs_self _).trans ha.2.2.2⟩
  · simpa only [Real.norm_eq_abs] using (norm_le_pi_norm _ j).trans ha.1
  have hv := (norm_le_pi_norm _ j).trans ha.2.1
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (Real.sqrt_pos.mpr hj)] at hv
  exact (div_le_iff₀ (Real.sqrt_pos.mpr hj)).mp hv

theorem Cell.low (c : Cell q ρ L κ M K B u w) (hr : LowRadius i κ H)
    (hd : 0 < δ) (hf : Fits ε (τ i) δ B) :
    ∃ E > (0:ℝ), Bounds B (chart u w ρ) id (test δ) δ (fraction i * ε) E := by
  let f := chart u w ρ
  let g := graph f id (test δ)
  have he := c.clock.scale.pos
  have hj (s) (hs : s ∈ Icc B.start B.stop) (z) (hz : z ∈ Icc B.lo B.hi) :
      0 < g.fields.J (PressureEnergy.event s z) := (c.strip.smooth s hs z hz).valid.positive
  obtain ⟨E,hE,hh⟩ := bounded (B := B) (f := quantities g)
    (fun s hs z hz => quantities_cont (c.strip.slab.frame _ s hs z hz) (hj s hs z hz))
  refine ⟨E,hE,by unfold test; positivity,?_,c.clock.clock.rate.le,?_,?_,?_,?_,?_⟩
  · unfold test
    exact le_of_eq (by field_simp; ring)
  · intro s hs z hz
    exact hr.speed _ (c.points s hs z hz).close
  · intro s hs z hz j
    have hv := (c.points s hs z hz).close
    rw [Prod.dist_eq,max_le_iff,dist_zero_right] at hv
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm _ j).trans (hv.2.trans hr.slope)
  · intro s hs z hz
    rw [space_event]
    change |PressureRows.label (event s (z 0) _)| ≤ _
    rw [PressureRows.label,long_event]
    exact (hf.labels hz).trans (by linarith only [hd])
  · intro s hs z hz
    rw [deriv_id]
    exact zero_le_one
  intro s hs z hz
  exact compress (hr.scaled_sign he rfl (c.points s hs z hz).close) (hj s hs z hz) (hh s hs z hz)

end MHDFourCusp.Terminal.EntranceCell
end
