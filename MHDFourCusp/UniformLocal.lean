import MHDFourCusp.ScaleSelection

/-!
# A uniform neighborhood for the two-transverse-variable charts

Compare physical spatial jets after multiplying every spatial column
by J/ε. The reference jets then stay O(ε) from a fixed flat jet on
the full incoming rectangle. This permits an ε-independent tolerance
in these units, or a tolerance proportional to ε in the J-weighted
units of LocalReference. The inverse gap never depends on ε.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureRows

theorem weighted_div (J : ℝ) {ε : ℝ} (q : CartesianJet) :
    weighted (J/ε) q = ((weighted J q).1,ε⁻¹ • (weighted J q).2) := by
  rw [div_eq_inv_mul]
  simp only [weighted,Prod.smul_mk,← smul_smul]
  rfl

theorem weighted_dist {J ε ζ : ℝ} {p q : CartesianJet} (he : 0 < ε) (hu : ε ≤ 1)
    (hz : 0 < ζ) (hh : dist (weighted J p) (weighted J q) < ζ*ε) :
    dist (weighted (J/ε) p) (weighted (J/ε) q) < ζ := by
  rw [weighted_div,weighted_div,Prod.dist_eq,dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he)]
  rw [Prod.dist_eq,max_lt_iff] at hh
  refine max_lt (hh.1.trans_le ?_) ?_
  · exact mul_le_of_le_one_right hz.le hu
  · rw [← div_eq_inv_mul,div_lt_iff₀ he]
    exact hh.2

end MHDFourCusp.MHD.PressureRows

namespace MHDFourCusp.Terminal
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Linearized MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (weighted jetAt Selection)
open scoped ContDiff

variable {ε η B r R L δ ζ : ℝ} {C τ a x : Family → ℝ}
  {T : ℝ → ℝ} {U : Field} {i : Family} {q : Point}
  {d : Development (planeProblem ε)} {w : Reference ε η R U τ a x i}

abbrev FixedSelection (i : Family) := Selection i rest (Pressure.slope i)

/-- A branch chosen at the fixed rest state, before choosing the
Cauchy amplitude, solution or family of terminal charts. -/
def fixedSelection (i : Family) : FixedSelection i :=
  Classical.choice (PressureRows.selection i rest_oblique (slope_ne i))

namespace Reference

theorem weighted_close (h : Ready ε η B r C T U τ a x)
    (hd : PlaneConclusion ε η B r C T U τ a x d)
    (ha : Accurate ε η R L U τ a x i w) (s : FixedSelection i)
    (hq : q ∈ outgoing (Ioc ((timingData i).time ε-η) (τ i)) R) (ht : q.1 < τ i)
    (y : Y 2) :
    dist (weighted (w.J q/ε) (jetAt d.sol (w.base q y))) s.axisJet ≤ L*ε := by
  have hf := (s.flat _ (show dist rest rest < s.r by rw [dist_self]; exact s.radius)).2
  rw [PressureRows.weighted_div,weighted_eq h hd w hq ht y,
    Window.spatial,Selection.axisJet,hf,normalized_rest]
  simp only [Prod.smul_mk,smul_zero,Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
  refine max_le (by rw [dist_eq_norm]; exact (ha.all _ hq).state) ?_
  have hh := (ha.all _ hq).column
  rw [← dist_eq_norm] at hh
  have he := ha.pos
  have heq := dist_smul₀ ε (ε⁻¹ • w.N q) (Pressure.slope i • column i rest)
  rw [smul_inv_smul₀ he.ne',Real.norm_eq_abs,abs_of_pos he] at heq
  rw [heq,show L * ε^2 = ε*(L*ε) by ring] at hh
  exact (mul_le_mul_left he).mp hh

/-- This test allows physical spatial columns to differ by ζε/J.
It uses the value of J on the reference at the chosen point. -/
def ScaledNearby (d : Development (planeProblem ε)) (w : Reference ε η R U τ a x i)
    (t : Selection i (w.ch.state (τ i,a i)) (denom i ε)) (ζ : ℝ) (q : Point) : Prop :=
  0 < w.J q ∧ ∀ y : Y 2, ∀ (v : Divergence.Field) (p : Space 2),
    ContDiffAt ℝ 2 v p → (∀ᶠ z in 𝓝 p, Divergence.SolvesAt v z) →
    dist (weighted (w.J q/ε) (jetAt v p))
      (weighted (w.J q/ε) (jetAt d.sol (w.base q y))) < ζ →
    ∀ c : ℝ, ∃ Φ : Divergence.Scalar,
      PressureRows.Chart.WithGap ⟨v,Φ,t.e⟩ c p t.δ ∧
      w.J q/2 < PressureRows.D PressureRows.db Φ
        (PressureRows.forward v t.e.ℓ c p) ∧
      PressureRows.D PressureRows.db Φ (PressureRows.forward v t.e.ℓ c p) < 2*w.J q

theorem ScaledNearby.nearby {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}
    (h : ScaledNearby d w t ζ q) (he : 0 < ε) (hu : ε ≤ 1) (hz : 0 < ζ) :
    Nearby d w t (ζ*ε) q :=
  ⟨h.1,fun y v p hv hs hq => h.2 y v p hv hs (PressureRows.weighted_dist he hu hz hq)⟩

theorem in_rectangle (h : Ready ε η B r C T U τ a x)
    (hε : PlaneEndpoint.budget C * ε < η/2) (hh : δ ≤ η/2) (hr : δ ≤ R/4)
    (hq : dist q (τ i,0) < δ) (ht : q.1 < τ i) :
    q ∈ outgoing (Ioc ((timingData i).time ε-η) (τ i)) R := by
  have hc : |τ i - (timingData i).time ε| ≤ PlaneEndpoint.budget C*ε :=
    (h.formation.endpoints.close i).time
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,max_lt_iff] at hq
  exact ⟨⟨by linarith only [(abs_lt.mp hq.1).1,(abs_le.mp hc).1,hh,hε],ht.le⟩,
    abs_lt.mp (hq.2.trans_le hr)⟩

/-- Both transverse directions and all transverse points are included.
The radius for state and tilt, and the lower bound for the inverse,
are inherited from a single branch at rest. -/
structure UniformLocal (d : Development (planeProblem ε)) (w : Reference ε η R U τ a x i)
    (s : FixedSelection i) (t : Selection i (w.ch.state (τ i,a i)) (denom i ε))
    (δ ζ : ℝ) : Prop where
  branch : t.e = s.e.scaled ε
  gap : t.δ = s.δ
  radius : t.r = s.r/2
  all : ∀ q ∈ outgoing (Ioc ((timingData i).time ε-η) (τ i)) R,
    q.1 < τ i → ScaledNearby d w t ζ q
  charts : Local d w t δ (ζ*ε)

end Reference
/-- All smallness thresholds depend only on fixed constants. The time
and label radius may be taken to be min (η/2) (R/4). -/
theorem uniform_local (s : ∀ i, FixedSelection i) (C : Family → ℝ) (L : ℝ)
    (hη : 0 < η) (hR : 0 < R) :
    ∃ ζ > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {B r T U τ a x d},
      Ready ε η B r C T U τ a x → PlaneConclusion ε η B r C T U τ a x d →
      ∀ i (w : Reference ε η R U τ a x i), Accurate ε η R L U τ a x i w →
      ∃ t : Selection i (w.ch.state (τ i,a i)) (denom i ε),
        Reference.UniformLocal d w (s i) t (min (η/2) (R/4)) ζ := by
  choose χ r hχ hr hp using fun i => (s i).uniform_patch
  have hne : (Finset.univ : Finset Family).Nonempty := ⟨.leftFast,Finset.mem_univ _⟩
  let ζ := (Finset.univ.inf' hne r)/2
  have hz : 0 < ζ := half_pos ((Finset.lt_inf'_iff hne).mpr fun i _ => hr i)
  have hb (i : Family) : ζ ≤ r i / 2 :=
    div_le_div_of_nonneg_right (Finset.inf'_le r (Finset.mem_univ i)) (by norm_num)
  have small (c d : ℝ) (hd : 0 < d) : ∀ᶠ ε in 𝓝[>] (0:ℝ), c*ε < d :=
    eventually_nhdsWithin_of_eventually_nhds
      ((continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const
        (by simpa using hd))
  refine ⟨ζ,hz,?_⟩
  filter_upwards [small (PlaneEndpoint.budget C) _ (half_pos hη),small L ζ hz,
    eventually_all.mpr (fun i => small L _ (hχ i)),Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)]
    with ε ht hz' hc he B r₀ T U τ a x d h hd i w ha
  have hu : dist (w.ch.state (τ i,a i)) rest < χ i := by
    rw [← w.at_contact.2,dist_eq_norm]
    exact (ha.all _ w.center).state.trans_lt (hc i)
  obtain ⟨t,he',hδ,hR',hpatch⟩ := hp i hu ha.pos
  have hs (q) (hq : q ∈ outgoing (Ioc ((timingData i).time ε-η) (τ i)) R)
      (hq' : q.1 < τ i) : Reference.ScaledNearby d w t ζ q := by
    have hj := w.J_pos hq hq'
    refine ⟨hj,?_⟩
    intro y v p hv hg hh c
    apply hpatch hj _ hv hg c
    have ha' := Reference.weighted_close h hd ha (s i) hq hq' y
    exact (dist_triangle _ _ _).trans_lt
      ((add_lt_add hh (ha'.trans_lt hz')).trans_le (by linarith only [hb i]))
  refine ⟨t,he',hδ,hR',hs,lt_min (half_pos hη) (div_pos hR (by norm_num)),
    mul_pos hz ha.pos,?_,?_⟩
  · intro q hq hq'
    have ho := Reference.in_rectangle h ht (min_le_left _ _) (min_le_right _ _) hq hq'
    exact (hs q ho hq').nearby ha.pos he.2 hz
  · intro q hq hq' y
    have ho := Reference.in_rectangle h ht (min_le_left _ _) (min_le_right _ _) hq hq'
    obtain ⟨hv,hsol⟩ := Reference.smooth_physical h hd w ho hq' y
    obtain ⟨Φ,hΦ,_⟩ := (hs q ho hq').2 y d.sol (w.base q y) (hv.of_le (by decide)) hsol
      (by rwa [dist_self]) w.origin
    exact ⟨Φ,hΦ,Reference.agree h hd w ho hq' t y hΦ.toPatch⟩

/-- The pressure gap and the nearby-solution test hold simultaneously
on the four reference charts obtained from one physical development.
The three geometric radii and the jet tolerance ζ are independent of ε. -/
theorem uniform_local_reference :
    ∃ (B r R ρ L ζ : ℝ) (C : Family → ℝ), 0 < B ∧ 0 < r ∧ r ≤ 1 ∧ R ∈ Ioo (0:ℝ) (1/2) ∧
      ρ ∈ Ioo (0:ℝ) (R/4) ∧ 0 < L ∧ 0 < ζ ∧ (∀ i, 0 < C i) ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ T U τ a x d,
        PlaneConclusion ε 1 B r C T U τ a x d ∧
        ∀ i, ∃ w : Reference ε 1 R U τ a x i,
          Realized ε 1 B r R C T U τ a x d i w ∧ PlaneGap ε 1 R ρ L U τ a x i w ∧
          ∃ t : Selection i (w.ch.state (τ i,a i)) (denom i ε),
            Reference.UniformLocal d w (fixedSelection i) t (R/4) ζ := by
  obtain ⟨B,r,R,ρ,L,C,hB,hr,hr',hR,hρ,hL,hC,h⟩ := plane_gap
  obtain ⟨ζ,hζ,hp⟩ := uniform_local fixedSelection C L zero_lt_one hR.1
  refine ⟨B,r,R,ρ,L,ζ,C,hB,hr,hr',hR,hρ,hL,hζ,hC,?_⟩
  filter_upwards [h,hp] with ε he hu
  obtain ⟨T,U,τ,a,x,d,hd,hw⟩ := he
  refine ⟨T,U,τ,a,x,d,hd,fun i => ?_⟩
  obtain ⟨w,hf,hg⟩ := hw i
  have hv := hu hf.ready hd i w hg.toAccurate
  rw [min_eq_right (show R/4 ≤ 1/2 by linarith only [hR.2])] at hv
  exact ⟨w,hf,hg,hv⟩

end MHDFourCusp.Terminal
end
