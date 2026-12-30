import MHDFourCusp.PlaneGap
import MHDFourCusp.LocalReference
import MHDFourCusp.PressureEigenScale

/-!
# Changing the pressure unit without changing the inverse gap

Multiplication of the eigenvector by ε requires division of the row
by ε. This leaves the projection and its domain unchanged. In the
physical jet the tilt and the product Jσ also remain unchanged.
Thus all local inverse estimates can use the branch at rest with a
fixed normalization, before the Cauchy amplitude is chosen.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureRows
open Filter Topology
open Divergence (Point Field Scalar SolvesAt)
open scoped ContDiff

variable {i : Family} {a u : State} {d ε : ℝ}

namespace Eigen
variable {e : Eigen} {w : Args}

theorem Regular.scale (h : e.Regular w) (he : ε ≠ 0) : (e.scaled ε).Regular w := by
  refine ⟨h.speed,differentiableAt_const _ |>.smul h.vector,?_,?_⟩
  · filter_upwards [h.eigen] with v hv
    change e.M v (ε • e.vector v) = _
    rw [map_smul,hv,smul_zero]
  · filter_upwards [h.unit] with v hv
    rw [scale_unit he,hv]

theorem Magnetosonic.scale (h : e.Magnetosonic i a d) (he : ε ≠ 0) :
    (e.scaled ε).Magnetosonic i a (ε*d) := by
  refine ⟨?_,?_,?_⟩
  · change ε⁻¹ • e.ℓ = _
    rw [h.signed,Pressure.row,Pressure.row,mul_inv,smul_smul]
  · filter_upwards [h.smooth] with v hv
    refine ⟨hv.1,contDiffAt_const.smul hv.2.1,hv.2.2.1.scale he,?_⟩
    change LinearMap.ker (e.M v).toLinearMap = Submodule.span ℝ ({ε • e.vector v} : Set State)
    rw [Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr he)]
    exact hv.2.2.2
  · filter_upwards [h.flat] with v hv
    refine ⟨hv.1,?_⟩
    change ε • e.vector (v,0) = _
    rw [hv.2,Terminal.normalized_scale]

theorem Magnetosonic.nearby (h : e.Magnetosonic i a d) :
    ∀ᶠ u in 𝓝 a, e.Magnetosonic i u d := by
  have hf : Tendsto (fun u : State => (u,(0:Slopes))) (𝓝 a) (𝓝 (a,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [hf.eventually (eventually_eventually_nhds.mpr h.smooth),
    eventually_eventually_nhds.mpr h.flat] with v hv ht
  exact ⟨h.signed,hv,ht⟩

theorem scale_project (e : Eigen) (he : ε ≠ 0) (q : Data) (v : State) :
    ((e.scaled ε).frame q).coeff.P v = (e.frame q).coeff.P v := by
  change v - (ε⁻¹ * e.ℓ v) • (ε • e.vector (q.U,q.K)) = v - e.ℓ v • e.vector (q.U,q.K)
  rw [smul_smul,mul_right_comm,inv_mul_cancel₀ he,one_mul]

/-- The gap hypothesis without its shift may be tested by setting
the spacing to zero. The projected operator has no spacing dependence. -/
theorem scale_lower (he : ε ≠ 0) (q : Data)
    (h : Cusp.Normal.Gap (e.frame {q with J := 0}).coeff)
    (hs : |q.J * ((e.scaled ε).frame q).σ| ≤ h.δ/2) :
    ∃ g : Cusp.Normal.Gap ((e.scaled ε).frame q).coeff, g.δ = h.δ := by
  refine ⟨⟨?_,h.δ,h.positive,?_,hs⟩,rfl⟩
  · exact (scale_unit he e (q.U,q.K)).trans h.unit
  intro v
  have hv : e.ℓ (v : State) = 0 := by
    have hv' : ε⁻¹ * e.ℓ (v : State) = 0 := v.property
    exact (mul_eq_zero.mp hv').resolve_left (inv_ne_zero he)
  rw [scale_project e he]
  exact h.lower ⟨v,hv⟩

theorem scale_X (e : Eigen) (ε : ℝ) (q : CartesianJet) :
    pressureX (e.scaled ε).ℓ q = ε⁻¹ * pressureX e.ℓ q := rfl

theorem scale_Y (e : Eigen) (ε : ℝ) (q : CartesianJet) (j : Axis) :
    pressureY (e.scaled ε).ℓ q j = ε⁻¹ * pressureY e.ℓ q j := rfl

theorem scale_tilt (e : Eigen) (he : ε ≠ 0) (q : CartesianJet) :
    tilt (e.scaled ε).ℓ q = tilt e.ℓ q := by
  funext j
  rw [tilt,scale_Y,scale_X,← mul_neg,mul_div_mul_left _ _ (inv_ne_zero he)]
  rfl

theorem scale_input (e : Eigen) (he : ε ≠ 0) (q : CartesianJet) :
    input (e.scaled ε).ℓ q = input e.ℓ q :=
  Prod.ext rfl (e.scale_tilt he q)

theorem scale_data (e : Eigen) (he : ε ≠ 0) (q : CartesianJet) :
    atJet (e.scaled ε) q = {(atJet e q) with J := ε * (atJet e q).J} := by
  simp only [atJet,scale_X,scale_tilt _ he,scale_input _ he,mul_inv,inv_inv]
  have h : (ε⁻¹ * pressureX e.ℓ q) • (e.scaled ε).vector (input e.ℓ q) =
      pressureX e.ℓ q • e.vector (input e.ℓ q) := by
    change (ε⁻¹ * pressureX e.ℓ q) • (ε • e.vector (input e.ℓ q)) = _
    rw [smul_smul,mul_right_comm,inv_mul_cancel₀ he,one_mul]
  rw [h]

theorem scale_shift (e : Eigen) (he : ε ≠ 0) (q : CartesianJet) :
    shift (e.scaled ε) q = shift e q := by
  rw [shift,e.scale_data he]
  let k := atJet e q
  change ε * k.J * (-(ε⁻¹ * e.ℓ (e.frame k).G)) = k.J * (-e.ℓ (e.frame k).G)
  rw [← mul_neg,mul_right_comm ε k.J,← mul_assoc ε, mul_inv_cancel₀ he,one_mul,mul_comm]

end Eigen

namespace Selection
variable (s : Selection i a d)

/-- Scaling preserves the admissible state and slope radius, as well
as the lower bound for the projected normal operator. -/
def scaled (he : ε ≠ 0) : Selection i a (ε*d) where
  e := s.e.scaled ε
  branch := s.branch.scale he
  r := s.r
  radius := s.radius
  δ := s.δ
  positive := s.positive
  domain w hw := ⟨(s.domain w hw).1,(s.domain w hw).2.scale he⟩
  flat v hv := by
    refine ⟨(s.flat v hv).1,?_⟩
    change ε • s.e.vector (v,0) = _
    rw [(s.flat v hv).2,Terminal.normalized_scale]
  lower q hq hs := by
    obtain ⟨g,hg⟩ := s.lower {q with J := 0} hq (by
      change |0 * _| ≤ _
      rw [zero_mul,abs_zero]
      exact (half_pos s.positive).le)
    obtain ⟨g',hg'⟩ := Eigen.scale_lower he q g (by rw [hg]; exact hs)
    exact ⟨g',hg'.trans hg⟩

theorem scaled_accepted (he : 0 < ε) {q : CartesianJet} (h : q ∈ s.accepted) :
    q ∈ (s.scaled he.ne').accepted := by
  obtain ⟨hp,hs⟩ := (admissible_iff s.radius).mp h.1
  refine ⟨(admissible_iff s.radius).mpr ?_,?_⟩
  · change 0 < pressureX (s.e.scaled ε).ℓ q ∧ dist (input (s.e.scaled ε).ℓ q) (a,0) < s.r
    rw [s.e.scale_X,s.e.scale_input he.ne']
    exact ⟨mul_pos (inv_pos.mpr he) hp,hs⟩
  · change |shift (s.e.scaled ε) q| < s.δ/2
    rw [s.e.scale_shift he.ne']
    exact h.2

theorem move (ha : dist u a < s.r/2) (h : s.e.Magnetosonic i u d) :
    ∃ t : Selection i u d, t.e = s.e ∧ t.δ = s.δ ∧ t.r = s.r/2 := by
  have hb : dist (u,(0:Slopes)) (a,0) < s.r/2 := by
    simpa only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] using ha
  have inc (w : Args) (hw : dist w (u,0) < s.r/2) : dist w (a,0) < s.r :=
    (dist_triangle _ _ _).trans_lt ((add_lt_add hw hb).trans_eq (add_halves _))
  exact ⟨⟨s.e,h,s.r/2,half_pos s.radius,s.δ,s.positive,fun w hw => s.domain w (inc w hw),
    fun v hv => s.flat v ((dist_triangle _ _ _).trans_lt ((add_lt_add hv ha).trans_eq (add_halves _))),
    fun q hq => s.lower q (inc _ hq)⟩,rfl,rfl,rfl⟩

/-- The reference state u need not be the rest state a. Both
tolerances are fixed before ε. The spatial jet is compared in the
units J/ε. The pressure chart itself uses the signed row with
denominator εd and thus has spacing comparable to J. -/
theorem uniform_patch :
    ∃ χ ζ : ℝ, 0 < χ ∧ 0 < ζ ∧
      ∀ {u : State} {ε : ℝ}, dist u a < χ → 0 < ε →
      ∃ t : Selection i u (ε*d), t.e = s.e.scaled ε ∧ t.δ = s.δ ∧ t.r = s.r/2 ∧
      ∀ {J : ℝ} {v : Field} {p : Point}, 0 < J →
        dist (weighted (J/ε) (jetAt v p)) s.axisJet < ζ →
        ContDiffAt ℝ 2 v p → (∀ᶠ q in 𝓝 p, SolvesAt v q) → ∀ c : ℝ,
        ∃ Φ : Scalar, Chart.WithGap ⟨v,Φ,t.e⟩ c p t.δ ∧
          J/2 < D db Φ (forward v t.e.ℓ c p) ∧ D db Φ (forward v t.e.ℓ c p) < 2*J := by
  obtain ⟨ζ,hζ,hz⟩ := s.tolerance
  obtain ⟨χ,hχ,hb⟩ := Metric.eventually_nhds_iff.mp
    ((eventually_mem_set.mpr (Metric.ball_mem_nhds a (half_pos s.radius))).and s.branch.nearby)
  refine ⟨χ,ζ,hχ,hζ,?_⟩
  intro u ε hu he
  obtain ⟨hr,hd⟩ := hb hu
  obtain ⟨t,ht,hδ,hR⟩ := s.move (Metric.mem_ball.mp hr) hd
  refine ⟨t.scaled he.ne',by change t.e.scaled ε = _; rw [ht],hδ,hR,?_⟩
  intro J v p hJ hp hv hs c
  obtain ⟨ha,hl,hh⟩ := hz (div_pos hJ he) hp
  have hm := s.scaled_accepted he ha
  obtain ⟨Φ,hΦ⟩ := (s.scaled he.ne').section_exists c hv hs hm
  have h₀ := hm.1.1
  have hx : J * pressureX (s.scaled he.ne').e.ℓ (jetAt v p) =
      J/ε * pressureX s.e.ℓ (jetAt v p) := by
    change J * pressureX (s.e.scaled ε).ℓ (jetAt v p) = _
    rw [s.e.scale_X]
    ring
  rw [← hx] at hl hh
  have hJ' : D db Φ (forward v (s.scaled he.ne').e.ℓ c p) =
      (pressureX (s.scaled he.ne').e.ℓ (jetAt v p))⁻¹ :=
    hΦ.spacing (hv.differentiableAt (by decide)) h₀.ne'
  have ht' : (t.scaled he.ne').e = (s.scaled he.ne').e := congrArg (fun e => e.scaled ε) ht
  have hδ' : (t.scaled he.ne').δ = (s.scaled he.ne').δ := hδ
  rw [ht',hδ']
  refine ⟨Φ,hΦ,?_⟩
  rw [hJ',← one_div,lt_div_iff₀ h₀,div_lt_iff₀ h₀]
  constructor <;> linarith only [hl,hh]

end Selection
end MHDFourCusp.MHD.PressureRows
end
