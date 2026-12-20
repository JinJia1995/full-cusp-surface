import SpectralLaw
import EntryTransfer
import PlaneCell

/-!
# A compact set of admissible physical jets

The argument of the polarization depends only on the state and the
ratios of the transverse and longitudinal label derivatives. We keep the
longitudinal derivative positive and these arguments inside the projection
of the open coefficient region. Varying the state at fixed slopes then
recovers smoothness of the physical matrix from the symbol identity.
-/
namespace Cusp.Entry
open Set Filter Frame Normal SimpleWave StripNorm
open scoped ContDiff Topology
noncomputable section

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def jetUK (b : Symbols ι E) (p : E × E × (ι → E)) : E × (ι → ℝ) :=
  (p.1, fun i => -(b.ℓ (p.2.2 i) / b.ℓ p.2.1))

structure JetDomain (b : Symbols ι E) (A : E → E →L[ℝ] E) (K : Set (Q ι E)) where
  P : Set (E × E × (ι → E))
  compact : IsCompact P
  den : ∀ p ∈ P, 0 < b.ℓ p.2.1
  inside : ∀ p ∈ P, jetUK b p ∈ Symbols.uk '' interior K
  hA : ∀ p ∈ P, ContDiffAt ℝ ∞ A p.1
  hD : ∀ p ∈ P, ∀ i, ContDiffAt ℝ ∞ (b.D i) p.1

variable [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ E]
  {b : Symbols ι E} {A : E → E →L[ℝ] E} {S : Q ι E → LocalEnergy.Form E}
  {f : ℝ → E} {w : ℝ → ℝ} {x₀ M H : ℝ} {K : Set (Q ι E)}

set_option maxHeartbeats 2200000 in
/-- A single compact set works for all the indicated longitudinal columns.
The radius is chosen before the perturbed jet is specified. -/
theorem JetDomain.exists_near (test : UniformTest b S K M H) (laws : SymbolLaws b S A K)
    (ref : Reference b f w x₀ K) (wave : Datum b A f w x₀) (L : ℝ) :
    ∃ (dom : JetDomain b A K) (η : ℝ), 0 < η ∧
      ∀ u : ℝ, |u| ≤ ref.r → ∀ d : E, ‖d‖ ≤ L → 1 ≤ b.ℓ d →
      ∀ p : E × E × (ι → E), ‖p - (f (ref.ξ u),d,0)‖ ≤ η → p ∈ dom.P := by
  let Ω := {p : E × E × (ι → E) | 0 < b.ℓ p.2.1 ∧ jetUK b p ∈ Symbols.uk '' interior K}
  have hopen : IsOpen Ω := by
    apply isOpen_iff_mem_nhds.mpr
    rintro p ⟨den,q,hq,he⟩
    have hd : ContinuousAt (fun z : E × E × (ι → E) => b.ℓ z.2.1) p :=
      b.ℓ.continuous.continuousAt.comp continuousAt_snd.fst
    have hj : ContinuousAt (jetUK b) p := by
      refine continuousAt_fst.prodMk (continuousAt_pi.mpr ?_)
      intro i
      have hi : ContinuousAt (fun z : E × E × (ι → E) => b.ℓ (z.2.2 i)) p :=
        b.ℓ.continuous.continuousAt.comp
          ((continuous_apply i).continuousAt.comp continuousAt_snd.snd)
      exact (hi.div hd den.ne').neg
    have hv := vary_arguments hq
    rw [he] at hv
    filter_upwards [continuousAt_const.eventually_lt hd den,hj.eventually hv] with z hz hz'
    exact ⟨hz,_,hz',rfl⟩
  let D := Metric.closedBall (0 : E) L ∩ {d : E | 1 ≤ b.ℓ d}
  have compactD : IsCompact D :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const b.ℓ.continuous)
  let F : ℝ × E → E × E × (ι → E) := fun z => (f (ref.ξ z.1),z.2,0)
  have hF : Continuous F := (wave.smooth.continuous.comp
    (ref.smooth.continuous.comp continuous_fst)).prodMk (continuous_snd.prodMk continuous_const)
  let Z := F '' (Icc (-ref.r) ref.r ×ˢ D)
  have compactZ : IsCompact Z := (isCompact_Icc.prod compactD).image hF
  have subset : Z ⊆ Ω := by
    rintro _ ⟨⟨u,d⟩,⟨hu,_,hd⟩,rfl⟩
    have inside : |u| < 2*ref.r :=
      (abs_le.mpr hu).trans_lt (by linarith only [ref.width])
    have time : |Plane.T w x₀ - Plane.T w x₀| < 2*ref.r := by
      rw [sub_self,abs_zero]
      exact mul_pos (by norm_num) ref.width
    refine ⟨zero_lt_one.trans_le hd,_,(ref.fits _ _ time inside).1,?_⟩
    refine Prod.ext rfl ?_
    funext i
    simp [Symbols.uk,profileAt,jetUK,F]
  obtain ⟨η,hη,hsub⟩ := compactZ.exists_cthickening_subset_open hopen subset
  let P := Metric.cthickening η Z
  have regular (p : E × E × (ι → E)) (hp : p ∈ P) :
      ContDiffAt ℝ ∞ A p.1 ∧ ∀ i, ContDiffAt ℝ ∞ (b.D i) p.1 := by
    obtain ⟨q,hq,he⟩ := (hsub hp).2
    have state : q.1 = p.1 := congrArg Prod.fst he
    rw [← state]
    have reg := test.regular q (interior_subset hq)
    refine ⟨?_,reg.D⟩
    let Y : E → E × (ι → ℝ) := fun z => (z,q.2.1.2)
    have hY : ContDiffAt ℝ ∞ Y q.1 := contDiffAt_id.prodMk contDiffAt_const
    have smooth : ContDiffAt ℝ ∞ (fun z => b.M (Y z) +
        b.Λ (Y z) • ContinuousLinearMap.id ℝ E + ∑ i, q.2.1.2 i • b.D i z) q.1 :=
      ((reg.M.comp q.1 hY).add ((reg.Λ.comp q.1 hY).smul contDiffAt_const)).add
        (ContDiffAt.sum fun i _ => contDiffAt_const.smul (reg.D i))
    apply smooth.congr_of_eventuallyEq
    have hy : Tendsto Y (𝓝 q.1) (𝓝 (Symbols.uk q)) := hY.continuousAt
    filter_upwards [hy.eventually (vary_arguments hq)] with z hz
    exact laws.matrix _ hz
  let dom : JetDomain b A K := ⟨P,compactZ.cthickening,fun _ hp => (hsub hp).1,
    fun _ hp => (hsub hp).2,fun p hp => (regular p hp).1,fun p hp => (regular p hp).2⟩
  refine ⟨dom,η,hη,?_⟩
  intro u hu d hd bound p hp
  have hz : (f (ref.ξ u),d,(0 : ι → E)) ∈ Z := by
    refine ⟨(u,d),⟨abs_le.mp hu,?_,bound⟩,rfl⟩
    simpa only [Metric.mem_closedBall,dist_zero_right] using hd
  exact Metric.mem_cthickening_of_dist_le p _ η Z hz (by rwa [dist_eq_norm])

end
end Cusp.Entry
