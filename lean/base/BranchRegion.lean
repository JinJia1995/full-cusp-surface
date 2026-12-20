import BranchSystem

/-!
# A compact region for the graph equations

The state and the slope determine the normal matrix. Pull back the
neighborhood of the simple characteristic by these two projections,
then choose a closed ball around the central plane state. The physical
symmetrizer also symmetrizes the shifted normal matrix on this ball.
-/
namespace Cusp.Branch
open Set Filter Frame Normal
open scoped ContDiff Topology
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin n → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}

/-- Forget continuity when testing the kernel of the normal matrix. -/
def bilinear (S : LocalEnergy.Form E) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w => S v w)
    (fun v w z => by dsimp only; rw [map_add,ContinuousLinearMap.add_apply])
    (fun a v w => by dsimp only; rw [map_smul,ContinuousLinearMap.smul_apply])
    (fun v w z => map_add _ _ _)
    (fun a v w => map_smul _ _ _)

theorem Symmetric.shifted_adjoint (sys : Symmetric A D B Ω) (p : E × (Fin n → ℝ))
    (hu : p.1 ∈ Ω) (c : ℝ) (v w : E) :
    B p.1 ((pencil A D p - c • ContinuousLinearMap.id ℝ E) v) w =
      B p.1 v ((pencil A D p - c • ContinuousLinearMap.id ℝ E) w) := by
  have transverse (i : Fin n) := sys.adjD i p.1 hu
  simp only [pencil,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,map_sub,map_sum,map_smul,
    sys.adjA p.1 hu,transverse]

theorem Symmetric.problem [FiniteDimensional ℝ E] (sys : Symmetric A D B Ω)
    (prof : Profile A f w x₀ Ω) (hd : 2 ≤ n+1) (b : Normal.Symbols (Fin n) E)
    (dir : b.D = D) (datum : SimpleWave.Datum b A f w x₀)
    (matrix : ∀ p, b.M p = pencil A D p - b.Λ p • ContinuousLinearMap.id ℝ E)
    (near : ∀ᶠ p in 𝓝 (f x₀,(0 : Fin n → ℝ)),
      ContDiffAt ℝ ∞ b.R p ∧ ContDiffAt ℝ ∞ b.Λ p ∧ b.ℓ (b.R p) = 1 ∧
      LinearMap.ker (b.M p).toLinearMap = Submodule.span ℝ ({b.R p} : Set E)) :
    ∃ K W : Set (Frame.Q (Fin n) E),
      Nonempty (Cartesian.Problem b (fun z => B z.1) A K W f w x₀ Ω) := by
  let q : Q (Fin n) E := (f x₀,(0,0),0,0)
  have projection : Continuous (Symbols.uk : Q (Fin n) E → E × (Fin n → ℝ)) :=
    continuous_fst.prodMk continuous_snd.fst.snd
  have state : ∀ᶠ z in 𝓝 q, z.1 ∈ Ω :=
    (continuous_fst.tendsto q).eventually (sys.domain.mem_nhds (prof.range x₀))
  have good := state.and ((projection.tendsto q).eventually near)
  obtain ⟨W,valid,opened,center⟩ := mem_nhds_iff.mp good
  obtain ⟨r,hr,within⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (opened.mem_nhds center)
  let K := Metric.closedBall q r
  have inside (z : Q (Fin n) E) (hz : z ∈ K) : z.1 ∈ Ω := (valid (within hz)).1
  have adj (z : Q (Fin n) E) (hz : z ∈ K) (v w : E) :
      B z.1 (b.M (Symbols.uk z) v) w = B z.1 v (b.M (Symbols.uk z) w) := by
    rw [matrix]
    exact sys.shifted_adjoint (Symbols.uk z) (inside z hz) _ v w
  have region : NormalRows.Region b K W := by
    refine ⟨isCompact_closedBall q r,opened,within,?_,?_⟩
    · intro z hz
      obtain ⟨hu,hR,hΛ,_⟩ := valid hz
      refine ⟨hR,hΛ,?_,?_⟩
      · rw [show b.M = _ from funext matrix]
        exact (sys.pencil_smooth (Symbols.uk z) hu).sub (hΛ.smul contDiffAt_const)
      · rw [dir]
        exact fun i => sys.transverse i z.1 hu
    · intro z hz
      obtain ⟨hu,_,_,normalized,kernel⟩ := valid (within hz)
      exact ⟨bilinear (B z.1),normalized,sys.symmetry z.1 hu,sys.positive z.1 hu,adj z hz,kernel⟩
  have laws : StripNorm.SymbolLaws b (fun z => B z.1) A K := by
    constructor
    · intro z _ p
      rw [matrix,pencil,dir,sub_add_cancel,sub_add_cancel]
    · intro z hz i v w
      have hu := inside z (interior_subset hz)
      rw [dir]
      exact (sys.adjD i z.1 hu v w).symm.trans (sys.symmetry z.1 hu _ _)
  refine ⟨K,W,⟨{
    wave := datum
    tail := prof.tail
    stationary := prof.stationary
    laws := laws
    hs := fun z hz => (sys.metric z.1 (inside z hz)).comp z contDiffAt_fst
    pos := fun z hz => sys.positive z.1 (inside z hz)
    symm := fun z hz => sys.symmetry z.1 (inside z hz)
    hd := hd
    p := region
    hv := convex_closedBall q r
    hadj := adj
    room := mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds q hr)
    ho := sys.domain
    proj := image_subset_iff.mpr (fun z hz => inside z hz)
    inside := prof.inside
    B₀ := B
    hB₀ := sys.metric
    pos₀ := sys.positive
    sym₀ := sys.symmetry
    hA := sys.longitudinal
    hD := by rw [dir]; exact sys.transverse
    adjA := sys.adjA
    adjD := by rw [dir]; exact sys.adjD
  }⟩⟩

end
end Cusp.Branch
