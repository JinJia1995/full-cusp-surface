import BranchSystem
import BranchResidual
import BranchLinear
import ImplicitBranch
import BranchDatum

/-!
# Construction of the characteristic family from one simple eigenvalue

The unknowns are the eigenvector and the speed. Fix a linear functional
taking the value one on the tangent of the reference wave. The last
equation in the residual fixes the normalization at nearby states and
slopes. Symmetry and simplicity give an invertible partial derivative.
Local uniqueness then identifies the speed on the original plane curve.
-/
namespace Cusp.Branch
open Set Filter
open scoped ContDiff Topology
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {A : E → E →L[ℝ] E} {D : Fin n → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}

set_option maxHeartbeats 1300000 in
theorem Symmetric.solve (sys : Symmetric A D B Ω) (prof : Profile A f w x₀ Ω)
    (ℓ : E →L[ℝ] ℝ) (unit : ℓ (deriv f x₀) = 1) :
    ∃ g : E × (Fin n → ℝ) → E × ℝ,
      g (f x₀,0) = (deriv f x₀,w x₀) ∧
      (∀ᶠ p in 𝓝 (f x₀,(0 : Fin n → ℝ)), ContDiffAt ℝ ∞ g p ∧ ℓ (g p).1 = 1 ∧
        LinearMap.ker (pencil A D p - (g p).2 • ContinuousLinearMap.id ℝ E).toLinearMap =
          Submodule.span ℝ ({(g p).1} : Set E)) ∧
      ∀ᶠ x in 𝓝 x₀, w x = (g (f x,0)).2 := by
  let p₀ := (f x₀,(0 : Fin n → ℝ))
  let z₀ := (deriv f x₀,w x₀)
  let L := pencil A D
  have mem : p₀.1 ∈ Ω := prof.range x₀
  have axis : L p₀ = A (f x₀) := pencil_plane A D _
  have zero : residual L ℓ (p₀,z₀) = 0 := by
    simp only [residual,axis,z₀,prof.wave,unit,sub_self]
    rfl
  have dom : ∀ᶠ p in 𝓝 p₀, p.1 ∈ Ω :=
    (continuous_fst.tendsto p₀).eventually (sys.domain.mem_nhds mem)
  have smooth : ∀ᶠ x in 𝓝 (p₀,z₀), ContDiffAt ℝ ∞ (residual L ℓ) x := by
    filter_upwards [(continuous_fst.tendsto (p₀,z₀)).eventually dom] with x hx
    exact residual_smooth L ℓ x (sys.pencil_smooth x.1 hx)
  have inj (v : E × ℝ) (hv : fderiv ℝ (residual L ℓ) (p₀,z₀) (0,v) = 0) : v = 0 := by
    rw [residual_deriv L ℓ (p₀,z₀) (sys.pencil_smooth _ mem) v] at hv
    change (L p₀ v.1 - w x₀ • v.1 - v.2 • deriv f x₀, ℓ v.1) = 0 at hv
    rw [axis] at hv
    exact constrained_injective (B (f x₀)) (A (f x₀)) _ _ ℓ (sys.positive _ mem)
      (sys.adjA _ mem) (prof.wave x₀) prof.simple unit v hv
  obtain ⟨g,center,near,unique⟩ := local_branch (residual L ℓ) p₀ z₀ zero smooth inj
  refine ⟨g,center,?_,selected A ℓ g f w x₀ prof.smooth prof.speed prof.wave unit ?_⟩
  · filter_upwards [near,dom] with p h hp
    obtain ⟨reg,eq,one⟩ := h
    refine ⟨reg,?_,residual_kernel L ℓ (p,g p) (sys.pencil_smooth p hp) eq one⟩
    exact sub_eq_zero.mp (congrArg Prod.snd eq)
  filter_upwards [unique] with z hz
  intro slope eigen value
  apply hz
  have reduce : L z.1 = A z.1.1 := by
    change A z.1.1 - ∑ i, z.1.2 i • D i z.1.1 = A z.1.1
    simp [slope]
  simp only [residual,reduce,eigen,value,sub_self]
  rfl

def symbols (A : E → E →L[ℝ] E) (D : Fin n → E → E →L[ℝ] E)
    (ℓ : E →L[ℝ] ℝ) (g : E × (Fin n → ℝ) → E × ℝ) : Normal.Symbols (Fin n) E where
  R p := (g p).1
  Λ p := (g p).2
  M p := pencil A D p - (g p).2 • ContinuousLinearMap.id ℝ E
  D := D
  ℓ := ℓ

set_option maxHeartbeats 1200000 in
theorem Symmetric.branch (sys : Symmetric A D B Ω) (prof : Profile A f w x₀ Ω) :
    ∃ b : Normal.Symbols (Fin n) E, b.D = D ∧ SimpleWave.Datum b A f w x₀ ∧
      (∀ p, b.M p = pencil A D p - b.Λ p • ContinuousLinearMap.id ℝ E) ∧
      ∀ᶠ p in 𝓝 (f x₀,(0 : Fin n → ℝ)), ContDiffAt ℝ ∞ b.R p ∧ ContDiffAt ℝ ∞ b.Λ p ∧
        b.ℓ (b.R p) = 1 ∧ LinearMap.ker (b.M p).toLinearMap =
          Submodule.span ℝ ({b.R p} : Set E) := by
  obtain ⟨ℓ,unit⟩ := functional prof.tangent
  obtain ⟨g,center,near,sel⟩ := sys.solve prof ℓ unit
  let b := symbols A D ℓ g
  have base : b.R (f x₀,0) = deriv f x₀ := congrArg Prod.fst center
  have diff : DifferentiableAt ℝ b.Λ (f x₀,0) :=
    near.self_of_nhds.1.snd.differentiableAt (by simp)
  refine ⟨b,rfl,datum_plane b A f w x₀ prof.smooth prof.speed prof.wave prof.compression
    unit base diff ?_ sel,fun _ => rfl,?_⟩
  · filter_upwards [near] with p hp
    intro flat
    refine ⟨hp.2.1,fun v hv => ?_⟩
    have mem : v ∈ LinearMap.ker (b.M p).toLinearMap := by
      change (pencil A D p) v - (g p).2 • v = 0
      change A p.1 v = (g p).2 • v at hv
      simp [pencil,flat,hv]
    rw [show LinearMap.ker (b.M p).toLinearMap = Submodule.span ℝ ({b.R p} : Set E)
      from hp.2.2] at mem
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp mem
    exact ⟨r,hr.symm⟩
  filter_upwards [near] with p hp
  exact ⟨hp.1.fst,hp.1.snd,hp.2⟩

end
end Cusp.Branch
