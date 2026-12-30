import MHDFourCusp.LowerMatrixScale
import MHDFourCusp.ScaleSelection

/-!
# Changing the pressure unit in the normal matrix estimate

The row is divided by ε and the polarization is multiplied by ε.
A uniform bound on the row itself would lose a power of ε. The
polarization appears twice in the cancellation, so the same cross
term bound works before and after this change. The speed shift is
read from the residual variables V/ε and W/ε.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.LowerMatrix
open Cusp Filter Topology Set
open PressureRows (Chart Eigen)
open PressureEnergy (Fields partialD Graph line along_line CoefficientBounds)
open PressureEnergy.Solution (graph)
open LocalEnergy (Form sliceDeriv)
open scoped ContDiff

variable {q : Chart} {x : Point} {cut : ℝ → ℝ} {ν L : ℝ}


variable {K : Set Q} {e : Eigen} {ε G M H D S : ℝ}

def normalized (ε : ℝ) (z : Q) : Q := (z.1,z.2.1,ε⁻¹ • z.2.2)

theorem normalized_smooth (ε : ℝ) : ContDiff ℝ ∞ (normalized ε) :=
  contDiff_fst.prodMk (contDiff_snd.fst.prodMk (contDiff_const.smul contDiff_snd.snd))

theorem Separation.scale (hs : Separation e K G) (he : ε ≠ 0) :
    Separation (e.scaled ε) K G := by
  refine ⟨hs.nonneg,fun z hz B L hb hk v => ?_⟩
  let u := ((symbols e).coeff z).R
  change B (ε • u) (ε • u) = 0 at hk
  simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul] at hk
  have h₀ : B u u = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hk).resolve_left he)).resolve_left he
  exact hs.cross z hz B L hb h₀ v

theorem shift (e : Eigen) (ε : ℝ) (z : Q) :
    ((symbols (e.scaled ε)).coeff z).σ = ((symbols e).coeff (normalized ε z)).σ := by
  let a := e.M (Normal.Symbols.uk z)
  change -(ε⁻¹ * e.ℓ (a z.2.2.1 + ∑ i, transverse i z.1 (z.2.2.2 i))) =
    -e.ℓ (a (ε⁻¹ • z.2.2.1) + ∑ i, transverse i z.1 (ε⁻¹ • z.2.2.2 i))
  simp only [map_smul,← Finset.smul_sum,← smul_add,smul_eq_mul]

theorem fields_eq (he : q.e = e.scaled ε) (cut : ℝ → ℝ) (ν : ℝ) :
    (graph q cut ν).fields = fields e (normalized ε ∘ state q) cut ν := by
  have h₁ : (graph q cut ν).fields = fields q.e (state q) cut ν := rfl
  rw [h₁,he]
  unfold fields
  congr 1
  exact funext (fun v => shift e ε (state q v))

/-- D controls the normalized derivatives. This is where the scale of
the residual state enters the coefficient estimate. -/
theorem UniformFirst.scale (f : UniformFirst e K D S L) (he : q.e = e.scaled ε)
    (h : Smooth q x) (hk : normalized ε (state q x) ∈ K)
    (hd : ∀ j, ‖gradient (normalized ε ∘ state q) x j‖ ≤ D)
    (hy : ∀ i, |partialD (.y i) q.J x| ≤ S * Real.sqrt (q.J x)) :
    CoefficientBounds (graph q cut ν).fields x L := by
  rw [fields_eq he]
  exact f.bound (v := normalized ε ∘ state q)
    (((normalized_smooth ε).contDiffAt.comp x h.packed).differentiableAt (by simp)) hk hd hy

private theorem row_zero (he : q.e = e.scaled ε) (hε : ε ≠ 0)
    (v : State) (hv : q.e.ℓ v = 0) : e.ℓ v = 0 := by
  rw [he] at hv
  change ε⁻¹ * e.ℓ v = 0 at hv
  exact (mul_eq_zero.mp hv).resolve_left (inv_ne_zero hε)

theorem raw_scaled (h : Smooth q x) (hu : q.J x ≤ 1)
    (he : q.e = e.scaled ε) (hε : ε ≠ 0)
    (g : StripNorm.UniformTest (symbols e) Top.form K M H) (hk : state q x ∈ K)
    (N : ℕ) (α : Word) :
    q.J x * ‖Top.Z q α x‖^2 ≤ StripNorm.columnCost M * Hierarchy.raw q N α x := by
  obtain ⟨δ,hδ,hh⟩ := g.estimates
  obtain ⟨ha,hb⟩ := hh _ hk h.valid.positive.le hu
  let w := jet α (state q) x
  have hr : e.ℓ (e.vector (q.args x)) = 1 := by
    rw [← e.scale_unit hε,← he]
    exact h.valid.eigen.unit.self_of_nhds
  have hc := StripNorm.column_compare N α.length w (jet α q.Φ x)
    ha hδ hb h.valid.positive hu hr (row_zero he hε _ h.valid.base.residual)
    (row_zero he hε _ (h.gauge_V α)) (fun i => row_zero he hε _ (h.gauge_W α i))
  have hz : Top.Z q α x = ((symbols e).coeff (state q x)).Z (StripNorm.column w) := by
    change ((symbols q.e).coeff (state q x)).Z (StripNorm.column w) = _
    rw [he]
    rfl
  rw [hz]
  refine le_trans ?_ hc.forward
  unfold StripNorm.columnDensity
  refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) h.valid.positive.le).trans
    (le_add_of_nonneg_left (StripNorm.base_nonneg _ _))
  split <;> exact Equivalence.sq_nonnegative _

end MHDFourCusp.MHD.PressureWord.LowerMatrix
end
