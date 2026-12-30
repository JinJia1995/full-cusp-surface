import MHDFourCusp.LowerMatrixKernel

/-!
# A uniform bound for the cross term

The section of the pencil is taken on the kernel of the fixed
pressure row. We use the upstream compact gap on the same state and
the same graph slope at zero spacing. The restriction of the pencil
to that section is unchanged. No bound on Jσ is needed here.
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

variable {K W : Set Q} {e : Eigen} {G : ℝ}

structure Separation (e : Eigen) (K : Set Q) (G : ℝ) : Prop where
  nonneg : 0 ≤ G
  cross : ∀ w ∈ K, ∀ (B : Form State) (L : ℝ), ‖B‖ ≤ L →
    let a := (symbols e).coeff w
    B a.R a.R = 0 → ∀ z, |B z z| ≤ G * L * ‖a.M z‖ * ‖z‖

section
variable {a : Column.Coeff (Fin 2) State} {B : Form State} {δ U : ℝ}

private theorem radius (hr : ‖a.R‖ ≤ U) (z : State) :
    ‖a.ℓ z • a.R‖ ≤ ‖a.ℓ‖ * U * ‖z‖ := by
  rw [norm_smul,mul_right_comm]
  exact mul_le_mul (a.ℓ.le_opNorm z) hr (norm_nonneg _) (by positivity)

private theorem split (hr : ‖a.R‖ ≤ U) (hδ : 0 < δ)
    (hu : a.ℓ a.R = 1) (he : a.M a.R = 0)
    (hl : ∀ v : LinearMap.ker a.ℓ.toLinearMap, δ * ‖v‖ ≤ ‖a.P (a.M v)‖)
    (hb : ‖B‖ ≤ L) (hk : B a.R a.R = 0) (z : State) :
    |B z z| ≤ (1 + ‖a.ℓ‖ * U)^2 / δ * L * ‖a.M z‖ * ‖z‖ := by
  let d := ‖a.ℓ‖ * U
  have hv : a.P z ∈ LinearMap.ker a.ℓ.toLinearMap := Inverse.project_mem hu z
  have h₁ := hl ⟨a.P z,hv⟩
  change δ * ‖a.P z‖ ≤ ‖a.P (a.M (z - a.ℓ z • a.R))‖ at h₁
  rw [map_sub,map_smul,he,smul_zero,sub_zero] at h₁
  have h₂ : ‖a.P z‖ ≤ (1+d) / δ * ‖a.M z‖ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hδ,mul_comm]
    refine h₁.trans ((norm_sub_le _ _).trans ?_)
    rw [add_mul,one_mul]
    exact add_le_add le_rfl (radius hr _)
  have h₃ : B z z = B (a.P z) z + B (a.ℓ z • a.R) (a.P z) := by
    change B z z = B (z - a.ℓ z • a.R) z + B (a.ℓ z • a.R) (z - a.ℓ z • a.R)
    simp only [map_sub,map_smul,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply,smul_eq_mul,hk]
    ring
  rw [h₃]
  refine (abs_add_le _ _).trans ((add_le_add
    (StripNorm.lower_form_abs hb h₂ le_rfl)
    (StripNorm.lower_form_abs hb (radius hr z) h₂)).trans_eq ?_)
  unfold d
  ring

end

theorem separation (s : NormalRows.Region (symbols e) K W) :
    ∃ G, Separation e K G := by
  let b := symbols e
  have hr (z) (hz : z ∈ K) := s.smooth z (s.inside hz)
  obtain ⟨δ,hδ,hgap⟩ := b.compact_gap_full s.compact hr s.simple
  have hc : ContinuousOn (fun z => (b.coeff z).R) K :=
    fun z hz => (hr z hz).smooth.R.continuousAt.continuousWithinAt
  obtain ⟨U,hU⟩ := s.compact.exists_bound_of_continuousOn hc
  refine ⟨(1 + ‖b.ℓ‖ * U)^2 / δ,div_nonneg (sq_nonneg _) hδ.le,
    fun w hw B L hb hk z => ?_⟩
  let w₀ : Q := (w.1,(0,w.2.1.2),w.2.2)
  have hz : (b.coeff w₀).J = 0 := rfl
  obtain ⟨g,hg⟩ := hgap w₀ ⟨w,hw,rfl⟩ (by rw [hz,zero_mul,abs_zero]; exact (half_pos hδ).le)
  obtain ⟨A,ha⟩ := s.simple w hw
  have hR : (b.coeff w).M (b.coeff w).R = 0 := by
    change ((symbols e).M (Normal.Symbols.uk w)).toLinearMap ((symbols e).R (Normal.Symbols.uk w)) = 0
    rw [← LinearMap.mem_ker,ha.kernel]
    exact Submodule.subset_span (Set.mem_singleton _)
  exact split (hU w hw) hδ g.unit hR (hg ▸ g.lower) hb hk z

theorem quadratic (h : Smooth q x) (hs : Separation q.e K G) (hk : state q x ∈ K)
    (hb : CoefficientBounds (graph q cut ν).fields x L) (z : State) :
    |partialD .a (graph q cut ν).fields.B x z z| ≤ G * L * ‖(Top.c q x).M z‖ * ‖z‖ :=
  hs.cross _ hk _ _ hb.Ba (kernel h .a) z

end MHDFourCusp.MHD.PressureWord.LowerMatrix
end
