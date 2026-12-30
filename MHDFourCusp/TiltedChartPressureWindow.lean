import MHDFourCusp.PressureChart
import MHDFourCusp.TiltedPressureInitialWindow

/-! The true pressure chart supplies the initial spatial interval and
the normal derivative bound. Local chart coordinates give a germ of
the label identity even at the endpoints. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureRows.Chart
open Set Filter
open Divergence (Point)
open scoped Topology ContDiff

def restartRayAt (z : Point) (a : ℝ) : Point := z+(a-label z) • db

private theorem restartRayAt_label (z : Point) (a : ℝ) : label (restartRayAt z a) = a := by
  unfold restartRayAt
  rw [map_add,map_smul,label_b,smul_eq_mul,mul_one,add_sub_cancel]

private theorem section_deriv (z : Point) (a : ℝ) :
    HasDerivAt (restartRayAt z) db a := by
  simpa only [one_smul,restartRayAt] using
    (((hasDerivAt_id' a).sub_const (label z)).smul_const db).const_add z

private theorem restartRayAt_restartRayAt (z : Point) (a b : ℝ) :
    restartRayAt (restartRayAt z a) b = restartRayAt z b := by
  change (restartRayAt z a)+(b-label (restartRayAt z a)) • db =
    z+(b-label z) • db
  rw [restartRayAt_label]
  change (z+(a-label z) • db)+(b-a) • db = z+(b-label z) • db
  rw [add_assoc,← add_smul]
  congr 2
  ring

theorem pressure_window_of_chart (q : Chart) (z : Point) (l r c δ M : ℝ)
    (hlr : l < r) (hM : 0 < M)
    (hv : ∀ a ∈ Icc l r, q.Valid (restartRayAt z a))
    (hJ : ∀ a ∈ Icc l r, q.J (restartRayAt z a) ≤ M)
    (hlevel : ∀ a ∈ Icc l r, q.e.ℓ (q.U (restartRayAt z a)) = a+c) :
    let X := q.Φ ∘ restartRayAt z
    let P := fun x => q.e.ℓ (q.u (restartRayAt z x))
    X l < X r ∧ P (X l) ≤ (l+c+δ)-δ ∧ (r+c-δ)+δ ≤ P (X r) ∧
      (∀ x ∈ Icc (X l) (X r), 1/M ≤ deriv P x) ∧
      (∀ x ∈ Icc (X l) (X r), ∃ a ∈ Icc l r,
        X a = x ∧ q.graph (restartRayAt z a) = restartRayAt z x) := by
  let X := q.Φ ∘ restartRayAt z
  let P := fun x => q.e.ℓ (q.u (restartRayAt z x))
  have th (a : ℝ) : q.graph (restartRayAt z a) = restartRayAt z (X a) := by
    change restartRayAt (restartRayAt z a) (X a) = _
    exact restartRayAt_restartRayAt z a _
  have hX (a : ℝ) (ha : a ∈ Icc l r) :
      HasDerivAt X (q.J (restartRayAt z a)) a :=
    ((hv a ha).graph.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt a
      (section_deriv z a)
  have hP (a : ℝ) (ha : a ∈ Icc l r) : DifferentiableAt ℝ P (X a) := by
    have h := (hv a ha).solution.differentiableAt (by simp)
    rw [th] at h
    exact q.e.ℓ.differentiableAt.comp _ (h.comp _ (section_deriv z _).differentiableAt)
  have htr (a : ℝ) (ha : a ∈ Icc l r) :
      (fun b => P (X b)) =ᶠ[𝓝 a] fun b => b+c := by
    obtain ⟨c',hc'⟩ := (hv a ha).coordinate
    have hc : c'=c := by
      have ht := hc'.self_of_nhds
      rw [restartRayAt_label,hlevel a ha] at ht
      linarith only [ht]
    have hm := (section_deriv z a).continuousAt.tendsto.eventually hc'
    filter_upwards [hm] with b hb
    change q.e.ℓ (q.u (q.graph (restartRayAt z b))) = label (restartRayAt z b)+c' at hb
    rw [th,restartRayAt_label,hc] at hb
    exact hb
  obtain ⟨hL,hlv,hrv,hs⟩ := TiltedPressureBracket.initial_window X P l r c M hlr hM
    (fun a ha => ⟨(hX a ha).differentiableAt, by rw [(hX a ha).deriv]; exact (hv a ha).positive,
      by rw [(hX a ha).deriv]; exact hJ a ha⟩) hP htr
  change X l < X r ∧ P (X l) ≤ (l+c+δ)-δ ∧ (r+c-δ)+δ ≤ P (X r) ∧ _
  refine ⟨hL,by rw [hlv]; linarith only [],by rw [hrv]; linarith only [],hs,?_⟩
  intro x hx
  have hc : ContinuousOn X (Icc l r) :=
    fun a ha => (hX a ha).continuousAt.continuousWithinAt
  obtain ⟨a,ha,heq⟩ := intermediate_value_Icc hlr.le hc hx
  exact ⟨a,ha,heq,(th a).trans (congrArg (restartRayAt z) heq)⟩

end MHDFourCusp.MHD.PressureRows.Chart
#print axioms MHDFourCusp.MHD.PressureRows.Chart.pressure_window_of_chart
