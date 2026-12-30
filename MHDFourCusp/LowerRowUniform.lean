import MHDFourCusp.LowerRows
import LowerRange

/-!
# A compact range suffices for the lower source coefficients

Only the first derivatives of the state and the symbols enter the
coefficient bounds. The compact set may contain states with J = 0.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.LowerRows
open Cusp StripNorm LocalOperator
open PressureRows (Chart)
open PressureEnergy (Coeff Col Errors Change Graph Dir)
open PressureEnergy.Solution (graph)
open scoped ContDiff

variable {q : Chart} {e : PressureRows.Eigen} {x : Point} {K : Set Q} {D L : ℝ}

theorem local_operator (h : Smooth q x)
    (hg : FirstRange (symbols q.e) K D L) (hk : state q x ∈ K)
    (hd : ∀ i, ‖gradient (state q) x i‖ ≤ D) :
    LocalOperator.Bounds (Top.c q x) ((Top.base q).change x) L := by
  have hv := hg.bounds _ hk
  have hs := h.regular.smooth
  refine ⟨hv.normal,hv.speed,hv.slope,hv.polar,hv.shift,hv.transverse,?_,?_,?_⟩
  · exact h.partial_bound hs.M hd hv.dM
  · exact fun j i => h.partial_bound (hs.transverse i) hd (hv.dC i) j
  · exact h.partial_bound hs.V hd hv.dV

theorem metric_change (h : Smooth q x)
    (hs : ContDiffAt ℝ 1 Top.form (state q x))
    (hd : ∀ i, ‖gradient (state q) x i‖ ≤ D) (n : Dir) :
    ‖deriv ((Top.base q).S x n) 0‖ ≤ derivativeNorm Top.form (state q x) * D := by
  have he : deriv ((Top.base q).S x n) 0 =
      fderiv ℝ Top.form (state q x) (gradient (state q) x (index n)) :=
    h.partial_comp (hs.differentiableAt le_rfl) n
  rw [he]
  exact derivativeNorm_bound Top.form _ (hd _)

def Range (e : PressureRows.Eigen) (K : Set Q) (D L : ℝ) : Prop :=
  ∀ {q : Chart} {x : Point}, q.e = e → Smooth q x → state q x ∈ K →
    (∀ i, ‖gradient (state q) x i‖ ≤ D) → Bounds q x L

theorem uniform (hc : IsCompact K) (hr : ∀ z ∈ K, (symbols e).RegularAt z)
    (hs : ∀ z ∈ K, ContDiffAt ℝ 1 Top.form z) (D : ℝ) :
    ∃ L, 1 ≤ L ∧ Range e K D L := by
  obtain ⟨p,hp⟩ := FirstRange.entry hc D (fun z => ((symbols e).coeff z).P)
    (fun z hz => (hr z hz).smooth.proj)
  obtain ⟨s,hσ⟩ := FirstRange.entry hc D (fun z => ((symbols e).coeff z).σ)
    (fun z hz => (hr z hz).smooth.σ)
  obtain ⟨d,hd⟩ := FirstRange.array hc D (fun i z => ((symbols e).coeff z).d i)
    (fun i z hz => (hr z hz).smooth.d i)
  obtain ⟨m,r,hS⟩ := lower_first_bound hc hs D
  let R := r + s * r + ∑ _i : Fin 2, d * r
  obtain ⟨L,hL,hg⟩ := firstRange_exists hc hr D (max (max p d) (max m R))
  obtain ⟨hpd,hmR⟩ := max_le_iff.mp hL
  obtain ⟨hpL,hdL⟩ := max_le_iff.mp hpd
  obtain ⟨hmL,hRL⟩ := max_le_iff.mp hmR
  refine ⟨L,hg.one,?_⟩
  intro q x he h hk hD
  subst e
  have drift (i : Fin 2) : |(Top.c q x).d i| ≤ d := by
    rw [← Real.norm_eq_abs]
    exact (hd i _ hk).1
  refine ⟨local_operator h hg hk hD,hg.one,(hp _ hk).1.trans hpL,
    fun i => (drift i).trans hdL, (hS _ hk).1.trans hmL,?_⟩
  have speed : |(Top.c q x).σ| ≤ s := by
    rw [← Real.norm_eq_abs]
    exact (hσ _ hk).1
  refine (lower_material (c := Top.c q x) (F := LocalEnergy.Form State) (r := r)
    (f := fun n => deriv ((Top.base q).S x n) 0) speed drift ?_).trans hRL
  intro n
  exact (metric_change h (hs _ hk) hD n).trans (hS _ hk).2

end MHDFourCusp.MHD.PressureWord.LowerRows
end
