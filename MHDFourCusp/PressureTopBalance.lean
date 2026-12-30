import MHDFourCusp.PressureTop

/-!
# Exact signed balance of the highest pressure derivatives

Only the original strip and the word are inputs. The terms on the
right consist of the explicit time count, the frozen linear part
and metric variation, the mixed pairing, the fine remainder and
the terms carrying a factor of J. The transverse integrals cancel.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord
open Cusp Filter Topology
open PressureRows (Chart)
open PressureEnergy (Dir Flux Box partialD diagonal totalDiv spaceDiv)
open scoped ContDiff

namespace Top

def sharp (q : Chart) (α : Word) (x : Point) :=
  2 * (α.count none : ℝ) * (-dJ q x .t) * A q x (Z q α x) (Z q α x)

def localZ (q : Chart) (α : Word) (x : Point) :=
  Coupling.localZ (c q x) (field q α x) ((base q).change x) (frozen q α x)

def bracket (q : Chart) (x : Point) :=
  Corrected.bracket (c q x) (fun j => ((base q).change x j).V) (dR q x) (dJ q x)

def localB (q : Chart) (α : Word) (x : Point) :=
  Coupling.localB (c q x) (field q α x) (bracket q x) (frozen q α x)

def defect (q : Chart) (α : Word) (x : Point) :=
  ColumnFlux.defect ((base q).curve (field q α) x) ((base q).S x)

def coefficient (q : Chart) (α : Word) (x : Point) :=
  Coupling.test (A q x) (c q x) (field q α x) (localZ q α x) (localB q α x) +
  (defect q α x (Z q α x) + ∑ i, defect q α x (B q α i x))

def mixed (q : Chart) (α : Word) (x : Point) :=
  Coupling.mixed (A q x) (c q x) (field q α x) (α.count none : ℝ) (dJ q x .t)

def fineWork (q : Chart) (α : Word) (x : Point) :=
  let F := pieces (fine (remainder q α x))
  Coupling.test (A q x) (c q x) (field q α x)
    (Coupling.imageZ (c q x) F) (Coupling.imageB (c q x) F)

def roughWork (q : Chart) (α : Word) (x : Point) :=
  Coupling.test (A q x) (c q x) (field q α x)
    (Coupling.roughZ (c q x) (source q α x)) (Coupling.roughB (c q x) (source q α x))

def remaining (q : Chart) (α : Word) (x : Point) :=
  mixed q α x + fineWork q α x + roughWork q α x

def work (q : Chart) (α : Word) (x : Point) := coefficient q α x + remaining q α x

end Top

open Top
variable {q : Chart} {x : Point} {α : Word} {b : Box} {cut : ℝ → ℝ}

namespace Smooth
variable (h : Smooth q x)
include h

theorem diagonal_eq (α : Word) (j : Dir) :
    diagonal (current q α) j x =
      deriv (ColumnFlux.totalFlux ((base q).curve (field q α) x) ((base q).S x) j) 0 := by
  rw [← Top.along]
  exact (PressureEnergy.partial_eq ((h.regular_current α j).differentiableAt le_rfl) j).symm

theorem sharp_cont (α : Word) : ContinuousAt (sharp q α) x := by
  have hz := h.frame.Z (h.regular_column α)
  have hd := PressureEnergy.Graph.FrameC1.partial0 .t h.frame.J
  exact (continuousAt_const.mul hd.continuousAt.neg).mul
    ((h.frame.A.clm_apply hz).clm_apply hz).continuousAt

theorem top_balance (hn : 2 ≤ α.length) :
    totalDiv (current q α) x = sharp q α x + work q α x := by
  have hj := (h.tested hn 1).identity
  simp only [TopTest.Jet.rate, TopTest.Jet.z2, TopTest.Jet.rest,
    show (h.tested hn 1).χ = 1 from rfl, one_pow, one_mul,
    show (h.tested hn 1).geoRate = 0 from rfl, add_zero] at hj
  have hs : diagonal (current q α) .t x =
      sharp q α x + coefficient q α x + (remaining q α x - spaceDiv (current q α) x) := by
    simp only [spaceDiv, h.diagonal_eq]
    exact hj
  rw [totalDiv, hs, Top.work]
  ring


/-- The coefficient terms involve only the value and first derivatives
of the pressure chart. Neither the mixed pairing nor the commutators
are put in this coefficient. -/
theorem coefficient_bound (hn : 2 ≤ α.length) {CB CD : ℝ} (hc : 0 < CB)
    (hl : Coupling.square (A q x) (localZ q α x) (localB q α x) ≤
      CB^2 * normSq q α x)
    (hd : ∀ v, |defect q α x v| ≤ CD * A q x v v) :
    |coefficient q α x| ≤ (2*CB+CD) * normSq q α x := by
  let j := h.tested hn 1
  have ht := Coupling.test_bound j.A j.frame.symm j.pos j.c j.u j.lz j.lb hc hl
  have hp := Coupling.defect_bound j.A _ hd (j.c.Z j.u) (Corrected.B j.c j.u)
  rw [Top.coefficient, add_mul]
  exact (abs_add_le _ _).trans (add_le_add ht hp)

theorem norm_cont (α : Word) : ContinuousAt (normSq q α) x := by
  have hz := h.frame.Z (h.regular_column α)
  have hb := h.B_regular α
  have ha := h.frame.A
  exact (((ha.clm_apply hz).clm_apply hz).add
    (ContDiffAt.sum (s := Finset.univ) (f := fun i y => A q y (B q α i y) (B q α i y))
      fun i _ => (ha.clm_apply (hb i)).clm_apply (hb i))).continuousAt

theorem norm_nonneg (α : Word) : 0 ≤ normSq q α x :=
  add_nonneg (ConeSpeed.metric_nonneg h.valid.ambient _)
    (Finset.sum_nonneg fun _ _ => ConeSpeed.metric_nonneg h.valid.ambient _)

theorem density_nonneg (α : Word) : 0 ≤ current q α .t x := by
  rw [density]
  exact mul_nonneg h.valid.positive.le (h.norm_nonneg α)

end Smooth

namespace Strip
variable (h : Strip b q cut)
include h

theorem top_periodic (α : Word) (i : Fin 2) :
    Function.Periodic (current q α (.y i)) (b.shift i) := by
  intro z
  have hf := h.slab.periodic_frame i z
  have hu := h.slab.periodic_U i z
  have hw := h.periodic α i z
  simp only [Top.current, Top.matrix, Top.A, Top.Z, Top.B, Top.c,
    PressureEnergy.Graph.Z, PressureEnergy.Graph.c, base, PressureEnergy.Solution.graph,
    hu, hf, hw]

theorem top_current (α : Word) : b.RegularFlux (current q α) where
  smooth t ht z hz := (h.smooth t ht z hz).regular_current α
  periodic := h.top_periodic α

theorem sharp_joint (α : Word) : b.Joint (sharp q α) :=
  PressureEnergy.Box.Joint.of_at fun t ht z hz => (h.smooth t ht z hz).sharp_cont α

theorem norm_joint (α : Word) : b.Joint (normSq q α) :=
  PressureEnergy.Box.Joint.of_at fun t ht z hz => (h.smooth t ht z hz).norm_cont α

theorem source_joint (hn : 2 ≤ α.length) : b.Joint (work q α) := by
  have he := (h.top_current α).total.sub (h.sharp_joint α)
  apply ContinuousOn.congr he
  rintro ⟨t,z⟩ ⟨ht,hz⟩
  change work q α _ = totalDiv (current q α) _ - sharp q α _
  rw [(h.smooth t ht z hz).top_balance hn]
  ring

/-- Signed top-order balance on a pressure strip. There is no extra
term at the paired transverse faces. -/
theorem top_integrated (hn : 2 ≤ α.length) :
    b.mass (current q α .t) b.stop =
      b.mass (current q α .t) b.start + b.volume (sharp q α) +
        b.volume (work q α) + b.edge (current q α) := by
  have h₀ := (h.top_current α).signed (h.sharp_joint α)
    (g := fun x => sharp q α x + work q α x + sharp q α x)
    (fun t ht z hz => congrArg (· + _) ((h.smooth t ht z hz).top_balance hn))
  rw [((h.sharp_joint α).add (h.source_joint hn)).volume_add (h.sharp_joint α),
    (h.sharp_joint α).volume_add (h.source_joint hn)] at h₀
  linarith only [h₀]

end Strip

end MHDFourCusp.MHD.PressureWord
end
