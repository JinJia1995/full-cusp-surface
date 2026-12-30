import MHDFourCusp.RecoveryProductDensity
import RawSpatial

/-!
# Coefficients of the principal rows

A single constant bounds the differentiated pressure coefficients
on a compact set of regular states. The same argument works after
replacing J by 1. This last replacement permits a spatial derivative
of the factor J to be estimated separately.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Set Filter Topology
open PressureRows (Chart Eigen HasD)
open scoped ContDiff

def unitOp (e : Eigen) := operator e ∘ StripNorm.Frozen.unitSpacing

variable {q : Chart} {e : Eigen} {N : ℕ} {m U T P C : ℝ} {x : Point}
  {K : Set Q} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Y : Point → F} {f : Q → F}

theorem unitOp_smooth {z : Q} (hz : (symbols e).RegularAt z) :
    ContDiffAt ℝ ∞ (unitOp e) z :=
  (op_smooth (StripNorm.Frozen.unitSpacing_regular hz)).comp z
    (StripNorm.Frozen.unitSpacing_smooth z)

theorem spacing_identity (e : Eigen) (z : Q) (ξ : Grad Q)
    (ha : ξ normalIndex = 0) (hg : ∀ k, (ξ k).2.1 = 0) :
    fine (operator e z ξ) = z.2.1.1 • fine (unitOp e z ξ) :=
  StripNorm.Frozen.raw_spacing ((symbols e).coeff z) none normalIndex sideIndex ξ ha hg

theorem spacing_derivative (h : Smooth q x) (i : Index) (ξ : Grad Q)
    (ha : ξ normalIndex = 0) (hg : ∀ k, (ξ k).2.1 = 0) :
    fine (step i (operator q.e ∘ state q) x ξ) =
      step i q.J x • fine (unitOp q.e (state q x) ξ) +
        q.J x • fine (step i (unitOp q.e ∘ state q) x ξ) := by
  let v : Point := Cartesian.e i
  let L := (ContinuousLinearMap.apply ℝ Rows ξ)
  have hs := (op_smooth h.regular).comp x h.packed
  have hu := (unitOp_smooth h.regular).comp x h.packed
  have ht := ((HasD.eval (hs.differentiableAt (by simp)) v).linear L).linear fine
  have hw := ((HasD.eval (hu.differentiableAt (by simp)) v).linear L).linear fine
  have hj := HasD.eval (h.valid.J_D v).diff v
  exact (ht.congr (Eventually.of_forall fun y =>
    spacing_identity q.e (state q y) ξ ha hg)).unique (hj.smul hw)

theorem Tame.mono (h : Tame N m T C Y x) (ht : 0 ≤ T) (hc : C ≤ P) :
    Tame N m T P Y x := fun α hα =>
  ⟨fun ha => ((h α hα).sup ha).trans hc,fun ha => ((h α hα).high ha).trans
    (mul_le_mul_of_nonneg_right hc ht)⟩

theorem Tame.first (h : Tame N m T C Y x) (hn : 1 ≤ N) (i : Index) : ‖step i Y x‖ ≤ C := by
  have hh := (h [i] hn).sup (by simp;omega)
  rw [low_singleton,Real.rpow_zero,one_mul] at hh
  exact hh

theorem Tame.value (h : Tame N m T C Y x) : ‖Y x‖ ≤ C := by
  have he : low [] = 0 := by norm_num [low,degree,Weights.degree]
  have hh := (h [] (Nat.zero_le _)).sup (by simp)
  rw [he,Real.rpow_zero,one_mul] at hh
  exact hh

/-- This factor is used only inside the estimates before restoring √J. -/
def scale (q : Chart) (N : ℕ) (m : ℝ) (x : Point) :=
  size q N m x / Real.sqrt (q.J x)

theorem scale_nonneg (q : Chart) (N : ℕ) (m : ℝ) (x : Point) : 0 ≤ scale q N m x :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

structure Coefficients (q : Chart) (N : ℕ) (m P : ℝ) (x : Point) : Prop where
  pos : 0 ≤ P
  op : Tame N m (scale q N m x) P (operator q.e ∘ state q) x
  rhs : Tame N m (scale q N m x) P (forcing q.e ∘ state q) x
  dop : Tame N m (scale q N m x) P (fderiv ℝ (operator q.e) ∘ state q) x
  drhs : Tame N m (scale q N m x) P (fderiv ℝ (forcing q.e) ∘ state q) x
  unit : Tame N m (scale q N m x) P (unitOp q.e ∘ state q) x

def Uniform (e : Eigen) (K : Set Q) (N : ℕ) (U P : ℝ) : Prop :=
  ∀ {q : Chart} {x : Point} {m : ℝ}, q.e = e → state q x ∈ K → Data q N m U x →
    Coefficients q N m P x

theorem Composition.at_point (h : Composition N N K U C f) (hk : state q x ∈ K)
    (d : Data q N m U x) (hc : C ≤ P) : Tame N m (scale q N m x) P (f ∘ state q) x := by
  have ht := scale_nonneg q N m x
  exact Tame.mono (fun α ha =>
    h d.pos d.small ht d.smooth.packed hk d.tame α ha ha) ht hc

theorem uniform (N : ℕ) (hK : IsCompact K) (hU : 1 ≤ U)
    (hr : ∀ z ∈ K, (symbols e).RegularAt z) :
    ∃ P : ℝ, 0 ≤ P ∧ Uniform e K N U P := by
  have hU' := zero_le_one.trans hU
  obtain ⟨a,ha,A⟩ := composition N N hK hU' (fun z hz => op_smooth (hr z hz))
  obtain ⟨b,hb,B⟩ := composition N N hK hU' (fun z hz => forcing_smooth (hr z hz))
  obtain ⟨c,hc,C⟩ := composition N N hK hU' (fun z hz =>
    (op_smooth (hr z hz)).fderiv_right (m := ∞) (by simp))
  obtain ⟨d,hd,D⟩ := composition N N hK hU' (fun z hz =>
    (forcing_smooth (hr z hz)).fderiv_right (m := ∞) (by simp))
  obtain ⟨p,hp,H⟩ := composition N N hK hU' (fun z hz => unitOp_smooth (hr z hz))
  refine ⟨a+b+c+d+p,by positivity,?_⟩
  intro q x m he hk h
  subst e
  exact ⟨by positivity,A.at_point hk h (by linarith),B.at_point hk h (by linarith),
    C.at_point hk h (by linarith),D.at_point hk h (by linarith),H.at_point hk h (by linarith)⟩

end MHDFourCusp.MHD.PressureWord.Recovery.Product
end
