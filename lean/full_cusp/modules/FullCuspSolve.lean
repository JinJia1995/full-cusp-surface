import FullCuspWindow
import FullCuspProjection
import FullCuspFar
import TerminalNative3

/-!
# First singular slices for the entire family, starting with physical data

One use of the previously verified three-dimensional theorem suffices
for all centers and slopes. All constants which enter the smallness
test precede the quantifier over the original weak perturbation.
-/
namespace Cusp.FullClock
open Cartesian Set Strip StripNorm FullCurrent MeasureTheory Filter SimpleWave
open scoped RealInnerProductSpace ContDiff Topology Real
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}

abbrev V (E : Type) := FullShear.Aug.State E W
abbrev JA (A : E → E →L[ℝ] E) (D : Fin 2 → E → E →L[ℝ] E) (b : ℝ) :=
  FullShear.Aug.longitudinal A D dCoeff kCoeff (P b)
abbrev JD (D : Fin 2 → E → E →L[ℝ] E) :=
  FullShear.Aug.transverse D dCoeff kCoeff
abbrev JΩ (D : Fin 2 → E → E →L[ℝ] E) (B : E → LocalEnergy.Form E) (Ω : Set E) :=
  FullShear.Aug.domain D B Ω dCoeff kCoeff
abbrev Init (E : Type) := FullShear.Aug.Jets 2 E

def liftedData (J : Init E) (χ : ℝ → ℝ) (d : Plane → ℝ) : Init (V E) :=
  FullShear.Aug.pairJets J (jets χ d)

def u (F : Space 2 → V E) (d : Plane → ℝ) :=
  (FullShear.Aug.physical ∘ F) ∘ toTilt d

def cap (S : ℝ) (d : Plane → ℝ) (y : Plane) := S*(1+d y)

def size (N : ℕ) (r R : ℝ) (J : Init E) := FullShear.Aug.size N per r R J

/-- Evidence from the original first-time theorem. Retaining the augmented
solution makes the same field available for the graph estimates. -/
structure Native (A : E → E →L[ℝ] E) (D : Fin 2 → E → E →L[ℝ] E)
    (b : ℝ) (f : ℝ → E) (J : Init E) (χ : ℝ → ℝ) (d : Plane → ℝ)
    {r : ℝ} (hr : 0 < r) (H : Set (V E)) (S : ℝ) (F : Space 2 → V E) : Prop where
  positive : 0 < S
  periodic : ∀ i, Function.Periodic F (per i • e (some i.succ))
  trace : ∀ᵐ z ∂volume, F (spatial 2 z) = FullShear.Aug.lift (f (z 0)) + liftedData J χ d [] z
  states : ∀ x, time 2 x ∈ Ico 0 S → F x ∈ H
  continuous : ∀ x, time 2 x ∈ Ico 0 S → ContinuousWithinAt F {y | 0 ≤ time 2 y} x
  interior : ∀ x, time 2 x ∈ Ioo 0 S → ContDiffAt ℝ 1 F x ∧ equation (JA A D b) (JD D) F x
  right : RightRegular (JA A D b) (JD D) S F
  atlas : TerminalCuspAtlas hr per per_pos F S

/-- The projected data have a signed cube-root trace at the first contacts
of this clock. The original physical PDE is satisfied throughout the
open subgraph. -/
structure Slice (A : E → E →L[ℝ] E) (D : Fin 2 → E → E →L[ℝ] E)
    (f : ℝ → E) (J : Init E) (d : Plane → ℝ) {r : ℝ} (hr : 0 < r)
    (K : Set E) (S : ℝ) (F : Space 2 → V E) : Prop where
  forward : ∀ x, 0 < lapse d x
  periodic : ∀ i, Function.Periodic (u F d) (per i • e (some i.succ))
  trace : ∀ᵐ z ∂volume, u F d (spatial 2 z) = f (z 0) + J [] z
  states : ∀ x, time 2 x ∈ Ico 0 (cap S d (transverse x)) → u F d x ∈ K
  continuous : ContinuousOn (u F d) {x | time 2 x ∈ Ico 0 (cap S d (transverse x))}
  interior : ∀ x, time 2 x ∈ Ioo 0 (cap S d (transverse x)) →
    ContDiffAt ℝ 1 (u F d) x ∧ equation A D (u F d) x
  atlas : TerminalCuspAtlas hr per per_pos (FullShear.Aug.physical ∘ F) S

variable {b center radius L Tcap r S : ℝ} {hr : 0 < r}
    {H : Set (V E)} {J : Init E} {F : Space 2 → V E}
    {N : ℕ} {χ : ℝ → ℝ} {d : Plane → ℝ}

omit [FiniteDimensional ℝ E] in
theorem Native.physical_data (n : Native A D b f J χ d hr H S F) :
    ∀ᵐ z ∂volume, FullShear.Aug.physical (F (spatial 2 z)) = f (z 0) + J [] z := by
  filter_upwards [n.trace] with z hz
  simp [hz,liftedData,FullShear.Aug.pairJets]

omit [FiniteDimensional ℝ E] in
theorem Native.tail (n : Native A D b f J χ d hr H S F)
    (hf : Continuous f) (orig : WeakPerturbation N per center radius J) :
    ∀ x, time 2 x = 0 → |center| + radius < |longitudinal 2 x| →
      FullShear.Aug.physical (F x) = f (longitudinal 2 x) := by
  apply tail_trace hf n.right n.positive
  filter_upwards [n.physical_data,orig.outside] with z init out hz
  have h : radius ≤ |z 0-center| := by
    linarith [abs_sub_abs_le_abs_sub (z 0) center, le_abs_self (|z 0|-|center|)]
  rw [init,out h,add_zero]

theorem Native.project (n : Native A D b f J χ d hr H S F)
    (hc : ContDiff ℝ ∞ χ) (hd : ContDiff ℝ ∞ d) (pos : ∀ x, 0 < lapse d x)
    (perd : ∀ i, Function.Periodic d (per i • (Pi.single i 1 : Plane)))
    (safe : H ⊆ JΩ D B Ω)
    (core : ∀ x : Space 2, |longitudinal 2 x| ≤ L → time 2 x ∈ Icc 0 Tcap →
      ∀ j, χ (longitudinal 2 x - time 2 x * speed b j) = 1)
    (hS : S ≤ Tcap)
    (far : ∀ x, time 2 x ∈ Ico 0 S → L < |longitudinal 2 x| →
      ∃ a, (FullShear.Aug.physical ∘ F) =ᶠ[𝓝[{z | time 2 z ∈ Ico 0 S}] x] fun _ => a) :
    Slice A D f J d hr (FullShear.Aug.physical '' H) S F := by
  have mem (x) (h : time 2 x ∈ Ico 0 (cap S d (transverse x))) :
      time 2 (toTilt d x) ∈ Ico 0 S :=
    (time_tilt_mem (pos x)).mpr (by rw [mul_comm];exact h)
  have df (x) (hx : time 2 x ∈ Ioo 0 S) :
      ContDiffAt ℝ 1 (FullShear.Aug.physical ∘ F) x :=
    FullShear.Aug.physical.contDiff.contDiffAt.comp x (n.interior x hx).1
  have sol (x) (hx : time 2 x ∈ Ioo 0 S) :
      tiltedEquation d A D (FullShear.Aug.physical ∘ F) x := by
    by_cases inside : |longitudinal 2 x| ≤ L
    · exact FullShear.Aug.clock_equation n.positive hc hd n.trace n.continuous n.interior
        hx (safe (n.states x (Ioo_subset_Ico_self hx))) (core x inside
          ⟨hx.1.le,hx.2.le.trans hS⟩)
    obtain ⟨a,he⟩ := far x (Ioo_subset_Ico_self hx) (not_le.mp inside)
    have he' : (FullShear.Aug.physical ∘ F) =ᶠ[𝓝 x] fun _ => a :=
      (nhdsWithin_eq_nhds.mpr ((time 2).continuous.continuousAt.preimage_mem_nhds
        (Ico_mem_nhds hx.1 hx.2))) ▸ he
    unfold tiltedEquation tiltedResidual
    simp only [he'.fderiv_eq, fderiv_const, Pi.zero_apply, ContinuousLinearMap.zero_apply,
      map_zero,smul_zero,Finset.sum_const_zero,sub_zero,add_zero]
  refine ⟨pos,?_,?_,?_,?_,?_,(FullShear.Aug.clock_projection n.positive hc hd n.trace
    n.continuous n.interior n.atlas).2⟩
  · intro i
    apply push_periodic (perd i)
    intro x
    simp only [Function.comp_apply,n.periodic i x]
  · filter_upwards [n.physical_data] with z hz
    change FullShear.Aug.physical (F (toTilt d (spatial 2 z))) = _
    rw [tilt_initial d (show time 2 (spatial 2 z) = 0 by rfl)]
    exact hz
  · intro x hx
    exact ⟨_,n.states _ (mem x hx),rfl⟩
  · intro x hx
    apply FullShear.Aug.physical.continuous.continuousAt.comp_continuousWithinAt
    exact (n.right.contDiff.continuousOn _ (mem x hx)).comp
      (tilt_contDiffAt hd.contDiffAt (pos x).ne').continuousAt.continuousWithinAt
      (fun y hy => mem y hy)
  · intro x hx
    have htx : time 2 (toTilt d x) ∈ Ioo 0 S := by
      rw [time_tilt (pos x).ne']
      exact ⟨div_pos hx.1 (pos x), (div_lt_iff₀ (pos x)).mpr hx.2⟩
    refine ⟨(df _ htx).comp x (tilt_contDiffAt (hd.contDiffAt.of_le (by simp)) (pos x).ne'),?_⟩
    exact (push_equation_iff (hd.contDiffAt.of_le (by simp)) (pos x).ne'
      ((df _ htx).differentiableAt le_rfl)).mpr (sol _ htx)

end
end Cusp.FullClock
