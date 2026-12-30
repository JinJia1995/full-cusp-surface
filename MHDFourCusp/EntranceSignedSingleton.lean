import MHDFourCusp.EntranceForcing
import MHDFourCusp.TiltedTimeRawActual

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart D Axis dy)
open Divergence (dt)
open scoped ContDiff

theorem entrance_fine_time_value (q : Chart) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point) (w : Q) :
    fine (entrancePressureOperator q t d₀ g x (Pi.single none w)) =
      actualTimeFine q.e (state q (affineClock t d₀ g x)) (g x)
        (fun i => t x * D (dy i) g x) w := by
  have hspace : spatialMask (Pi.single none w) = 0 := by
    funext j
    by_cases hj : j = none
    · simp [spatialMask, hj]
    · simp [spatialMask, Pi.single_apply, hj]
  simp only [entrancePressureOperator, ContinuousLinearMap.comp_apply,
    physicalTiltedArrayCLM_apply, ← exactTiltedEval_eq, exactTiltedEval, hspace,
    map_zero, zero_add, timeMask, sideMask, Pi.single_eq_same, actualTimeFine] <;> rfl

/-- Evaluating the coefficient derivative holds the input word fixed.
The spacing derivative is that of the same actual pulled-back solution. -/
theorem entrance_fine_time_signed
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (w : Q) (n : ℕ)
    (hP : DifferentiableAt ℝ (entrancePressureOperator q t d₀ g) x)
    (hg : g x ≠ 0)
    (hJ : DifferentiableAt ℝ (fun y => (state q (affineClock t d₀ g y)).2.1.1) x)
    (hC : DifferentiableAt ℝ (fun y => actualTimeSlope q.e
      (state q (affineClock t d₀ g y)) (g y) (fun i => t y * D (dy i) g y) w) x)
    (hB : DifferentiableAt ℝ (fun y => actualTimeFine q.e
      (atSpacing (state q (affineClock t d₀ g y)) 0) (g y)
      (fun i => t y * D (dy i) g y) w) x) :
    let p := affineClock t d₀ g x
    let a := fun i : Axis => t x * D (dy i) g x
    let jdot := step none (fun y => (state q (affineClock t d₀ g y)).2.1.1) x
    let c := (symbols q.e).coeff (state q p)
    let rest := (state q p).2.1.1 • step none (fun y => actualTimeSlope q.e
      (state q (affineClock t d₀ g y)) (g y) (fun i => t y * D (dy i) g y) w) x +
      step none (fun y => actualTimeFine q.e (atSpacing (state q (affineClock t d₀ g y)) 0)
        (g y) (fun i => t y * D (dy i) g y) w) x
    g x • (- (n : ℝ) • fine (step none (entrancePressureOperator q t d₀ g) x
        (Pi.single none w))) =
      (-(n : ℝ) * jdot) • fineTuple (explicitJTimeFine c (clockInput a (StripNorm.column w))) +
      (-(n : ℝ) * g x) • rest := by
  let z := fun y => state q (affineClock t d₀ g y)
  let a := fun y (i : Axis) => t y * D (dy i) g y
  let P := entrancePressureOperator q t d₀ g
  let u := (Pi.single none w : Grad Q)
  let v := Cartesian.e (none : Index)
  let L := fun r : ℝ => x + r • v
  have hL : HasDerivAt L v 0 := by
    simpa only [L, one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have hL0 : L 0 = x := by simp [L]
  have along {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : Point → E) (hf : DifferentiableAt ℝ f x) :
      HasDerivAt (f ∘ L) (step none f x) 0 := by
    have hd : HasFDerivAt f (fderiv ℝ f x) (L 0) := by
      simpa only [hL0] using hf.hasFDerivAt
    exact hd.comp_hasDerivAt 0 hL
  have hr := actual_time_fine_line_split q.e (z ∘ L) (g ∘ L) (a ∘ L) w
    (along _ hJ) (along _ hC) (along _ hB)
  let ev := fine.comp (ContinuousLinearMap.apply ℝ Rows u)
  have he := ev.hasFDerivAt.comp_hasDerivAt 0 (along P hP)
  have hh := he.congr_of_eventuallyEq (Filter.Eventually.of_forall
    fun r => (entrance_fine_time_value q t d₀ g (L r) w).symm)
  have hEq := hh.unique hr
  simp only [Function.comp_apply, hL0] at hEq
  dsimp only
  change g x • (- (n : ℝ) • ev (step none P x)) = _
  rw [hEq, add_assoc]
  exact scaled_signed_actual_time q.e (z x) (g x) hg (a x) w _ n _
  
/-- The two remainder derivatives are smooth on the same physical
branch. Replacing the spacing slot by zero or one here is an algebraic
coefficient evaluation, not a claim about a chart with zero spacing. -/
theorem entrance_time_remainder_smooth
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (w : Q)
    (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (hq : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hg : ContDiffAt ℝ ∞ g x) (hn : g x ≠ 0)
    (ha : ∀ i : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy i) g y) x) :
    let z := state q ∘ affineClock t d₀ g
    let a := fun y (i : Axis) => t y * D (dy i) g y
    ContDiffAt ℝ ∞ (fun y => actualTimeSlope q.e (z y) (g y) (a y) w) x ∧
    ContDiffAt ℝ ∞ (fun y => actualTimeFine q.e (atSpacing (z y) 0) (g y) (a y) w) x := by
  let z := state q ∘ affineClock t d₀ g
  let a := fun y (i : Axis) => t y * D (dy i) g y
  have hz (J : ℝ) : ContDiffAt ℝ ∞ (fun y => atSpacing (z y) J) x := by
    exact hq.fst.prodMk ((contDiffAt_const.prodMk hq.snd.fst.snd).prodMk hq.snd.snd)
  have hf (J : ℝ) : ContDiffAt ℝ ∞
      (fun y => actualTimeFine q.e (atSpacing (z y) J) (g y) (a y) w) x := by
    have hr : (symbols q.e).RegularAt (atSpacing (z x) J) :=
      ⟨h.regular.R, h.regular.Λ, h.regular.M, h.regular.D⟩
    have ho := (op_smooth hr).comp x (hz J)
    have h₁ := ho.clm_apply (contDiffAt_const (c := (Pi.single none w : Grad Q)))
    have h₂ (i : Axis) :=
      (ha i).smul (ho.clm_apply (contDiffAt_const (c := (Pi.single (sideIndex i) w : Grad Q))))
    exact fine.contDiff.contDiffAt.comp x ((hg.inv hn).smul
      (h₁.sub (ContDiffAt.sum fun i _ => h₂ i)))
  change ContDiffAt ℝ ∞ _ x ∧ _
  refine ⟨?_, hf 0⟩
  have he : (fun y => actualTimeSlope q.e (z y) (g y) (a y) w) =
      fun y => actualTimeFine q.e (atSpacing (z y) 1) (g y) (a y) w -
        actualTimeFine q.e (atSpacing (z y) 0) (g y) (a y) w :=
    funext fun y => (actual_time_fine_explicitJ q.e (z y) (g y) (a y) w).symm
  rw [he]
  exact (hf 1).sub (hf 0)

/-- The signed row on the same word and the same affine clock as the
actual divergence balance and formula (4). The rest keeps the full
derivatives of the remaining time coefficients. -/
theorem entrance_fine_word_signed
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (ht : t dt = 1)
    (hInv : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧
      g (PressureRows.clockChange t dt g y) = g y)
    (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (hq : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hg : ContDiffAt ℝ ∞ g x)
    (ha : ∀ i : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy i) g y) x) :
    let F := affineClock t d₀ g
    let z := state q ∘ F
    let a := fun y (i : Axis) => t y * D (dy i) g y
    let H := Top.entranceWordColumn q t d₀ g α (F x)
    let w := jet α z x
    let rest := q.J (F x) • step none
      (fun y => actualTimeSlope q.e (z y) (g y) (a y) w) x +
      step none (fun y => actualTimeFine q.e (atSpacing (z y) 0) (g y) (a y) w) x
    g x • (-(α.count none : ℝ) • fine (step none
      (entrancePressureOperator q t d₀ g) x (Pi.single none w))) =
      (-(α.count none : ℝ) * D dt (q.J ∘ F) x) •
        fineTuple (explicitJTimeFine (Top.c q (F x)) (clockInput (a x) H)) +
      (-(α.count none : ℝ) * g x) • rest := by
  let w := jet α (state q ∘ affineClock t d₀ g) x
  have hn := hInv.self_of_nhds.1
  have hp := entrance_pressure_operator_smooth q t d₀ g x h hq hg hn ha
  obtain ⟨hC,hB⟩ := entrance_time_remainder_smooth q t d₀ g x w h hq hg hn ha
  have hJ : DifferentiableAt ℝ (fun y => (state q (affineClock t d₀ g y)).2.1.1) x :=
    hq.snd.fst.fst.differentiableAt (by simp)
  have hs := entrance_fine_time_signed q t d₀ g x w (α.count none)
    (hp.differentiableAt (by simp)) hn hJ
    (hC.differentiableAt (by simp)) (hB.differentiableAt (by simp))
  dsimp only at hs ⊢
  rw [Top.entranceWordColumn_at q t d₀ g α x ht hInv]
  exact hs

/-- The explicit spacing term belongs to the two fine images of the
actual row, not to the rough term with a prefactor J. -/
theorem extracted_rows_images (c : TimeCoeff) (r : Rows) :
    let e := extract r
    let F := pieces (fine r)
    c.M (e.v + ∑ i, c.C i (e.compat i)) + c.J • (∑ i, c.C i (c.ehat e i)) =
      Coupling.imageZ c F + Coupling.roughZ c e ∧
    ∀ i, c.J • c.ehat e i + c.M (e.compat i) - e.k i • c.R =
      Coupling.imageB c F i + Coupling.roughB c e i := by
  dsimp only
  constructor
  · rfl
  · intro i
    unfold Coupling.imageB Coupling.roughB
    change _ + _ - _ = (_ - _) + _
    abel

end MHDFourCusp.MHD.PressureWord.Recovery.Product
