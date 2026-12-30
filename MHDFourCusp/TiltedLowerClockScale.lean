import MHDFourCusp.TiltedInteriorActualEstimate

/-!
# Positive derivatives of a prescribed affine clock

Take g = 1 + ε ψ. The profile may change sign. The reciprocal and the
two tilted weights have an exact expansion with one factor of ε.
We keep the rescaled remainder smooth at ε = 0 and differentiate only
in the spacetime directions. All the constants are selected on a fixed
compact region of entrance-relative coordinates.
-/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2800000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology Set
open PressureRows (Axis dy D HasD)
open Recovery.Product
open scoped ContDiff

def lowerLapse (ψ : Point → ℝ) (ε : ℝ) (x : Point) : ℝ := 1 + ε * ψ x

theorem lowerLapse_derivative (ψ : Point → ℝ) (ε : ℝ) (x v : Point)
    (hψ : DifferentiableAt ℝ ψ x) :
    D v (lowerLapse ψ ε) x = ε * D v ψ x := by
  have h := (HasD.const x v (1:ℝ)).add ((HasD.const x v ε).smul (HasD.eval hψ v))
  change D v (fun y => 1 + ε * ψ y) x = _
  simpa only [zero_smul, zero_mul, zero_add, smul_eq_mul] using h.value

theorem lowerLapse_periodic {ψ : Point → ℝ} {v : Point} (hp : Function.Periodic ψ v)
    (ε : ℝ) : Function.Periodic (lowerLapse ψ ε) v := by
  intro x
  rw [lowerLapse,lowerLapse,hp x]

/-- Smooth profiles evaluated on a compact parameter set. Seven real
coordinates suffice for the height, the two slopes and the sin/cos of
both angles of a centered torus clock. No bound on a derivative is
part of this definition. -/
abbrev ClockParameter := Fin 7 → ℝ

structure ClockProfiles where
  params : Set ClockParameter
  compact : IsCompact params
  inhabited : params.Nonempty
  sample : ClockParameter × Point → ℝ
  regular : ContDiff ℝ ∞ sample

namespace ClockProfiles

def eval (P : ClockProfiles) (a : ClockParameter) (x : Point) := P.sample (a,x)

def Mem (P : ClockProfiles) (ψ : Point → ℝ) := ∃ a ∈ P.params, ψ = P.eval a

theorem some_mem (P : ClockProfiles) : ∃ ψ, P.Mem ψ := by
  obtain ⟨a,ha⟩ := P.inhabited
  exact ⟨P.eval a,a,ha,rfl⟩

def fixed (ψ : Point → ℝ) (hψ : ContDiff ℝ ∞ ψ) : ClockProfiles :=
  ⟨{0},isCompact_singleton,⟨0,rfl⟩,fun z => ψ z.2,hψ.comp contDiff_snd⟩

theorem fixed_mem (ψ : Point → ℝ) (hψ : ContDiff ℝ ∞ ψ) : (fixed ψ hψ).Mem ψ :=
  ⟨0,rfl,rfl⟩

theorem smooth (P : ClockProfiles) (a : ClockParameter) : ContDiff ℝ ∞ (P.eval a) :=
  P.regular.comp (contDiff_const.prodMk contDiff_id)

theorem Mem.smooth {P : ClockProfiles} {ψ : Point → ℝ} (h : P.Mem ψ) :
    ContDiff ℝ ∞ ψ := by
  obtain ⟨a,_,rfl⟩ := h
  exact P.smooth a

/-- A spatial or temporal directional derivative keeps exactly the
same compact set of parameters. -/
def derivative (P : ClockProfiles) (v : Point) : ClockProfiles where
  params := P.params
  compact := P.compact
  inhabited := P.inhabited
  sample z := D v (P.eval z.1) z.2
  regular := by
    have eq : (fun z : ClockParameter × Point => D v (P.eval z.1) z.2) =
        fun z => fderiv ℝ P.sample z (0,v) := by
      funext z
      exact DFunLike.congr_fun (((P.regular.differentiable (by simp) z).hasFDerivAt.comp
        z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)).fderiv) v
    rw [eq]
    exact contDiff_iff_contDiffAt.mpr fun z =>
      (P.regular.contDiffAt.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem Mem.derivative {P : ClockProfiles} {ψ : Point → ℝ} (h : P.Mem ψ) (v : Point) :
    (P.derivative v).Mem (D v ψ) := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨a,ha,rfl⟩

def slope (P : ClockProfiles) (t : Point →L[ℝ] ℝ) (i : Axis) : ClockProfiles :=
  ⟨P.params,P.compact,P.inhabited,fun z => t z.2 * (P.derivative (dy i)).sample z,
    (t.contDiff.comp contDiff_snd).mul (P.derivative (dy i)).regular⟩

theorem Mem.slope {P : ClockProfiles} {ψ : Point → ℝ} (h : P.Mem ψ)
    (t : Point →L[ℝ] ℝ) (i : Axis) :
    (P.slope t i).Mem (fun x => t x * D (dy i) ψ x) := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨a,ha,rfl⟩

theorem bound (P : ClockProfiles) {X : Set Point} (hX : IsCompact X) :
    ∃ C ≥ (0:ℝ), ∀ ψ, P.Mem ψ → ∀ x ∈ X, ‖ψ x‖ ≤ C := by
  obtain ⟨C,hC⟩ := (P.compact.prod hX).exists_bound_of_continuousOn P.regular.continuous.continuousOn
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  rintro ψ ⟨a,ha,rfl⟩ x hx
  exact (hC _ (show (a,x) ∈ P.params ×ˢ X from ⟨ha,hx⟩)).trans (le_max_right _ _)

def direction {I : Type} [Zero I] (i : Index) : I × Point := (0,Cartesian.e i)

/-- Freezing all parameters commutes with every ordered word. -/
theorem frozen {I : Type} [NormedAddCommGroup I] [NormedSpace ℝ I]
    (a : I) (x : Point) (β : Word) (F : I × Point → ℝ) (hF : ContDiffAt ℝ ∞ F (a,x)) :
    jet β (fun y => F (a,y)) x = Chain.mixed direction β F (a,x) := by
  induction β generalizing F with
  | nil => rfl
  | cons i β ih =>
    let L := fun y : Point => (a,y)
    have hL : ContinuousAt L x := continuousAt_const.prodMk continuousAt_id
    have hn : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ F (a,y) :=
      hL.tendsto.eventually (((hF.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually
        (by decide)).mono fun _ h => h.differentiableAt le_rfl)
    have hs : step i (fun y => F (a,y)) =ᶠ[𝓝 x]
        fun y => Chain.directional direction i F (a,y) := by
      filter_upwards [hn] with y hy
      exact DFunLike.congr_fun (hy.hasFDerivAt.comp y
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) a y)).fderiv (Cartesian.e i)
    rw [jet_cons,Chain.mixed_cons,(jet_congr hs β).self_of_nhds]
    exact ih _ ((hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)

theorem jet_bound (P : ClockProfiles) (N : ℕ) {X : Set Point} (hX : IsCompact X) :
    ∃ C ≥ (0:ℝ), ∀ ψ, P.Mem ψ → ∀ x ∈ X, ∀ β : Word, β.length ≤ N → ‖jet β ψ x‖ ≤ C := by
  have hs (β : Word) : Continuous (Chain.mixed direction β P.sample) :=
    continuous_iff_continuousAt.mpr fun _ =>
      (StripNorm.mixed_smooth_at direction β P.regular.contDiffAt).continuousAt
  choose A hA using fun β => (P.compact.prod hX).exists_bound_of_continuousOn (hs β).continuousOn
  let C := ∑ β ∈ StripNorm.words Index N, max 0 (A β)
  refine ⟨C,Finset.sum_nonneg (fun _ _ => le_max_left _ _),?_⟩
  rintro ψ ⟨a,ha,rfl⟩ x hx β hβ
  have price : max 0 (A β) ≤ C :=
    Finset.single_le_sum (fun _ _ => le_max_left _ _) (StripNorm.mem_words.mpr hβ)
  rw [show jet β (P.eval a) x = _ from frozen a x β P.sample P.regular.contDiffAt]
  exact (hA β (a,x) ⟨ha,hx⟩).trans ((le_max_right _ _).trans price)

end ClockProfiles

private def lowerClockRest : ClockBranch → ℝ
  | none => 1
  | some none => 1
  | some (some _) => 0

private def lowerClockRemainder (t : Point →L[ℝ] ℝ) (ψ : Point → ℝ)
    (κ : ClockBranch) (p : ℝ × Point) : ℝ :=
  match κ with
  | none => 0
  | some none => -(ψ p.2 * (lowerLapse ψ p.1 p.2)⁻¹)
  | some (some i) => -((lowerLapse ψ p.1 p.2)⁻¹ * (t p.2 * D (dy i) ψ p.2))

private theorem lower_clock_exact (t : Point →L[ℝ] ℝ) (ψ : Point → ℝ)
    (κ : ClockBranch) (ε : ℝ) (x : Point)
    (hψ : DifferentiableAt ℝ ψ x) (hg : lowerLapse ψ ε x ≠ 0) :
    let g := lowerLapse ψ ε
    let a := fun i => t x * D (dy i) g x
    clockWeight (g x) a κ =
      lowerClockRest κ + ε * lowerClockRemainder t ψ κ (ε,x) := by
  intro g a
  rcases κ with (_|(_|i))
  · simp [clockWeight,lowerClockRest,lowerClockRemainder]
  · have h := mul_inv_cancel₀ hg
    change (lowerLapse ψ ε x)⁻¹ = 1 + ε * (-(ψ x * (lowerLapse ψ ε x)⁻¹))
    unfold lowerLapse at h ⊢
    linarith only [h]
  · change -((g x)⁻¹ * (t x * D (dy i) g x)) =
      0 + ε * (-((g x)⁻¹ * (t x * D (dy i) ψ x)))
    unfold g
    rw [lowerLapse_derivative ψ ε x _ hψ]
    ring

private theorem lower_clock_remainder_smooth (t : Point →L[ℝ] ℝ) (ψ : Point → ℝ)
    (κ : ClockBranch) (p : ℝ × Point) (hψ : ContDiff ℝ ∞ ψ)
    (hg : lowerLapse ψ p.1 p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (lowerClockRemainder t ψ κ) p := by
  have hψ' : ContDiffAt ℝ ∞ (fun z : ℝ × Point => ψ z.2) p :=
    hψ.contDiffAt.comp p contDiffAt_snd
  have hl : ContDiffAt ℝ ∞ (fun z : ℝ × Point => lowerLapse ψ z.1 z.2) p :=
    contDiffAt_const.add (contDiffAt_fst.mul hψ')
  have hi := hl.inv hg
  rcases κ with (_|(_|i))
  · exact contDiffAt_const
  · exact (hψ'.mul hi).neg
  · have hd : ContDiffAt ℝ ∞ (D (dy i) ψ) p.2 :=
      (hψ.contDiffAt.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    exact (hi.mul ((t.contDiff.contDiffAt.comp p contDiffAt_snd).mul
      (hd.comp p contDiffAt_snd))).neg

private theorem lower_positive_clock_jet (t : Point →L[ℝ] ℝ) (ψ : Point → ℝ)
    (κ : ClockBranch) (ε : ℝ) (x : Point) (β : Word) (hp : 0 < β.length)
    (hψ : ContDiff ℝ ∞ ψ) (hg : lowerLapse ψ ε x ≠ 0) :
    let g := lowerLapse ψ ε
    let a := fun y i => t y * D (dy i) g y
    let l := fun y => clockWeight (g y) (a y) κ
    jet β l x = ε * jet β (fun y => lowerClockRemainder t ψ κ (ε,y)) x := by
  intro g a l
  let F := lowerClockRemainder t ψ κ
  let R := fun y => F (ε,y)
  have hF : ContDiffAt ℝ ∞ F (ε,x) := lower_clock_remainder_smooth t ψ κ (ε,x) hψ hg
  have hR : ContDiffAt ℝ ∞ R x :=
    hF.comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hL : ContinuousAt (lowerLapse ψ ε) x :=
    continuousAt_const.add (continuousAt_const.mul hψ.continuous.continuousAt)
  have heq : l =ᶠ[𝓝 x] fun y => lowerClockRest κ + ε * R y := by
    filter_upwards [hL.eventually_ne hg] with y hy
    exact lower_clock_exact t ψ κ ε y (hψ.differentiable (by simp) y) hy
  have h₀ : jet β (fun _ => lowerClockRest κ) x = 0 := by
    cases β with
    | nil => simp at hp
    | cons i γ =>
      have hh : step i (fun _ : Point => lowerClockRest κ) = fun _ => 0 := by
        funext z
        simp [step,Chain.directional]
      rw [jet_cons,hh,jet_zero]
  have h₁ : jet β (fun y => ε * R y) x = ε * jet β R x :=
    jet_linear hR (ε • ContinuousLinearMap.id ℝ ℝ) β
  rw [(jet_congr heq β).self_of_nhds,jet_add contDiffAt_const (contDiffAt_const.mul hR),
    h₀,zero_add,h₁]

theorem lower_clock_scalar_bound (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] {l : Point → ℝ} {x : Point} (hl : ContDiffAt ℝ ∞ l x)
    (β : Word) : ‖jet β (clockScalar (F := E) l) x‖ ≤ ‖jet β l x‖ := by
  let M : ℝ →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ E)
  have hjet : jet β (clockScalar (F := E) l) x = jet β l x • ContinuousLinearMap.id ℝ E :=
    jet_linear (F := E →L[ℝ] E) hl M β
  rw [hjet]
  exact (ContinuousLinearMap.opNorm_smul_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le)

/-- On any compact entrance box the clock derivatives are O(ε) in
every fixed finite order and for either sign of ψ. The bound excludes
the constant word, whose reciprocal-lapse factor tends to one. -/
theorem entrance_positive_clock_family (t : Point →L[ℝ] ℝ) (P : ClockProfiles)
    (N : ℕ) {K : Set Point} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ, P.Mem ψ →
      ∀ (ε : ℝ), 0 ≤ ε → ε ≤ 1 → ∀ x ∈ K, -(1/2 : ℝ) ≤ ε * ψ x →
      let g := lowerLapse ψ ε
      let a := fun y (i : Axis) => t y * D (dy i) g y
      ∀ (κ : ClockBranch) (β : Word), 0 < β.length → β.length ≤ N →
      ‖jet β (clockScalar (F := Grad Q →L[ℝ] Rows)
        (fun y => clockWeight (g y) (a y) κ)) x‖ ≤ ε * C := by
  let B := ((Icc (0:ℝ) 1 ×ˢ P.params) ×ˢ K) ∩
    {p : (ℝ × ClockParameter) × Point | -(1/2 : ℝ) ≤ p.1.1 * P.sample (p.1.2,p.2)}
  have hc : IsCompact B := ((isCompact_Icc.prod P.compact).prod hK).inter_right
    (isClosed_le continuous_const (continuous_fst.fst.mul
      (P.regular.continuous.comp (continuous_fst.snd.prodMk continuous_snd))))
  let F := fun κ (p : (ℝ × ClockParameter) × Point) =>
    lowerClockRemainder t (P.eval p.1.2) κ (p.1.1,p.2)
  have hs (κ : ClockBranch) (p) (hp : p ∈ B) : ContDiffAt ℝ ∞ (F κ) p := by
    have hψ : ContDiffAt ℝ ∞ (fun z : (ℝ × ClockParameter) × Point =>
        P.sample (z.1.2,z.2)) p :=
      P.regular.contDiffAt.comp p (contDiffAt_fst.snd.prodMk contDiffAt_snd)
    have h : -(1/2 : ℝ) ≤ p.1.1 * P.sample (p.1.2,p.2) := hp.2
    have hn : 1 + p.1.1 * P.sample (p.1.2,p.2) ≠ 0 := by linarith only [h]
    have hi := (contDiffAt_const.add (contDiffAt_fst.fst.mul hψ)).inv hn
    rcases κ with (_|(_|i))
    · exact contDiffAt_const
    · exact (hψ.mul hi).neg
    · have ha : ContDiffAt ℝ ∞ (fun z : (ℝ × ClockParameter) × Point =>
          (P.slope t i).sample (z.1.2,z.2)) p :=
        (P.slope t i).regular.contDiffAt.comp p (contDiffAt_fst.snd.prodMk contDiffAt_snd)
      exact (hi.mul ha).neg
  let U := fun κ β => Chain.mixed ClockProfiles.direction β (F κ)
  have hu (κ : ClockBranch) (β : Word) : ContinuousOn (U κ β) B := by
    intro p hp
    exact (StripNorm.mixed_smooth_at ClockProfiles.direction β
      (hs κ p hp)).continuousAt.continuousWithinAt
  choose A hA using fun κ β => hc.exists_bound_of_continuousOn (hu κ β)
  let W := StripNorm.words Index N
  let Cκ := fun κ => ∑ β ∈ W, max 0 (A κ β)
  let C := ∑ κ : ClockBranch, Cκ κ
  have hCκ (κ) : 0 ≤ Cκ κ := Finset.sum_nonneg fun _ _ => le_max_left _ _
  refine ⟨C,Finset.sum_nonneg (fun κ _ => hCκ κ),?_⟩
  rintro ψ ⟨p,hp₀,rfl⟩ ε he he₁ x hx hx' g a κ β hp hβ
  let ψ := P.eval p
  have hψ : ContDiff ℝ ∞ ψ := P.smooth p
  have hg : g x ≠ 0 := by
    unfold g lowerLapse
    linarith only [hx']
  have hb : ((ε,p),x) ∈ B := ⟨⟨⟨⟨he,he₁⟩,hp₀⟩,hx⟩,hx'⟩
  have hU : ‖U κ β ((ε,p),x)‖ ≤ C := by
    have h₁ : max 0 (A κ β) ≤ Cκ κ :=
      Finset.single_le_sum (fun _ _ => le_max_left _ _) (StripNorm.mem_words.mpr hβ)
    have h₂ : Cκ κ ≤ C := Finset.single_le_sum (fun i _ => hCκ i) (Finset.mem_univ κ)
    exact (hA κ β ((ε,p),x) hb).trans ((le_max_right _ _).trans (h₁.trans h₂))
  let l := fun y => clockWeight (g y) (a y) κ
  have hgs : ContDiffAt ℝ ∞ g x := contDiffAt_const.add (contDiffAt_const.mul hψ.contDiffAt)
  have haslope (i : Axis) : ContDiffAt ℝ ∞ (fun y => a y i) x :=
    t.contDiff.contDiffAt.mul (step_smooth hgs (sideIndex i))
  have hl : ContDiffAt ℝ ∞ l x := clockWeight_smooth g a x hgs hg haslope κ
  have hscalar : jet β l x = ε * U κ β ((ε,p),x) :=
    (lower_positive_clock_jet t ψ κ ε x β hp hψ hg).trans
      (congrArg (fun r => ε*r) (ClockProfiles.frozen (ε,p) x β (F κ) (hs κ _ hb)))
  refine (lower_clock_scalar_bound (Grad Q →L[ℝ] Rows) hl β).trans ?_
  rw [hscalar,norm_mul,Real.norm_eq_abs,abs_of_nonneg he]
  exact mul_le_mul_of_nonneg_left hU he

/-- On any compact entrance box the clock derivatives are O(ε) in
every fixed finite order and for either sign of ψ. The bound excludes
the constant word, whose reciprocal-lapse factor tends to one. -/
theorem entrance_positive_clock_amplitude (t : Point →L[ℝ] ℝ) (ψ : Point → ℝ)
    (N : ℕ) {K : Set Point} (hK : IsCompact K) (hψ : ContDiff ℝ ∞ ψ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ε : ℝ), 0 ≤ ε → ε ≤ 1 → ∀ x ∈ K, -(1/2 : ℝ) ≤ ε * ψ x →
      let g := lowerLapse ψ ε
      let a := fun y (i : Axis) => t y * D (dy i) g y
      ∀ (κ : ClockBranch) (β : Word), 0 < β.length → β.length ≤ N →
      ‖jet β (clockScalar (F := Grad Q →L[ℝ] Rows)
        (fun y => clockWeight (g y) (a y) κ)) x‖ ≤ ε * C := by
  obtain ⟨C,hC,h⟩ := entrance_positive_clock_family t (.fixed ψ hψ) N hK
  exact ⟨C,hC,h ψ (ClockProfiles.fixed_mem ψ hψ)⟩

/-- This is the smallness criterion used by the sum over all lower
words. After inserting the true clock estimate a single ε remains
against the derivative d of the normal multiplier. -/
theorem lower_clock_compression_threshold
    {n A ε R Cn Cc Cψ W κ d : ℝ}
    (hε : 0 ≤ ε)
    (h : n * 96 * A * ε * (R * (Cn + Cψ*Cc) * W)^2 ≤ κ*d) :
    n * 96 * A * (R * (ε*Cn + (ε*Cψ)*Cc) * W)^2 ≤ (κ*ε)*d := by
  calc
    _ = ε * (n * 96 * A * ε * (R * (Cn + Cψ*Cc) * W)^2) := by ring
    _ ≤ ε * (κ*d) := mul_le_mul_of_nonneg_left h hε
    _ = _ := by ring


/-- On the short entrance interval, the tilt itself gains the length
of the interval in addition to the amplitude. In particular the tilt
is small enough for the transfer of the physical first derivatives. -/
theorem lowerLapse_entrance_slope (t : Point →L[ℝ] ℝ) (ψ : Point → ℝ)
    (x : Point) (i : Axis) {ε H₀ B : ℝ}
    (he : 0 ≤ ε) (he₁ : ε ≤ 1) (hH : 0 ≤ H₀) (hB : 0 ≤ B)
    (hψ : DifferentiableAt ℝ ψ x) (ht : |t x| ≤ H₀ * ε^49)
    (hd : |D (dy i) ψ x| ≤ B) :
    |t x * D (dy i) (lowerLapse ψ ε) x| ≤ H₀*B*ε^50 ∧
    |t x * D (dy i) (lowerLapse ψ ε) x| ≤ H₀*B*ε^5 := by
  have h : |t x * D (dy i) (lowerLapse ψ ε) x| ≤ H₀*B*ε^50 := by
    rw [lowerLapse_derivative ψ ε x _ hψ, abs_mul, abs_mul, abs_of_nonneg he]
    exact (mul_le_mul ht (mul_le_mul_of_nonneg_left hd he) (by positivity)
      (by positivity)).trans_eq (by ring)
  exact ⟨h,h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one he he₁ (by decide)) (mul_nonneg hH hB))⟩

end MHDFourCusp.MHD.PressureWord.Top

#print axioms MHDFourCusp.MHD.PressureWord.Top.ClockProfiles.jet_bound
#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_positive_clock_family
#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_positive_clock_amplitude
#print axioms MHDFourCusp.MHD.PressureWord.Top.lower_clock_compression_threshold
#print axioms MHDFourCusp.MHD.PressureWord.Top.lowerLapse_entrance_slope
