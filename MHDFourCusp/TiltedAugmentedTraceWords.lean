import MHDFourCusp.TiltedVectorDatumWords
import MHDFourCusp.PressureLeibniz

/-! The exact six-word datum contains the physical trace and the
stationary slope. Taking six spatial derivatives of the latter uses
seven derivatives of the height, not five or six. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace MHDFourCusp.MHD.GraphVector
open Cusp Cusp.Chain FullShear Filter Set
open scoped ContDiff Topology

private abbrev es (j : Fin 3) : Space := Pi.single j 1
private abbrev basePair : Aux := Aug.pair rest 0

private theorem mixed_linear_local {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Space → E} {x : Space}
    (hf : ContDiffAt ℝ ∞ f x) (L : E →L[ℝ] F) (α : List (Fin 3)) :
    mixed es α (L ∘ f) x = L (mixed es α f x) := by
  induction α generalizing f with
  | nil => rfl
  | cons j α ih =>
    have h : Chain.directional es j (L ∘ f) =ᶠ[𝓝 x] L ∘ Chain.directional es j f := by
      filter_upwards [Entry.diff_near hf] with y hy
      change fderiv ℝ (L ∘ f) y (es j) = L (fderiv ℝ f y (es j))
      exact congrFun (congrArg DFunLike.coe (L.hasFDerivAt.comp y hy.hasFDerivAt).fderiv) (es j)
    rw [mixed_cons,mixed_cons,(Germ.mixed_eventuallyEq es α h).self_of_nhds]
    exact ih (Entry.dir_smooth es j hf)

private theorem mixed_grad_apply {R : Space → ℝ} {x : Space}
    (hR : ContDiffAt ℝ ∞ R x) (α : List (Fin 3)) (j : Fin 3) :
    (mixed es α (grad R) x) j = mixed es (j::α) R x := by
  have hg : ContDiffAt ℝ ∞ (grad R) x := by
    apply contDiffAt_pi.mpr
    intro j
    exact Entry.dir_smooth es j hR
  let P : Slope →L[ℝ] ℝ := ContinuousLinearMap.proj j
  change P (mixed es α (grad R) x) = _
  rw [← mixed_linear_local hg P,mixed_cons]
  rfl

/-- Bound the true augmented perturbation at any locally regular point
of the cut. The physical estimate and the height estimate remain
separate, so the latter does not inherit any inverse-spacing loss. -/
theorem augmented_trace_word_le {R : Space → ℝ} {u : Datum} {x : Space}
    (hR : ContDiffAt ℝ ∞ R x) (hu : ContDiffAt ℝ ∞ u x)
    (S H : ℝ) (_hS : 0 ≤ S) (hH : 0 ≤ H)
    (hphys : ∀ α : List (Fin 3), α.length ≤ 6 →
      ‖mixed es α (fun y => u y-rest) x‖ ≤ S)
    (hheight : ∀ α : List (Fin 3), 0 < α.length → α.length ≤ 7 → ‖mixed es α R x‖ ≤ H)
    (α : List (Fin 3)) (hα : α.length ≤ 6) :
    ‖mixed es α (fun y => profile R u y - basePair) x‖ ≤
      ‖((Aug.coords (E := State) (W := SlopeState)).symm.toContinuousLinearMap)‖ *
        max S (‖embedSlope‖*H) := by
  let A := (Aug.coords (E := State) (W := SlopeState)).symm.toContinuousLinearMap
  let f := fun y => (u y-rest,embedSlope (grad R y))
  have eq : (fun y => profile R u y-basePair) = A ∘ f := by
    funext y
    apply Aug.state_ext
    · change Aug.physical (Aug.pair (u y) (embedSlope (grad R y)) - basePair) =
        Aug.physical (Aug.pair (u y-rest) (embedSlope (grad R y)))
      simp
    · change Aug.passive (Aug.pair (u y) (embedSlope (grad R y)) - basePair) =
        Aug.passive (Aug.pair (u y-rest) (embedSlope (grad R y)))
      simp
  have hg : ContDiffAt ℝ ∞ (grad R) x := by
    apply contDiffAt_pi.mpr
    intro j
    exact Entry.dir_smooth es j hR
  have hf : ContDiffAt ℝ ∞ f x := (hu.sub contDiffAt_const).prodMk
    (embedSlope.contDiff.contDiffAt.comp x hg)
  have hG : ‖mixed es α (grad R) x‖ ≤ H := by
    refine (pi_norm_le_iff_of_nonneg hH).mpr (fun j => ?_)
    rw [mixed_grad_apply hR]
    exact hheight _ (by simp) (by simpa using Nat.succ_le_succ hα)
  have h₁ : ‖(mixed es α f x).1‖ ≤ S := by
    let L : State × SlopeState →L[ℝ] State := ContinuousLinearMap.fst ℝ State SlopeState
    change ‖L (mixed es α f x)‖ ≤ S
    rw [← mixed_linear_local hf L]
    exact hphys α hα
  have h₂ : ‖(mixed es α f x).2‖ ≤ ‖embedSlope‖*H := by
    let L : State × SlopeState →L[ℝ] SlopeState := ContinuousLinearMap.snd ℝ State SlopeState
    change ‖L (mixed es α f x)‖ ≤ _
    rw [← mixed_linear_local hf L]
    change ‖mixed es α (embedSlope ∘ grad R) x‖ ≤ _
    rw [mixed_linear_local hg]
    exact (embedSlope.le_opNorm _).trans (mul_le_mul_of_nonneg_left hG (norm_nonneg _))
  rw [eq,mixed_linear_local hf]
  refine (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [Prod.norm_def]
  exact max_le_max h₁ h₂

/-- A fixed smooth normal cutoff times a periodic height profile has
uniform spatial jets of every finite order. Only the normal direction
is cut off; the transverse directions are reduced to the actual
periodic cylinder. -/
theorem compact_periodic_height_words (f : Space → ℝ) (L : ℝ) (n : ℕ)
    (hf : ContDiff ℝ ∞ f) (hTail : ∀ x, L < |x 0| → f x = 0)
    (hp : ∀ j : Fin 2, Function.Periodic f ((2*Real.pi) • es j.succ)) :
    ∃ C ≥ (0:ℝ), ∀ α : List (Fin 3), α.length ≤ n → ∀ x,
      ‖mixed es α f x‖ ≤ C := by
  classical
  let per : Fin 2 → ℝ := fun _ => 2*Real.pi
  have hper (j : Fin 2) : 0 < per j := mul_pos (by norm_num) Real.pi_pos
  let ax := datumAx
  let U := Cartesian.lift f
  let Q := Set.Icc (-L) L ×ˢ (Set.univ : Set (Set.Icc (Cartesian.lower 1) (Cartesian.upper 1 per)))
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_univ
  have hPU : ∀ j, Function.Periodic U (ax.period j) := by
    intro j
    have h := Cartesian.lift_period (hp j)
    rw [map_smul,Cartesian.spatial_single] at h
    change Function.Periodic U ((Cartesian.axes zero_lt_one per hper).period j)
    rwa [Cartesian.axes_period]
  have hPL : ∀ j, Function.Periodic (Cartesian.longitudinal 2 : Divergence.Point → ℝ)
      (ax.period j) := by
    intro j z
    change Cartesian.longitudinal 2 (z+(Cartesian.axes zero_lt_one per hper).period j) =
      Cartesian.longitudinal 2 z
    rw [Cartesian.axes_period]
    simp [Cartesian.longitudinal,Cartesian.e,Fin.succ_ne_zero]
  have hB (α : List (Fin 3)) : ∃ M ≥ (0:ℝ), ∀ x, ‖mixed es α f x‖ ≤ M := by
    let w := Chain.mixed Cartesian.e (α.map some) U
    let v := fun z => ‖w (ax.cylinder 0 z)‖
    have hs : Continuous v :=
      ((Embedding.mixed_smooth Cartesian.e (α.map some) (Cartesian.lift_smooth hf)).continuous.comp
        (ax.cylinder_continuous.comp (continuous_const.prodMk continuous_id))).norm
    obtain ⟨M,hM⟩ := (hQ.image hs).bddAbove
    refine ⟨max 0 M,le_max_left _ _,fun x => ?_⟩
    by_cases hx : |x 0| ≤ L
    · obtain ⟨y,Δ,hy,hUper,hLper⟩ := ax.cylinder_pair (Cartesian.axes_span zero_lt_one per hper)
          hPU hPL (event 0 x)
      change event 0 x = ax.cylinder (clock (event 0 x)) y + Δ at hy
      rw [clock_event] at hy
      have hcoord : y.1 = x 0 := by
        have h := congrArg (Cartesian.longitudinal 2) hy
        rw [hLper,(ax.cylinder_coord 0 y).2] at h
        simpa [event,Cartesian.longitudinal,Cartesian.spatial] using h.symm
      have hyQ : y ∈ Q := ⟨by rw [hcoord]; exact abs_le.mp hx,mem_univ _⟩
      have hProj : Cartesian.spaceProj 2 (event 0 x) = x := by
        simp [event]
      rw [← hProj]
      change ‖Cartesian.lift (mixed es α f) (event 0 x)‖ ≤ _
      rw [← Cartesian.mixed_lift hf α]
      change ‖w (event 0 x)‖ ≤ _
      rw [hy]
      have periodW : Function.Periodic w Δ := Reg.level_periodic_word hUper Cartesian.e (α.map some)
      rw [periodW]
      exact (hM ⟨y,hyQ,rfl⟩).trans (le_max_right _ _)
    · have hC : Continuous (fun y : Space => |y 0|) := (continuous_apply 0).abs
      have he : f =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const hC).mem_nhds (lt_of_not_ge hx)] with y hy
        exact hTail y hy
      rw [(Germ.mixed_eventuallyEq es α he).self_of_nhds]
      change ‖mixed es α (0 : Space → ℝ) x‖ ≤ _
      rw [Reg.mixed_zero]
      exact (by simp : ‖(0:ℝ)‖ ≤ max 0 M)
  choose M hM hm using hB
  let W := StripNorm.words (Fin 3) n
  refine ⟨∑ α ∈ W, M α,Finset.sum_nonneg (fun α _ => hM α),?_⟩
  intro α hα x
  exact (hm α x).trans
    (Finset.single_le_sum (fun β _ => hM β) (StripNorm.mem_words.mpr hα))

/-- The constant entrance height is irrelevant, and the late cut
appears only by a bounded scalar multiple of a fixed profile. -/
theorem uniform_scaled_height_words {I : Type} (a s : I → ℝ) (f : Space → ℝ)
    (L S : ℝ) (hS : 0 ≤ S) (hf : ContDiff ℝ ∞ f)
    (hTail : ∀ x, L < |x 0| → f x = 0)
    (hp : ∀ j : Fin 2, Function.Periodic f ((2*Real.pi) • es j.succ))
    (hs : ∀ i, |s i| ≤ S) :
    ∃ C ≥ (0:ℝ), ∀ i x (α : List (Fin 3)), 0 < α.length → α.length ≤ 7 →
      ‖mixed es α (fun y => a i+s i*f y) x‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := compact_periodic_height_words f L 7 hf hTail hp
  refine ⟨S*C,mul_nonneg hS hC,?_⟩
  intro i x α hpos hlen
  let M : ℝ →L[ℝ] ℝ := s i • ContinuousLinearMap.id ℝ ℝ
  change ‖mixed es α ((fun _ => a i)+(M ∘ f)) x‖ ≤ _
  rw [Reg.mixed_add_local es α contDiffAt_const (M.contDiff.contDiffAt.comp _ hf.contDiffAt),
    mixed_linear_local hf.contDiffAt]
  have hzero : mixed es α (fun _ : Space => a i) x = 0 := by
    cases α with
    | nil => simp at hpos
    | cons j β =>
      rw [mixed_cons]
      have h : Chain.directional es j (fun _ : Space => a i) = 0 := by
        funext y
        simp [Chain.directional]
      rw [h,Reg.mixed_zero]
      rfl
  rw [hzero,zero_add]
  change ‖s i * mixed es α f x‖ ≤ S*C
  rw [norm_mul,Real.norm_eq_abs (s i)]
  exact mul_le_mul (hs i) (h α hlen x) (norm_nonneg _) hS

end MHDFourCusp.MHD.GraphVector
#print axioms MHDFourCusp.MHD.GraphVector.augmented_trace_word_le
#print axioms MHDFourCusp.MHD.GraphVector.uniform_scaled_height_words
