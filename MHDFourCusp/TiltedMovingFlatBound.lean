import MHDFourCusp.TiltedMovingExtension
import MHDFourCusp.TiltedMovingSlant

/-!
# Uniform bounds after subtracting the arrival time

The estimates for strictly positive orders do not involve the value
of the longitudinal position. This is important because the reference
plane can be translated and the blow-up time grows like ε⁻¹.
-/
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof
open Cusp Set Filter Topology
open FullCover (Angles)
open FullSine (X et)
open scoped ContDiff

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {T : Angles → ℝ} {a b τ ε C D : ℝ} {z : X} {N : ℕ}

theorem local_cost {f : E → F} {g : F → G} {x : E}
    (hf : ContDiffAt ℝ N f x) (hg : ContDiffAt ℝ N g (f x))
    (hC : 0 ≤ C) (hD : 1 ≤ D)
    (outer : ∀ j : ℕ, j ≤ N → ‖iteratedFDeriv ℝ j g (f x)‖ ≤ C)
    (inner : ∀ j : ℕ, 1 ≤ j → j ≤ N → ‖iteratedFDeriv ℝ j f x‖ ≤ D)
    (n : ℕ) (hn : n ≤ N) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ N.factorial*C*D^N := by
  let U := _root_.interior {y | ContDiffAt ℝ N g y}
  let V := _root_.interior {y | ContDiffAt ℝ N f y}
  have ou : IsOpen U := isOpen_interior
  have ov : IsOpen V := isOpen_interior
  have hu : f x ∈ U := mem_interior_iff_mem_nhds.mpr (hg.eventually (by simp))
  have hv : x ∈ V := mem_interior_iff_mem_nhds.mpr (hf.eventually (by simp))
  have gout : ContDiffOn ℝ N g U :=
    fun _ hy => (show ContDiffAt ℝ N g _ from interior_subset hy).contDiffWithinAt
  have fin : ContDiffOn ℝ N f V :=
    fun _ hy => (show ContDiffAt ℝ N f _ from interior_subset hy).contDiffWithinAt
  let W := V ∩ f ⁻¹' U
  have op : IsOpen W := fin.continuousOn.isOpen_inter_preimage ov ou
  have hw : x ∈ W := ⟨hv,hu⟩
  have order : (n : WithTop ℕ∞) ≤ N := by exact_mod_cast hn
  have bound := norm_iteratedFDerivWithin_comp_le (C := C) (D := D)
    gout (fin.mono (show W ⊆ V from inter_subset_left)) order ou.uniqueDiffOn op.uniqueDiffOn
    (show MapsTo f W U from fun _ hx => hx.2) hw
    (fun i hi => by rw [iteratedFDerivWithin_of_isOpen i ou hu]; exact outer i (hi.trans hn))
    (fun i pos hi => by
      rw [iteratedFDerivWithin_of_isOpen i op hw]
      exact (inner i pos (hi.trans hn)).trans (le_self_pow₀ hD (by omega)))
  rw [iteratedFDerivWithin_of_isOpen _ op hw] at bound
  have fac : (n.factorial : ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_le hn
  apply bound.trans
  gcongr
  exact hD

theorem sub_price (f : E → F) (x : E) (c : F) {n : ℕ} (hn : 1 ≤ n) :
    ‖iteratedFDeriv ℝ n (fun y => f y-c) x‖ = ‖iteratedFDeriv ℝ n f x‖ := by
  cases n with
  | zero => omega
  | succ n =>
    have eq : fderiv ℝ (fun y => f y-c) = fderiv ℝ f := funext fun _ => fderiv_sub_const _
    rw [← norm_iteratedFDeriv_fderiv,eq,norm_iteratedFDeriv_fderiv]

theorem positive_cost {f : E → F} {g : F → G} {x : E}
    (hf : ContDiffAt ℝ N f x) (hg : ContDiffAt ℝ N g (f x))
    (hC : 0 ≤ C) (hD : 1 ≤ D)
    (outer : ∀ j : ℕ, 1 ≤ j → j ≤ N → ‖iteratedFDeriv ℝ j g (f x)‖ ≤ C)
    (inner : ∀ j : ℕ, 1 ≤ j → j ≤ N → ‖iteratedFDeriv ℝ j f x‖ ≤ D)
    (n : ℕ) (hn : 1 ≤ n) (top : n ≤ N) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ N.factorial*C*D^N := by
  rw [← sub_price _ _ (g (f x)) hn]
  refine local_cost (g := fun y => g y-g (f x)) hf (hg.sub contDiffAt_const)
    hC hD ?_ inner n top
  intro j hj
  rcases Nat.eq_zero_or_pos j with zero|pos
  · rw [zero,norm_iteratedFDeriv_zero,sub_self,norm_zero]
    exact hC
  · rw [sub_price _ _ _ pos]
    exact outer j pos hj

def readAngle : X →L[ℝ] Angles :=
  (ContinuousLinearMap.fst ℝ Angles ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Base)

def timeVector : ℝ →L[ℝ] X := (ContinuousLinearMap.id ℝ ℝ).smulRight et

theorem angle_price : ‖readAngle‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
  intro x
  rw [one_mul]
  exact (norm_fst_le x.2).trans (norm_snd_le x)

theorem time_price : ‖timeVector‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
  intro x
  change ‖x • et‖ ≤ _
  simp [norm_smul,et,Prod.norm_def]

theorem place_price (g : ContDiff ℝ 11 T)
    {t₀ τ₀ : ℝ} (he : ε ∈ Ioo 0 1)
    (pay : ∀ y j, j ≤ 11 → ‖iteratedFDeriv ℝ j (fun v => t₀+T v-τ₀) y‖ ≤ ε^16)
    (x : X) (j : ℕ) (hj : 1 ≤ j) (top : j ≤ 11) :
    ‖iteratedFDeriv ℝ j (place T) x‖ ≤ 2 := by
  have order : (j : WithTop ℕ∞) ≤ 11 := by exact_mod_cast top
  have small (y) : ‖iteratedFDeriv ℝ j T y‖ ≤ 1 := by
    have h := (pay y j top).trans (pow_le_one₀ he.1.le he.2.le)
    rw [sub_price _ _ _ hj] at h
    cases j with
    | zero => omega
    | succ n =>
      have eq : fderiv ℝ (fun y => t₀+T y) = fderiv ℝ T := by
        funext v
        rw [fderiv_const_add]
      rwa [← norm_iteratedFDeriv_fderiv,eq,norm_iteratedFDeriv_fderiv] at h
  have proj : ‖iteratedFDeriv ℝ j (T ∘ readAngle) x‖ ≤ 1 := by
    rw [readAngle.iteratedFDeriv_comp_right g x order]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) angle_price)).trans (small _)
  have active : ContDiffAt ℝ j (T ∘ readAngle) x :=
    ((g.of_le order).comp readAngle.contDiff).contDiffAt
  have term := linear_price timeVector j active
  have upper := term.trans ((mul_le_of_le_one_left (norm_nonneg _) time_price).trans proj)
  have identity : ‖iteratedFDeriv ℝ j (id : X → X) x‖ ≤ 1 := by
    cases j with
    | zero => omega
    | succ n =>
      have d : fderiv ℝ (id : X → X) = fun _ => ContinuousLinearMap.id ℝ X :=
        funext fun z => (hasFDerivAt_id z).fderiv
      rw [← norm_iteratedFDeriv_fderiv,d]
      cases n with
      | zero => rw [norm_iteratedFDeriv_zero]; exact ContinuousLinearMap.norm_id_le
      | succ m => simp [iteratedFDeriv_succ_const]
  have eq : place T = id + (timeVector ∘ T ∘ readAngle) := by
    funext y
    change inset T y.1 y.2 = y + T y.2.1 • et
    rw [inset_eq]
    apply Prod.ext <;> simp [et,add_comm]
  have other : ContDiffAt ℝ j (timeVector ∘ T ∘ readAngle) x :=
    timeVector.contDiff.contDiffAt.comp x active
  rw [eq,iteratedFDeriv_add_apply contDiffAt_id other]
  exact (norm_add_le _ _).trans ((add_le_add identity upper).trans_eq (by norm_num))


theorem deriv_germ {f g : E → F} {x : E} (eq : f =ᶠ[𝓝 x] g) (n : ℕ) :
    iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n g x := by
  have e := (eq.filter_mono (nhdsWithin_le_nhds (s := univ))).iteratedFDerivWithin_eq
    (𝕜 := ℝ) eq.self_of_nhds n
  rwa [iteratedFDerivWithin_univ,iteratedFDerivWithin_univ] at e

theorem strip_cost {f : X → E} {n : ℕ}
    (cl : ContDiffOn ℝ n (attach T f) (closedStrip a b τ))
    (onOpen : ∀ x ∈ openStrip a b τ, ‖iteratedFDeriv ℝ n (f ∘ place T) x‖ ≤ C)
    (hz : z ∈ closedStrip a b τ) :
    ‖iteratedFDerivWithin ℝ n (attach T f) (closedStrip a b τ) z‖ ≤ C := by
  have u := unique_closed a b τ
  have reg := (cl.continuousOn_iteratedFDerivWithin (m:=n) le_rfl u) z hz
  have ht : Tendsto (down z) (𝓝[<] 0) (𝓝[closedStrip a b τ] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨down_limit z,(down_open hz).mono fun _ hv =>
      open_sub_closed _ _ _ hv⟩
  apply le_of_tendsto (reg.tendsto.comp ht).norm
  filter_upwards [down_open hz] with r hr
  let x := down z r
  have op : IsOpen (openStrip a b τ) := isOpen_Ioo.prod (open_slab _ _)
  have hx : closedStrip a b τ ∈ 𝓝 x :=
    mem_of_superset (op.mem_nhds hr) (open_sub_closed _ _ _)
  have reg' := (cl x (open_sub_closed _ _ _ hr)).contDiffAt hx
  change ‖iteratedFDerivWithin ℝ n (attach T f) (closedStrip a b τ) x‖ ≤ C
  rw [iteratedFDerivWithin_eq_iteratedFDeriv u reg' (open_sub_closed _ _ _ hr),
    deriv_germ (attach_germ f T (x:=x) hr.1.2)]
  exact onOpen x hr

theorem back_smooth {f : X → E} {n : WithTop ℕ∞} (g : ContDiff ℝ n T)
    (cl : ContDiffOn ℝ n (incoming T f) (past T a b τ)) :
    ContDiffOn ℝ n (attach T f) (closedStrip a b τ) := by
  have invert (x) : since T (place T x) = x := by simp [place,since,inset_eq]
  have maps : MapsTo (place T) (closedStrip a b τ) (past T a b τ) := by
    intro x hx
    change since T (place T x) ∈ closedStrip a b τ
    rwa [invert]
  exact (cl.comp (place_smooth g).contDiffOn maps).congr
    fun x _ => by simp only [Function.comp_apply,incoming,invert]

#print axioms local_cost
#print axioms positive_cost
#print axioms place_price
#print axioms strip_cost
#print axioms back_smooth
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof
end

