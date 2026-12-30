import MHDFourCusp.EntranceCellResult

/-!
# Uniform directional estimates

We will use a filter of physical points and pressure charts with
amplitude tending to zero. Bounds along the filter give one constant
for all sufficiently small amplitudes. The same point in the two
charts can have different pressure labels.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp MHD Filter Set Topology
open MHD.PressureRows (HasD D)
open scoped ContDiff

variable {I X E F G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {l : Filter I}

def Uniform (l : Filter I) (v : I → E) := ∃ C > (0:ℝ), ∀ᶠ i in l, ‖v i‖ ≤ C

namespace Uniform
variable {v w : I → E} {r : I → ℝ} {m : I → E →L[ℝ] F}

omit [NormedSpace ℝ E] in
theorem of_le {C : ℝ} (h : ∀ᶠ i in l, ‖v i‖ ≤ C) : Uniform l v :=
  ⟨max 1 C,zero_lt_one.trans_le (le_max_left _ _),h.mono fun _ hv => hv.trans (le_max_right _ _)⟩

omit [NormedSpace ℝ E] in
theorem const (l : Filter I) (x : E) : Uniform l (fun _ => x) :=
  of_le (C := ‖x‖) (Eventually.of_forall fun _ => le_rfl)

omit [NormedSpace ℝ E] in
theorem tendsto {x : E} (h : Tendsto v l (𝓝 x)) : Uniform l v :=
  of_le ((h.norm.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ hv => hv.le)

omit [NormedSpace ℝ E] in
theorem congr (h : Uniform l v) (he : v =ᶠ[l] w) : Uniform l w := by
  obtain ⟨C,hC,hv⟩ := h
  exact ⟨C,hC,(hv.and he).mono fun _ hh => hh.2 ▸ hh.1⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem smaller {g : I → F} (h : Uniform l v) (he : ∀ᶠ i in l, ‖g i‖ ≤ ‖v i‖) :
    Uniform l g := by
  obtain ⟨C,hC,hv⟩ := h
  exact ⟨C,hC,(hv.and he).mono fun _ hh => hh.2.trans hh.1⟩

omit [NormedSpace ℝ E] in
theorem add (h : Uniform l v) (k : Uniform l w) : Uniform l (fun i => v i + w i) := by
  obtain ⟨C,hC,hv⟩ := h
  obtain ⟨D,hD,hw⟩ := k
  exact ⟨C+D,add_pos hC hD,(hv.and hw).mono fun _ hh =>
    (norm_add_le _ _).trans (add_le_add hh.1 hh.2)⟩

omit [NormedSpace ℝ E] in
theorem sub (h : Uniform l v) (k : Uniform l w) : Uniform l (fun i => v i - w i) := by
  obtain ⟨C,hC,hv⟩ := h
  obtain ⟨D,hD,hw⟩ := k
  exact ⟨C+D,add_pos hC hD,(hv.and hw).mono fun _ hh =>
    (norm_sub_le _ _).trans (add_le_add hh.1 hh.2)⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem prod {w : I → F} (h : Uniform l v) (k : Uniform l w) :
    Uniform l (fun i => (v i,w i)) := by
  obtain ⟨C,hC,hv⟩ := h
  obtain ⟨D,hD,hw⟩ := k
  refine ⟨max C D,hC.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hv,hw] with i hi hj
  exact max_le_max hi hj

theorem smul (a : Uniform l r) (h : Uniform l v) : Uniform l (fun i => r i • v i) := by
  obtain ⟨A,hA,ha⟩ := a
  obtain ⟨C,hC,hv⟩ := h
  refine ⟨A*C,mul_pos hA hC,?_⟩
  filter_upwards [ha,hv] with i hi hj
  rw [norm_smul]
  exact mul_le_mul hi hj (norm_nonneg _) hA.le

theorem mul {t : I → ℝ} (a : Uniform l r) (h : Uniform l t) :
    Uniform l (fun i => r i * t i) := a.smul h

theorem apply (a : Uniform l m) (h : Uniform l v) : Uniform l (fun i => m i (v i)) := by
  obtain ⟨A,hA,ha⟩ := a
  obtain ⟨C,hC,hv⟩ := h
  exact ⟨A*C,mul_pos hA hC,(ha.and hv).mono fun i hh =>
    ((m i).le_opNorm _).trans (mul_le_mul hh.1 hh.2 (norm_nonneg _) hA.le)⟩

omit [NormedSpace ℝ E] in
theorem pi {J : Type} [Fintype J] {f : I → J → E}
    (h : ∀ j, Uniform l (fun i => f i j)) : Uniform l f := by
  classical
  choose C hC hc using h
  obtain ⟨A,hA⟩ := (Finset.univ.image C).exists_le
  refine ⟨max 1 A,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  filter_upwards [eventually_all.mpr hc] with i hi
  apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans (le_max_left _ _))).mpr
  exact fun j => (hi j).trans ((hA _ (Finset.mem_image_of_mem C (Finset.mem_univ j))).trans
    (le_max_right _ _))

end Uniform

/-- Bounded value and bounded derivative in one fixed direction. -/
structure Along (l : Filter I) (x : I → X) (a : X) (f : I → X → E) : Prop where
  diff : ∀ᶠ i in l, DifferentiableAt ℝ (f i) (x i)
  val : Uniform l (fun i => f i (x i))
  der : Uniform l (fun i => D a (f i) (x i))

namespace Along
variable {x : I → X} {a : X} {f g : I → X → E} {h : I → X → F} {r : I → X → ℝ}
  {v : I → E}

theorem make (hv : Uniform l v) (h : ∀ᶠ i in l, HasD (x i) a (f i) (v i))
    (hf : Uniform l (fun i => f i (x i))) : Along l x a f :=
  ⟨h.mono fun _ h => h.diff,hf,hv.congr (h.mono fun _ h => h.value.symm)⟩

theorem const (h : Uniform l v) : Along l x a (fun i _ => v i) :=
  make (Uniform.const _ 0) (Eventually.of_forall fun _ => HasD.const _ _ _) h

theorem congr (hf : Along l x a f) (he : ∀ᶠ i in l, f i =ᶠ[𝓝 (x i)] g i) :
    Along l x a g := by
  refine make hf.der ?_ (hf.val.congr (he.mono fun _ hi => hi.eq_of_nhds))
  exact (hf.diff.and he).mono fun _ hi => (HasD.eval hi.1 _).congr hi.2

theorem add (hf : Along l x a f) (hg : Along l x a g) :
    Along l x a (fun i p => f i p + g i p) :=
  make (hf.der.add hg.der) ((hf.diff.and hg.diff).mono fun _ hi =>
    (HasD.eval hi.1 _).add (HasD.eval hi.2 _)) (hf.val.add hg.val)

theorem sub (hf : Along l x a f) (hg : Along l x a g) :
    Along l x a (fun i p => f i p - g i p) :=
  make (hf.der.sub hg.der) ((hf.diff.and hg.diff).mono fun _ hi =>
    (HasD.eval hi.1 _).sub (HasD.eval hi.2 _)) (hf.val.sub hg.val)

theorem prod (hf : Along l x a f) (hg : Along l x a h) :
    Along l x a (fun i p => (f i p,h i p)) :=
  make (hf.der.prod hg.der) ((hf.diff.and hg.diff).mono fun _ hi =>
    (HasD.eval hi.1 _).prod (HasD.eval hi.2 _)) (hf.val.prod hg.val)

theorem smul (hr : Along l x a r) (hf : Along l x a f) :
    Along l x a (fun i p => r i p • f i p) :=
  make ((hr.der.smul hf.val).add (hr.val.smul hf.der))
    ((hr.diff.and hf.diff).mono fun _ hi => (HasD.eval hi.1 _).smul (HasD.eval hi.2 _))
    (hr.val.smul hf.val)

theorem mul {s : I → X → ℝ} (hr : Along l x a r) (hs : Along l x a s) :
    Along l x a (fun i p => r i p * s i p) := hr.smul hs

theorem linear (hf : Along l x a f) (A : E →L[ℝ] F) :
    Along l x a (fun i p => A (f i p)) :=
  make ((Uniform.const l A).apply hf.der) (hf.diff.mono fun _ hi => (HasD.eval hi _).linear A)
    ((Uniform.const l A).apply hf.val)

theorem smooth (hf : Along l x a f) {v : E} (hv : Tendsto (fun i => f i (x i)) l (𝓝 v))
    {A : E → F} (ha : ContDiffAt ℝ ∞ A v) : Along l x a (fun i p => A (f i p)) := by
  have hb := hv.eventually ((ha.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp))
  have hd := Uniform.tendsto ((ha.fderiv_right (m := ∞) (by simp)).continuousAt.tendsto.comp hv)
  refine make (hd.apply hf.der) ?_ (Uniform.tendsto (ha.continuousAt.tendsto.comp hv))
  exact (hb.and hf.diff).mono fun _ hi =>
    (HasD.eval (hi.1.differentiableAt le_rfl) _).comp (HasD.eval hi.2 _)

theorem pi {J : Type} [Fintype J] {k : I → X → J → E}
    (hh : ∀ j, Along l x a (fun i p => k i p j)) : Along l x a k := by
  have hd := eventually_all.mpr (fun j => (hh j).diff)
  refine ⟨hd.mono (fun i hi => differentiableAt_pi.mpr hi),
    Uniform.pi (fun j => (hh j).val),Uniform.pi (fun j => ?_)⟩
  refine (hh j).der.congr (hd.mono fun i hi => ?_)
  change fderiv ℝ (fun p => k i p j) (x i) a = fderiv ℝ (k i) (x i) a j
  rw [fderiv_pi hi]
  rfl

theorem apply {m : I → X → E →L[ℝ] F} (hm : Along l x a m) (hf : Along l x a f) :
    Along l x a (fun i p => m i p (f i p)) :=
  make ((hm.der.apply hf.val).add (hm.val.apply hf.der))
    ((hm.diff.and hf.diff).mono fun _ hi => (HasD.eval hi.1 _).apply (HasD.eval hi.2 _))
    (hm.val.apply hf.val)

end Along

end MHDFourCusp.Terminal.EntranceCell
end
