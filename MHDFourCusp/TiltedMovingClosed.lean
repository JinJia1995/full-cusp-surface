import MHDFourCusp.TiltedMovingRoof

/-!
# Joint differentiability on the closed incoming side of the graph

Subtract the arrival time to make the terminal face flat. A common
negative increment moves every pair of points into the convex open
strip without changing their difference. This gives a within-derivative
at each point of the closed face from vertical traces and the
continuously extended differential. No trace from the other side of
the singularity enters the construction.
-/
set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof
open Cusp Set Filter Topology Metric
open FullCover (Angles)
open FullSine (X et)
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Angles → ℝ} {a b τ B : ℝ} {f : X → E} {x : X}

/-- The incoming strip includes its upper face. -/
def closedStrip (a b τ : ℝ) : Set X := Ioc (-τ) 0 ×ˢ slab a b

def openStrip (a b τ : ℝ) : Set X := Ioo (-τ) 0 ×ˢ slab a b

def down (x : X) (r : ℝ) : X := (x.1+r,x.2)

theorem down_limit (x : X) : Tendsto (down x) (𝓝[<] 0) (𝓝 x) := by
  have h : Continuous (down x) := (continuous_const.add continuous_id).prodMk continuous_const
  simpa [down] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Iio 0))

theorem down_open (hx : x ∈ closedStrip a b τ) :
    ∀ᶠ r in 𝓝[<] (0:ℝ), down x r ∈ openStrip a b τ := by
  have lo : ∀ᶠ r in 𝓝[<] (0:ℝ), -τ < (down x r).1 :=
    ((continuous_fst.tendsto x).comp (down_limit x)).eventually (lt_mem_nhds hx.1.1)
  filter_upwards [lo,self_mem_nhdsWithin] with r hr neg
  exact ⟨⟨hr,add_neg_of_nonpos_of_neg hx.1.2 neg⟩,hx.2⟩

theorem unique_closed (a b τ : ℝ) : UniqueDiffOn ℝ (closedStrip a b τ) :=
  (uniqueDiffOn_Ioc _ _).prod (open_slab _ _).uniqueDiffOn

theorem convex_open (a b τ : ℝ) : Convex ℝ (openStrip a b τ) := by
  have base : Convex ℝ (slab a b) := by
    exact (convex_Ioo a b).linear_preimage (LinearMap.snd ℝ Angles ℝ)
  exact (convex_Ioo _ _).prod base

theorem open_sub_closed (a b τ : ℝ) : openStrip a b τ ⊆ closedStrip a b τ :=
  fun _ hx => ⟨Ioo_subset_Ioc_self hx.1,hx.2⟩

/-- Boundary derivative on the flattened strip from strictly interior estimates. -/
theorem within_from_down {D : X → X →L[ℝ] E}
    (diff : ∀ y ∈ openStrip a b τ, HasFDerivAt f (D y) y)
    (vertical : ∀ y ∈ closedStrip a b τ, Tendsto (f ∘ down y) (𝓝[<] 0) (𝓝 (f y)))
    (cont : ContinuousOn D (closedStrip a b τ)) (hx : x ∈ closedStrip a b τ) :
    HasFDerivWithinAt f (D x) (closedStrip a b τ) x := by
  rw [HasFDerivWithinAt,hasFDerivAtFilter_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,near⟩ := Metric.tendsto_nhdsWithin_nhds.mp (cont x hx) ε hε
  let V := ball x δ ∩ openStrip a b τ
  have cv : Convex ℝ V := (convex_ball _ _).inter (convex_open _ _ _)
  have cost (z) (hz : z ∈ V) : ‖D z-D x‖ ≤ ε := by
    rw [← dist_eq_norm]
    exact (near (open_sub_closed _ _ _ hz.2) hz.1).le
  have shifted {y : X} (hy : y ∈ ball x δ ∩ closedStrip a b τ) :
      ∀ᶠ r in 𝓝[<] (0:ℝ), down y r ∈ V :=
    ((down_limit y).eventually (isOpen_ball.mem_nhds hy.1)).and (down_open hy.2)
  apply Metric.mem_nhdsWithin_iff.mpr
  refine ⟨δ,hδ,?_⟩
  intro y hy
  change ‖f y - f x - D x (y-x)‖ ≤ ε * ‖y-x‖
  apply le_of_tendsto ((((vertical y hy.2).sub (vertical x hx)).sub_const (D x (y-x))).norm)
  filter_upwards [shifted (y := x) ⟨mem_ball_self hδ,hx⟩,shifted hy] with r h₁ h₂
  have step := cv.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz => (diff z hz.2).hasFDerivWithinAt) cost h₁ h₂
  have eq : down y r-down x r = y-x := by ext <;> simp [down]
  rw [eq] at step
  exact step

def place (T : Angles → ℝ) (x : X) := inset T x.1 x.2

def since (T : Angles → ℝ) (x : X) : X := (x.1-T x.2.1,x.2)

theorem place_smooth {n : WithTop ℕ∞} (g : ContDiff ℝ n T) :
    ContDiff ℝ n (place T) :=
  ((graph_smooth g).comp contDiff_snd).add (contDiff_fst.smul contDiff_const)

theorem since_smooth {n : WithTop ℕ∞} (g : ContDiff ℝ n T) :
    ContDiff ℝ n (since T) :=
  (contDiff_fst.sub (g.comp (contDiff_fst.comp contDiff_snd))).prodMk contDiff_snd

theorem place_mem (lo : ∀ z, τ < T z) (hx : x ∈ openStrip a b τ) :
    place T x ∈ below T a b :=
  inset_mem lo ⟨hx.1.1.le,hx.1.2⟩ hx.2

def attach (T : Angles → ℝ) (f : X → E) (x : X) :=
  if x.1 < 0 then f (place T x) else terminal T f x.2

omit [NormedSpace ℝ E] in
theorem attach_germ (f : X → E) (T : Angles → ℝ) (hx : x.1 < 0) :
    attach T f =ᶠ[𝓝 x] f ∘ place T := by
  filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  exact if_pos hy

omit [NormedSpace ℝ E] in
theorem attach_down
    (openCont : ∀ y ∈ openStrip a b τ, ContinuousAt (f ∘ place T) y)
    (trace : ∀ z ∈ slab a b,
      Tendsto (fun r => f (inset T r z)) (𝓝[<] 0) (𝓝 (terminal T f z)))
    (hx : x ∈ closedStrip a b τ) :
    Tendsto (attach T f ∘ down x) (𝓝[<] 0) (𝓝 (attach T f x)) := by
  rcases hx.1.2.eq_or_lt with eq|neg
  · rw [attach,if_neg (not_lt.mpr eq.ge)]
    apply (trace x.2 hx.2).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    change r < 0 at hr
    simp only [Function.comp_apply,attach,place,down,eq,zero_add,if_pos hr]
  · have hy : x ∈ openStrip a b τ := ⟨⟨hx.1.1,neg⟩,hx.2⟩
    have h := (openCont x hy).congr (attach_germ f T neg).symm
    exact h.tendsto.comp (down_limit x)


theorem attach_step (n : ℕ) {A : X → X →L[ℝ] E}
    (lo : ∀ z, τ < T z) (g : ContDiff ℝ (n+1 : ℕ) T)
    (step : ∀ v ∈ below T a b, HasFDerivAt f (A v) v)
    (trace : ∀ z ∈ slab a b,
      Tendsto (fun r => f (inset T r z)) (𝓝[<] 0) (𝓝 (terminal T f z)))
    {L : X → X →L[ℝ] E} (reg : ContDiffOn ℝ n L (closedStrip a b τ))
    (agree : ∀ y ∈ openStrip a b τ, L y = A (place T y)) :
    ContDiffOn ℝ (n+1 : ℕ) (attach T f) (closedStrip a b τ) ∧
    ∀ y ∈ closedStrip a b τ,
      HasFDerivWithinAt (attach T f) ((L y).comp (fderiv ℝ (place T) y))
        (closedStrip a b τ) y := by
  rw [Nat.cast_succ] at g ⊢
  have hg := place_smooth g
  have inside (y) (hy : y ∈ openStrip a b τ) :
      HasFDerivAt (f ∘ place T) ((L y).comp (fderiv ℝ (place T) y)) y := by
    rw [agree _ hy]
    exact (step _ (place_mem lo hy)).comp y ((hg.differentiable (by simp)) y).hasFDerivAt
  have coef := reg.clm_comp (hg.fderiv_right (m := (n : WithTop ℕ∞)) le_rfl).contDiffOn
  have h (y) (hy : y ∈ closedStrip a b τ) :=
    within_from_down (f := attach T f)
      (fun z hz => (inside z hz).congr_of_eventuallyEq (attach_germ f T hz.1.2))
      (fun _ hx => attach_down (fun z hz => (inside z hz).continuousAt) trace hx)
      coef.continuousOn hy
  refine ⟨(contDiffOn_succ_iff_fderivWithin (unique_closed a b τ)).mpr ⟨?_,by simp,?_⟩,h⟩
  · exact fun y hy => (h y hy).differentiableWithinAt
  · exact coef.congr fun y hy => (h y hy).fderivWithin (unique_closed _ _ _ y hy)

theorem attach_smooth [CompleteSpace E] (n : ℕ) (hτ : 0 < τ) (lo : ∀ z, τ < T z)
    (g : ContDiff ℝ n T)
    (smooth : ∀ v ∈ below T a b, ContDiffAt ℝ ∞ f v)
    (bound : ∀ v ∈ below T a b, ∀ j : ℕ, j ≤ n+1 → ‖iteratedFDeriv ℝ j f v‖ ≤ B) :
    ContDiffOn ℝ n (attach T f) (closedStrip a b τ) := by
  induction n generalizing E with
  | zero =>
    have price (v) (hv : v ∈ below T a b) : ‖fderiv ℝ f v‖ ≤ B := by
      simpa only [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero] using bound v hv 1 le_rfl
    have limit := (terminal_smooth 0 hτ lo g smooth bound).continuousOn
    have estimate := (uniform hτ lo smooth price).2
    rw [Nat.cast_zero,contDiffOn_zero]
    intro y hy
    rcases hy.1.2.eq_or_lt with eq|neg
    · have rem : Tendsto (fun z => attach T f z - terminal T f z.2)
          (𝓝[closedStrip a b τ] y) (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun z => B*(0-z.1)) ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with z hz
          by_cases h : z.1 < 0
          · rw [attach,if_pos h,norm_sub_rev]
            exact estimate _ ⟨hz.1.1.le,h⟩ _ hz.2
          · rw [attach,if_neg h,sub_self,norm_zero]
            rw [le_antisymm hz.1.2 (not_lt.mp h),sub_self,mul_zero]
        · have h : Continuous (fun z : X => B*(0-z.1)) := by fun_prop
          simpa [eq] using (h.tendsto y).mono_left (nhdsWithin_le_nhds (s := closedStrip a b τ))
      have limit' : ContinuousWithinAt (fun z : X => terminal T f z.2) (closedStrip a b τ) y :=
        (limit y.2 hy.2).comp (f := Prod.snd) (s := closedStrip a b τ) continuous_snd.continuousWithinAt (fun _ hz => hz.2)
      rw [ContinuousWithinAt,show attach T f y = terminal T f y.2 from if_neg (not_lt.mpr eq.ge)]
      simpa using rem.add limit'
    · have openY : y ∈ openStrip a b τ := ⟨⟨hy.1.1,neg⟩,hy.2⟩
      exact (((smooth _ (place_mem lo openY)).continuousAt.comp
        (place_smooth g).continuous.continuousAt).congr (attach_germ f T neg).symm).continuousWithinAt
  | succ n ih =>
    have sm₁ (v) (hv : v ∈ below T a b) : ContDiffAt ℝ ∞ (fderiv ℝ f) v :=
      (smooth v hv).fderiv_right (by simp)
    have shift (v) (hv : v ∈ below T a b) (j : ℕ) (hj : j ≤ n+1) :
        ‖iteratedFDeriv ℝ j (fderiv ℝ f) v‖ ≤ B := by
      rw [norm_iteratedFDeriv_fderiv]
      exact bound v hv _ (Nat.succ_le_succ hj)
    have first (v) (hv : v ∈ below T a b) : ‖fderiv ℝ f v‖ ≤ B := by
      simpa only [norm_iteratedFDeriv_zero] using shift v hv 0 (Nat.zero_le _)
    have reg := ih (g.of_le (by simp)) sm₁ shift
    exact (attach_step n lo g
      (fun v hv => ((smooth v hv).differentiableAt (by simp)).hasFDerivAt)
      (fun _ hx => (uniform hτ lo smooth first).1.tendsto_at hx) reg
      (fun _ hy => if_pos hy.1.2)).1

/-- Original elapsed time, with the same left limit on the graph. -/
def past (T : Angles → ℝ) (a b τ : ℝ) : Set X := since T ⁻¹' closedStrip a b τ

def incoming (T : Angles → ℝ) (f : X → E) := attach T f ∘ since T

omit [NormedSpace ℝ E] in
theorem incoming_eq (f : X → E) (hx : x.1 < T x.2.1) :
    incoming T f x = f x := by
  have eq : (since T x).1 < 0 := sub_neg.mpr hx
  have same : place T (since T x) = x := by simp [place,inset_eq,since]
  rw [incoming,Function.comp_apply,attach,if_pos eq,same]

omit [NormedSpace ℝ E] in
theorem incoming_at (f : X → E) (T : Angles → ℝ) (z : Base) :
    incoming T f (graph T z) = terminal T f z := by
  simp [incoming,attach,since,graph]

theorem incoming_smooth {n : WithTop ℕ∞} (g : ContDiff ℝ n T)
    (h : ContDiffOn ℝ n (attach T f) (closedStrip a b τ)) :
    ContDiffOn ℝ n (incoming T f) (past T a b τ) :=
  h.comp (since_smooth g).contDiffOn (fun _ hx => hx)

#print axioms within_from_down
#print axioms attach_step
#print axioms attach_smooth
#print axioms incoming_smooth
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof
end
