import FullCuspPeriodic
import FullCuspProduce

/-!
# Evaluating the differentiated graph on physical cuts

A clock depends only on the transverse coordinate. All label derivatives
therefore use the native graph jets without an additional factor. The time
derivative carries one inverse factor of the clock rate. The time clamp
extends the jets continuously and is inactive in the open strip.
-/
namespace Cusp.FullClock
open Set Filter Cartesian FullMixed SimpleWave Strip StripNorm Chain Branch FullCurrent
open scoped Topology ContDiff
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ}
  {g : Setup A D B Ω f w x₀ ℓ} {N : ℕ} {center radius τ δ : ℝ}
  {b : FrameData g N center radius τ} {J : Init E} {i : Parameter δ}

namespace Cut
variable (c : Cut b J i) (m : c.graph.Graph)

def coord (t : ℝ) (y : Plane) (a : ℝ) : Coord :=
  (max (Plane.T w x₀ - τ) (min (t/(1+i.d y)) c.S),y,a)

def entry (v : List (Cartesian.Index 2)) (t : ℝ) (y : Plane) (a : ℝ) :=
  liftJet m v (c.coord t y a)

def P (j : ℕ) (t : ℝ) (y : Plane) (a : ℝ) :=
  (c.entry m (List.replicate j (some 0)) t y a).2

def Q (j : ℕ) (t : ℝ) (y : Plane) (a : ℝ) :=
  FullShear.Aug.physical (c.entry m (List.replicate j (some 0)) t y a).1.1

theorem coord_bounds (t : ℝ) (y : Plane) (a : ℝ) :
    (c.coord t y a).1 ∈ Icc (Plane.T w x₀-τ) c.S :=
  ⟨le_max_left _ _,max_le c.graph.hts.le (min_le_right _ _)⟩

theorem coord_eq (t : ℝ) (y : Plane) (a : ℝ)
    (ht : t/(1+i.d y) ∈ Icc (Plane.T w x₀-τ) c.S) :
    c.coord t y a = (t/(1+i.d y),y,a) := by
  unfold coord
  rw [min_eq_left ht.2,max_eq_right ht.1]

theorem time_derivative {t a : ℝ} {y : Plane} {v : List (Cartesian.Index 2)}
    (hw : v.length < 12) (ht : t ∈ Ioo (Plane.T w x₀-τ) c.S) :
    HasDerivAt (fun u => liftJet m v (u,y,a)) (liftJet m (none::v) (t,y,a)) t :=
  m.time_derivative hw ht (cell g.ref.width per_pos y a)

end Cut



/-- This bound is chosen before selecting the perturbation or the cut. -/
theorem FrameData.plane_bound (_b : FrameData g N center radius τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : List (Cartesian.Index 2), v.length ≤ 13 →
      ∀ t ∈ Icc (Plane.T w x₀-τ) (Plane.T w x₀+τ), ∀ z,
        ‖mixed e v (background g.ref (time 2) (Cartesian.longitudinal 2))
          ((axes g.ref.width per per_pos).point t z)‖ ≤ C := by
  let X := Icc (Plane.T w x₀-τ) (Plane.T w x₀+τ) ×
    Icc (lower g.ref.r) (upper g.ref.r per)
  let ax := axes g.ref.width per per_pos
  let φ := background g.ref (time 2) (Cartesian.longitudinal 2)
  have reg : ContDiff ℝ ∞ φ := smooth_background g.wave
  let V := fun (v : List (Cartesian.Index 2)) (x : X) =>
    ‖mixed e v φ (ax.point x.1 x.2)‖
  have bound (v : List (Cartesian.Index 2)) (_ : v.length ≤ 13) :
      ∃ L : ℝ, 0 ≤ L ∧ ∀ x, V v x ≤ L * 1 := by
    have cont : Continuous (fun x : X => mixed e v φ (ax.point x.1 x.2)) :=
      (Composition.smooth e v reg).continuous.comp
        (ax.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    obtain ⟨L,hL⟩ := isCompact_univ.exists_bound_of_continuousOn cont.continuousOn
    exact ⟨max L 0,le_max_right _ _,fun x => by
      rw [mul_one]; exact (hL x (mem_univ _)).trans (le_max_left _ _)⟩
  obtain ⟨C,hC,h⟩ := Composition.uniform_words (N := 13) (fun _ => zero_le_one) V bound
  exact ⟨C+1,by positivity,fun v hv t ht z => (h v hv (⟨t,ht⟩,z)).trans (by linarith)⟩

theorem FrameData.entry_bound (b : FrameData g N center radius τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ : ℝ} {J : Init E} {i : Parameter δ} (c : Cut b J i)
      (m : c.graph.Graph) (v : List (Cartesian.Index 2)), v.length ≤ 12 →
      ∀ t y a, ‖c.entry m v t y a‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := b.plane_bound
  have pos := g.ref.positive
  have tol := g.win.positive
  refine ⟨g.win.tol*(g.ref.c/100)+C,by positivity,?_⟩
  intro δ J i c m v hv t y a
  have ht := c.coord_bounds t y a
  have hc := m.close hv ht (cell g.ref.width per_pos y a)
  have gr := h v (hv.trans (by decide)) _ ⟨ht.1,ht.2.trans c.graph.htb⟩
    (cell g.ref.width per_pos y a)
  have tr (x y : Frame.Q (Fin 2) (V E) × ℝ) : ‖x‖ ≤ ‖x-y‖+‖y‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x-y) y
  exact (tr _ _).trans (add_le_add
    (hc.trans (mul_le_mul_of_nonneg_right c.graph.htol (by positivity))) gr)


namespace Cut
variable (c : Cut b J i) (m : c.graph.Graph)

private theorem plane_position (g : Setup A D B Ω f w x₀ ℓ) (s : ℝ)
    (z : Icc (lower g.ref.r) (upper g.ref.r per)) :
    let φ := background g.ref (time 2) (Cartesian.longitudinal 2)
    let X := (axes g.ref.width per per_pos).point s z
    let R := fun p => deriv g.ref.ξ p + s * deriv (w ∘ g.ref.ξ) p
    (φ X).2 = g.ref.track s (z.val 0) ∧
    (mixed e [some 0] φ X).2 = R (z.val 0) ∧
    (mixed e [some 0,some 0] φ X).2 = deriv R (z.val 0) ∧
    (mixed e [some 0,some 0,some 0] φ X).2 = deriv (deriv R) (z.val 0) := by
  let ax := axes g.ref.width per per_pos
  intro φ X R
  have reg : ContDiff ℝ ∞ φ := smooth_background g.wave
  have eq (p) : (φ (ax.labelLine s z p)).2 = g.ref.track s p := by
    change g.ref.track (time 2 (ax.labelLine s z p))
      (Cartesian.longitudinal 2 (ax.labelLine s z p)) = _
    rw [(ax.labelLine_coord s z p).1,(ax.labelLine_coord s z p).2]
  have one (p) : (mixed e [some 0] φ (ax.labelLine s z p)).2 = R p := by
    have h := (along e reg [] (some 0) (ax.labelLine_deriv s z p)).snd
    change HasDerivAt (fun v => (φ (ax.labelLine s z v)).2) _ p at h
    rw [funext eq] at h
    exact h.unique (g.ref.track_deriv g.wave s p)
  have two (p) : (mixed e [some 0,some 0] φ (ax.labelLine s z p)).2 = deriv R p := by
    have h := (along e reg [some 0] (some 0) (ax.labelLine_deriv s z p)).snd
    change HasDerivAt _ (mixed e [some 0,some 0] φ (ax.labelLine s z p)).2 p at h
    rw [funext one] at h
    exact h.deriv.symm
  have three (p) : (mixed e [some 0,some 0,some 0] φ (ax.labelLine s z p)).2 =
      deriv (deriv R) p := by
    have h := (along e reg [some 0,some 0] (some 0) (ax.labelLine_deriv s z p)).snd
    change HasDerivAt _ (mixed e [some 0,some 0,some 0] φ (ax.labelLine s z p)).2 p at h
    rw [funext two] at h
    exact h.deriv.symm
  have hpos : ax.labelLine s z (z.val 0) = X := by
    have he := ax.labelLine_self s z
    rw [(ax.at_point s z).2] at he
    exact he
  rw [← hpos]
  exact ⟨eq _,one _,two _,three _⟩

private theorem plane_rate (g : Setup A D B Ω f w x₀ ℓ) (s : ℝ)
    (z : Icc (lower g.ref.r) (upper g.ref.r per)) :
    let φ := background g.ref (time 2) (Cartesian.longitudinal 2)
    (mixed e [none,some 0] φ ((axes g.ref.width per per_pos).point s z)).2 =
      deriv (w ∘ g.ref.ξ) (z.val 0) := by
  let ax := axes g.ref.width per per_pos
  intro φ
  have reg : ContDiff ℝ ∞ φ := smooth_background g.wave
  have h := (along e reg [some 0] none (ax.velocity z s)).snd
  change HasDerivAt _ (mixed e [none,some 0] φ (ax.point s z)).2 s at h
  rw [funext (fun v => (plane_position g v z).2.1)] at h
  exact h.unique (by
    simpa only [one_mul] using (((hasDerivAt_id' s).mul_const
      (deriv (w ∘ g.ref.ξ) (z.val 0))).const_add (deriv g.ref.ξ (z.val 0))))

private theorem raw_error (v : List (Cartesian.Index 2)) (hv : v.length ≤ 12)
    (y : Plane) (t : ℝ) (ht : t/(1+i.d y) ∈ Icc (Plane.T w x₀-τ) c.S) (a : ℝ) :
    |(c.entry m v t y a).2 -
      (mixed e v (background g.ref (time 2) (Cartesian.longitudinal 2))
        ((axes g.ref.width per per_pos).point (t/(1+i.d y)) (cell g.ref.width per_pos y a))).2|
        ≤ b.ξ J i*(g.ref.c/100) := by
  unfold entry
  rw [c.coord_eq t y a ht]
  exact (norm_snd_le _).trans (m.close hv ht (cell g.ref.width per_pos y a))


theorem position_error
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (narrow : 160*Plane.T w x₀ *δ ≤ τ)
    (y : Plane) (t : ℝ) (ht : t ∈ Icc (baseTime w x₀ τ) (c.H y))
    (a : ℝ) (ha : a ∈ Icc (-g.ref.r) g.ref.r) :
    |c.P m 0 t y a - g.ref.track (t/(1+i.d y)) a|
        ≤ b.ξ J i*(g.ref.c/100) := by
  have h := c.raw_error m [] (by decide) y t
    ((c.frame_time hτ hT narrow y).2 t ht) a
  have he : mixed e [] (background g.ref (time 2) (Cartesian.longitudinal 2)) =
      background g.ref (time 2) (Cartesian.longitudinal 2) := rfl
  rw [he,(plane_position g _ (cell g.ref.width per_pos y a)).1,cell_label _ _ _ _ ha] at h
  exact h

theorem spacing_error
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (narrow : 160*Plane.T w x₀ *δ ≤ τ)
    (y : Plane) (t : ℝ) (ht : t ∈ Icc (baseTime w x₀ τ) (c.H y))
    (a : ℝ) (ha : a ∈ Icc (-g.ref.r) g.ref.r) :
    |c.P m 1 t y a - (deriv g.ref.ξ a + (t/(1+i.d y)) * deriv (w ∘ g.ref.ξ) a)|
        ≤ b.ξ J i*(g.ref.c/100) := by
  have h := c.raw_error m [some 0] (by decide) y t
    ((c.frame_time hτ hT narrow y).2 t ht) a
  rw [(plane_position g _ (cell g.ref.width per_pos y a)).2.1,cell_label _ _ _ _ ha] at h
  exact h

theorem first_error
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (narrow : 160*Plane.T w x₀ *δ ≤ τ)
    (y : Plane) (t : ℝ) (ht : t ∈ Icc (baseTime w x₀ τ) (c.H y))
    (a : ℝ) (ha : a ∈ Icc (-g.ref.r) g.ref.r) :
    |c.P m 2 t y a - deriv (fun p => deriv g.ref.ξ p + (t/(1+i.d y)) * deriv (w ∘ g.ref.ξ) p) a|
        ≤ b.ξ J i*(g.ref.c/100) := by
  have h := c.raw_error m [some 0,some 0] (by decide) y t
    ((c.frame_time hτ hT narrow y).2 t ht) a
  rw [(plane_position g _ (cell g.ref.width per_pos y a)).2.2.1,cell_label _ _ _ _ ha] at h
  exact h

theorem second_error
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (narrow : 160*Plane.T w x₀ *δ ≤ τ)
    (y : Plane) (t : ℝ) (ht : t ∈ Icc (baseTime w x₀ τ) (c.H y))
    (a : ℝ) (ha : a ∈ Icc (-g.ref.r) g.ref.r) :
    |c.P m 3 t y a - deriv (deriv (fun p => deriv g.ref.ξ p + (t/(1+i.d y)) * deriv (w ∘ g.ref.ξ) p)) a|
        ≤ b.ξ J i*(g.ref.c/100) := by
  have h := c.raw_error m [some 0,some 0,some 0] (by decide) y t
    ((c.frame_time hτ hT narrow y).2 t ht) a
  rw [(plane_position g _ (cell g.ref.width per_pos y a)).2.2.2,cell_label _ _ _ _ ha] at h
  exact h


theorem initial_margin (hτ : 0 < τ) (hT : τ < Plane.T w x₀)
    (narrow : 160*Plane.T w x₀ *δ ≤ τ) (y : Plane) :
    1/2 ≤ 1+i.d y ∧ Plane.T w x₀-τ < baseTime w x₀ τ/(1+i.d y) := by
  have ht := hτ.trans hT
  have hd : 0 ≤ δ := (norm_nonneg _).trans (i.slope.trans i.radius)
  have sm : δ ≤ 1/100 := by apply le_of_mul_le_mul_left _ ht; linarith
  have d : |i.d y| ≤ 10*δ := (modes_bounds i.slope i.z y).1.trans (by linarith [i.radius])
  have low : 1/2 ≤ 1+i.d y := by linarith [(abs_le.mp d).1]
  refine ⟨low,?_⟩
  rw [lt_div_iff₀ (by linarith : 0 < 1+i.d y)]
  unfold baseTime
  have a := mul_le_mul_of_nonneg_left (abs_le.mp d).2 (sub_nonneg.mpr hT.le)
  linarith [mul_nonneg hτ.le hd]

theorem in_native_time (hτ : 0 < τ) (hT : τ < Plane.T w x₀)
    (narrow : 160*Plane.T w x₀ *δ ≤ τ) (y : Plane)
    (t : ℝ) (ht : t ∈ Ico (baseTime w x₀ τ) (c.H y)) :
    t/(1+i.d y) ∈ Ioo (Plane.T w x₀-τ) c.S := by
  have b := initial_margin (i := i) hτ hT narrow y
  have pos : 0 < 1+i.d y := by linarith [b.1]
  exact ⟨b.2.trans_le (div_le_div_of_nonneg_right ht.1 pos.le),(div_lt_iff₀ pos).mpr ht.2⟩

theorem rate_error
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (narrow : 160*Plane.T w x₀ *δ ≤ τ)
    (y : Plane) (t : ℝ) (ht : t ∈ Ioo (baseTime w x₀ τ) (c.H y))
    (a : ℝ) (ha : a ∈ Icc (-g.ref.r) g.ref.r) :
    ∃ r, HasDerivAt (fun s => c.P m 1 s y a) r t ∧
      |(1+i.d y)*r - deriv (w ∘ g.ref.ξ) a| ≤ b.ξ J i*(g.ref.c/100) := by
  have hn := c.in_native_time hτ hT narrow y t (Ioo_subset_Ico_self ht)
  have h := c.raw_error m [none,some 0] (by decide) y t (Ioo_subset_Icc_self hn) a
  rw [(plane_rate g _ (cell g.ref.width per_pos y a)),cell_label _ _ _ _ ha] at h
  let r := (c.entry m [none,some 0] t y a).2
  have pos : 0 < 1+i.d y := by
    linarith [(initial_margin (i := i) hτ hT narrow y).1]
  refine ⟨1/(1+i.d y)*r,?_,?_⟩
  · have hd : HasDerivAt (fun u => (liftJet m [some 0] (u,y,a)).2) r (t/(1+i.d y)) := by
      unfold r entry
      rw [c.coord_eq _ _ _ (Ioo_subset_Icc_self hn)]
      exact (c.time_derivative m (v := [some 0]) (y := y) (a := a) (by decide) hn).snd
    have hcomp := hd.comp t ((hasDerivAt_id' t).div_const (1+i.d y))
    rw [mul_comm]
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    unfold P entry
    rw [c.coord_eq u y a ((c.frame_time hτ hT narrow y).2 u (Ioo_subset_Icc_self hu))]
    rfl
  · rw [← mul_assoc,mul_one_div,div_self pos.ne',one_mul]
    exact h


end Cut
end
end Cusp.FullClock

#print axioms Cusp.FullClock.FrameData.entry_bound
#print axioms Cusp.FullClock.Cut.second_error
#print axioms Cusp.FullClock.Cut.rate_error
