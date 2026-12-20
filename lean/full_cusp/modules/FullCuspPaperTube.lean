import FullCuspMain

/-!
# The tube from the common initial time of the amplitude chart

Run the construction with time parameter 32τ. Its inner collar then has
length at least 2τ, provided τ is small in terms of the plane profile.
This puts every interval [T* − τ, T(y)] inside that collar. We keep the
minimizer of the same spacing throughout, including at the upper end.
-/

namespace Cusp.FullAtlas.Cuts.Geometry
open Set Filter Cartesian Chain FullSine FullMixed
open scoped Topology ContDiff
noncomputable section

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : Cuts ι 2 E} (G : Geometry g) {f : ι → FullSine.X → ℝ} {K : ℝ}

/-- Take the derivative at a fixed label before selecting any minimum.
The last time on a fiber is allowed. The bound there follows by taking
the limit of left difference quotients of the individual smooth chart. -/
theorem spacing_time (h : g.Covered) (jet : Jet g f 12 K)
    (eq : ∀ i y, ∀ t ∈ Icc g.b (g.H i y), ∀ a ∈ Ioo (-g.R) g.R,
      f i (t,y,a) = g.P i 1 t y a)
    (y : Y 2) (t : ℝ) (ht : t ∈ Ioc g.b (T h y)) (a : ℝ) (ha : a ∈ Icc (-G.r) G.r) :
    ∃ c, G.a ≤ c ∧ c ≤ G.B ∧
      HasDerivWithinAt (fun u => pos h 1 u y a) (-c) (Iic t) t := by
  let i := pick h y
  let F := fun u : ℝ => f i (u,y,a)
  let d := mixed dir [none] (f i) (t,y,a)
  have step := G.restrict ha
  have endp : t ∈ Icc g.b (g.H i y) := Ioc_subset_Icc_self ht
  have diff : HasDerivAt F d t := by
    have line : HasDerivAt (fun z => (z,y,a)) (dir none) t :=
      (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
    exact ((jet i y t endp a step).1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt _ line
  have agree (u : ℝ) (hu : u ∈ Icc g.b (g.H i y)) : pos h 1 u y a = F u :=
    (pos_eq h _ _ _ hu _ (Ioo_subset_Icc_self step)).trans (eq _ _ _ hu _ step).symm
  have lim := (hasDerivAt_iff_tendsto_slope.mp diff).mono_left (nhdsLT_le_nhdsNE _)
  have bounds : ∀ᶠ u in 𝓝[<] t, slope F t u ∈ Icc (-G.B) (-G.a) := by
    filter_upwards [Ioo_mem_nhdsLT ht.1] with u hu
    have mem : u ∈ Icc g.b (g.H i y) := ⟨hu.1.le,hu.2.le.trans endp.2⟩
    have inc : G.a*(t-u) ≤ g.P i 1 u y a - g.P i 1 t y a ∧
        g.P i 1 u y a - g.P i 1 t y a ≤ G.B*(t-u) :=
      (G.strip i).increment mem endp hu.2.le ha
    rw [slope_def_field,mem_Icc,le_div_iff_of_neg (sub_neg.mpr hu.2),
      div_le_iff_of_neg (sub_neg.mpr hu.2)]
    unfold F
    rw [eq _ _ _ mem _ step,eq _ _ _ endp _ step]
    constructor <;> linarith only [inc.1,inc.2]
  refine ⟨-d,?_,?_,?_⟩
  · exact le_neg.mpr (le_of_tendsto lim (bounds.mono fun _ hu => hu.2))
  · exact neg_le.mpr (ge_of_tendsto lim (bounds.mono fun _ hu => hu.1))
  · rw [neg_neg]
    apply diff.hasDerivWithinAt.congr_of_eventuallyEq _ (agree _ endp)
    filter_upwards [Icc_mem_nhdsLE ht.1] with u hu
    exact agree _ ⟨hu.1,hu.2.trans endp.2⟩

end
end Cusp.FullAtlas.Cuts.Geometry

namespace Cusp.FullClock
open Set Filter Cartesian FullMixed SimpleWave StripNorm Chain Branch FullCurrent
open FullAtlas FullAtlas.Cuts
open scoped Topology ContDiff
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ}
  {g : Setup A D B Ω f w x₀ ℓ} {N : ℕ} {center radius τ : ℝ}
  {b : FrameData g N center radius (32*τ)} {J : Init E} {K ν C : ℝ}

def Setup.paperMargin (g : Setup A D B Ω f w x₀ ℓ) := g.ref.lower*(g.win.r/2)^2/2

def Setup.paperTol (g : Setup A D B Ω f w x₀ ℓ) := g.paperMargin/(4*(4*g.ref.c))

def Setup.paperRadius (g : Setup A D B Ω f w x₀ ℓ) :=
  g.win.m/2/2/3 * (Real.sqrt (g.paperMargin/(g.win.M+g.win.m/2)))^3

theorem Setup.paperTol_pos (g : Setup A D B Ω f w x₀ ℓ) : 0 < g.paperTol := by
  have hp : 0 < g.paperMargin := margin_pos g
  have := g.ref.positive
  unfold paperTol
  positivity

theorem Setup.paperRadius_pos (g : Setup A D B Ω f w x₀ ℓ) : 0 < g.paperRadius := by
  have hp : 0 < g.paperMargin := margin_pos g
  have := g.win.lower
  have := g.win.upper
  unfold paperRadius
  positivity

/-- The physical derivative is measured along the moving minimum and
also at its final position. Both assertions concern the field of s. -/
structure Foliation.PaperTube (s : Foliation b J K ν C) (hτ : 0 < 32*τ)
    (hT : 32*τ < Plane.T w x₀) (tight : 32*τ ≤ g.shapeTol) (lo hi : ℝ) : Prop where
  base : s.k.b < Plane.T w x₀ - τ
  near : ∀ y, T s.covered y - (s.geometry hτ hT tight).duration g.paperMargin ≤ Plane.T w x₀ - τ
  last : ∀ y, Icc (Plane.T w x₀ - τ) (T s.covered y) ⊆ Geometry.last s.covered y
  convexity : ∀ y, ∀ t ∈ Icc (Plane.T w x₀ - τ) (T s.covered y),
    ∀ a ∈ Icc (-(g.win.r/2)) (g.win.r/2), g.win.m/2 ≤ pos s.covered 3 t y a
  decrease : ∀ y, ∀ t ∈ Icc (Plane.T w x₀ - τ) (T s.covered y),
    ∀ a ∈ Icc (-(g.win.r/2)) (g.win.r/2), ∃ c, g.ref.c/2 ≤ c ∧ c ≤ 4*g.ref.c ∧
      HasDerivWithinAt (fun u => pos s.covered 1 u y a) (-c) (Iic t) t
  minimum : ∀ y, ∀ t ∈ Icc (Plane.T w x₀ - τ) (T s.covered y),
    let a := (s.geometry hτ hT tight).A s.covered y t
    a ∈ Ioo (-(g.win.r/2)) (g.win.r/2) ∧ pos s.covered 2 t y a = 0 ∧
    ∀ z ∈ Icc (-(g.win.r/2)) (g.win.r/2),
      pos s.covered 1 t y a ≤ pos s.covered 1 t y z ∧
      (pos s.covered 1 t y z = pos s.covered 1 t y a ↔ z = a)
  lip : ∀ y, ∀ t ∈ Icc (Plane.T w x₀ - τ) (T s.covered y),
    ∀ u ∈ Icc (Plane.T w x₀ - τ) (T s.covered y),
    let X := (s.geometry hτ hT tight).X s.covered y
    |X t - X u| ≤ (C*(C/(g.win.m/2))+C)*|t-u|
  rate : ∀ y, CuspBounds (Plane.T w x₀ - τ) (T s.covered y) (g.paperRadius/2) lo hi
    ((s.geometry hτ hT tight).X s.covered y) (Geometry.dx s.covered y)
  moving : ∀ y, Tendsto (fun t => ‖Geometry.dx s.covered y t
    ((s.geometry hτ hT tight).X s.covered y t)‖) (𝓝[<] (T s.covered y)) atTop
  fixed : ∀ y, Tendsto (fun t => ‖Geometry.dx s.covered y t
    ((chart s.covered).location y)‖) (𝓝[<] (T s.covered y)) atTop

set_option maxHeartbeats 1100000 in
theorem FrameData.paper_tube (b : FrameData g N center radius (32*τ))
    (hτ : 0 < 32*τ) (hT : 32*τ < Plane.T w x₀) (tight : 32*τ ≤ g.shapeTol)
    (short : τ ≤ g.paperTol) (hC : 0 < C) :
    ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ {J : Init E} {K ν : ℝ} (s : Foliation b J K ν C),
      (∀ y, |T s.covered y - Plane.T w x₀| ≤ τ/2) → s.PaperTube hτ hT tight lo hi := by
  have hk := half_pos g.win.lower
  have hK := add_pos g.win.upper hk
  have hB : 0 < 4*g.ref.c := mul_pos (by norm_num) g.ref.positive
  obtain ⟨lo,hi,hlo,hhi,scale⟩ := cusp_scale (half_pos hk) (half_pos hK)
    (half_pos g.ref.positive) hB (by positivity : 0 < 1/(‖ℓ‖+1)) hC
  refine ⟨lo,hi,hlo,hhi,?_⟩
  intro J K ν s close
  let G := s.geometry hτ hT tight
  let h := s.covered
  let t₀ := Plane.T w x₀ - τ
  have edge : G.Margin g.paperMargin := s.matchData.margin G rfl hτ hT s.narrow tight s.small
  have sc : Geometry.RateConstants (G.k/2) (G.K/2) G.a G.B
      (1/(‖s.k.ℓ‖+1)) s.k.C lo hi := by
    rw [s.matchData.label,s.chartBound]
    exact scale
  have hb : s.k.b < t₀ := by
    rw [s.matchData.base]
    unfold baseTime t₀
    linarith only [hτ]
  have length : 2*τ ≤ G.duration g.paperMargin := by
    rw [Geometry.duration,s.matchData.depth]
    refine le_min (by linarith) ?_
    change 2*τ ≤ g.paperMargin/(2*(4*g.ref.c))
    unfold Setup.paperTol at short
    rw [le_div_iff₀ (mul_pos (by norm_num) hB)] at short ⊢
    linarith only [short]
  have near (y) : T h y - G.duration g.paperMargin ≤ t₀ := by
    unfold t₀
    linarith only [hτ,length,(abs_le.mp (close y)).2]
  have first (y) : t₀ < T h y := by
    unfold t₀
    linarith only [hτ,(abs_le.mp (close y)).1]
  have within (y) : Icc t₀ (T h y) ⊆ Icc (T h y-G.duration g.paperMargin) (T h y) :=
    Icc_subset_Icc (near y) le_rfl
  have lip (y) : ∀ t ∈ Icc t₀ (T h y), ∀ u ∈ Icc t₀ (T h y),
      |G.X h y t - G.X h y u| ≤ (C*(C/(g.win.m/2))+C)*|t-u| := by
    have speed : G.speed = C*(C/(g.win.m/2))+C := by
      rw [Geometry.speed,s.chartBound]
      rfl
    rw [← speed]
    exact fun _ ht _ hu => G.X_lip_closed (within y ht) (within y hu)
  have rate (y) : CuspBounds t₀ (T h y) (g.paperRadius/2) lo hi (G.X h y) (Geometry.dx h y) :=
    fun t ht x hx => G.estimates_of_scale h edge sc y t ⟨(near y).trans ht.1,ht.2⟩ x
      (hx.trans (half_le_self g.paperRadius_pos.le))
  have hr := half_pos g.paperRadius_pos
  refine ⟨hb,near,?_,?_,?_,?_,lip,rate,
    fun y => (rate y).diverges (first y) hr.le hlo,?_⟩
  · intro y t ht
    have sub : G.duration g.paperMargin ≤ s.k.d :=
      (min_le_left _ _).trans (half_le_self s.k.depth.le)
    exact ⟨(sub_le_sub_left sub _).trans (within y ht).1,ht.2⟩
  · intro y t ht a ha
    exact ((G.incoming h).convexity y t ⟨hb.le.trans ht.1,ht.2⟩ a ha).1
  · intro y t ht a ha
    apply G.spacing_time h s.jbound _ y t ⟨hb.trans_le ht.1,ht.2⟩ a ha
    intro i z u hu x _
    rw [s.matchData.pos]
    exact (s.c i).Jphys_eq (s.m i) hτ hT s.narrow z u (s.matchData.ambient z i u hu) x
  · intro y t ht
    exact (G.incoming h).minimum y t ⟨hb.le.trans ht.1,ht.2⟩
  · intro y
    exact (fixed_blowup (first y) hr hlo (rate y)
      (fun _ ht _ hu => lip y _ (Ico_subset_Icc_self ht) _ (Ico_subset_Icc_self hu))
      (G.position_limit h y)).2

end
end Cusp.FullClock
#print axioms Cusp.FullClock.FrameData.paper_tube
