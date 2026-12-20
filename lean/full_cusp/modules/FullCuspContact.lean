import FullCuspComplete

/-!
# Location of the contact surface

The terminal spacing has a stationary point at its zero. Comparing its
first label derivative at label zero to the same derivative on the
flat cut gives a linear estimate for the critical label. Comparing the
spacing itself would give only a square-root estimate. A second use of
the fixed-label comparison controls the physical position.
-/
namespace Cusp.FullClock
open Set Cartesian Filter FullCurrent FullAtlas FullAtlas.Cuts SimpleWave Branch FullMixed
open scoped Real Topology ContDiff
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ}
  {g : Setup A D B Ω f w x₀ ℓ} {N : ℕ} {center radius τ δ L : ℝ}
  {b : FrameData g N center radius τ} {J : Init E} {i : Parameter δ}

/-- At label zero the plane derivative of the spacing is linear in
the displacement from the plane shock time. -/
theorem Setup.plane_first (g : Setup A D B Ω f w x₀ ℓ) (s : ℝ) :
    deriv (fun a => deriv g.ref.ξ a + s * deriv (w ∘ g.ref.ξ) a) 0 =
      (s - Plane.T w x₀) * deriv (deriv (w ∘ g.ref.ξ)) 0 := by
  let j := fun (t a : ℝ) => deriv g.ref.ξ a + t * deriv (w ∘ g.ref.ξ) a
  have zero : j (Plane.T w x₀) 0 = 0 := by
    have q := g.ref.quadratic 0 (by rw [abs_zero]; linarith [g.ref.width])
    unfold j
    linarith only [q.1,q.2]
  have hm : IsLocalMin (j (Plane.T w x₀)) 0 := by
    have nb : ∀ᶠ a : ℝ in 𝓝 0, |a| < 2*g.ref.r :=
      (continuous_abs.tendsto (0 : ℝ)).eventually
        (gt_mem_nhds (by rw [abs_zero]; linarith [g.ref.width]))
    filter_upwards [nb] with a ha
    exact zero.le.trans ((mul_nonneg g.ref.low.le (sq_nonneg a)).trans (g.ref.quadratic a ha).1)
  have dx := ((contDiff_infty_iff_deriv.mp
    (contDiff_infty_iff_deriv.mp g.ref.smooth).2).1 0).hasDerivAt
  have dw := ((contDiff_infty_iff_deriv.mp
    (contDiff_infty_iff_deriv.mp (g.wave.speed.comp g.ref.smooth)).2).1 0).hasDerivAt
  have h := hm.hasDerivAt_eq_zero (dx.add (dw.const_mul (Plane.T w x₀)))
  rw [(dx.add (dw.const_mul s)).deriv]
  linarith only [h]

def FrameData.JetBound (b : FrameData g N center radius τ) (L : ℝ) : Prop :=
  ∀ {δ : ℝ} {J : Init E} {i : Parameter δ} (c : Cut b J i)
    (m : c.graph.Graph) (v : List (Cartesian.Index 2)), v.length ≤ 12 →
    ∀ t y a, ‖c.entry m v t y a‖ ≤ L

theorem Cut.jet_rate (c : Cut b J i) (m : c.graph.Graph) (pos : 0 < L)
    (bound : b.JetBound L) (hτ : 0 < τ) (hT : τ < Plane.T w x₀)
    (narrow : 160*Plane.T w x₀*δ ≤ τ)
    (j : ℕ) (hj : j ≤ 11) (y : Plane) (a : ℝ)
    (t : ℝ) (ht : t ∈ Ioo (baseTime w x₀ τ) (c.H y)) :
    DifferentiableAt ℝ (fun u => c.P m j u y a) t ∧
    ‖deriv (fun u => c.P m j u y a) t‖ ≤ 2*L := by
  let v := List.replicate j (some (0 : Fin 3))
  have hv : v.length < 12 := by simp [v]; omega
  have hn := c.in_native_time hτ hT narrow y t (Ioo_subset_Ico_self ht)
  let r := (c.entry m (none::v) t y a).2
  have hd : HasDerivAt (fun u => (liftJet m v (u,y,a)).2) r (t/(1+i.d y)) := by
    unfold r entry
    rw [c.coord_eq _ _ _ (Ioo_subset_Icc_self hn)]
    exact (c.time_derivative m (v := v) (y := y) (a := a) hv hn).snd
  have d : HasDerivAt (fun u => c.P m j u y a) (r * (1/(1+i.d y))) t := by
    apply (hd.comp t ((hasDerivAt_id' t).div_const (1+i.d y))).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    unfold P entry
    rw [c.coord_eq u y a ((c.frame_time hτ hT narrow y).2 u (Ioo_subset_Icc_self hu))]
    rfl
  refine ⟨d.differentiableAt,?_⟩
  have low := (initial_margin (i := i) hτ hT narrow y).1
  have hp : 0 < 1+i.d y := by linarith
  have hb : ‖r‖ ≤ L := (norm_snd_le _).trans (bound c m (none::v) hv t y a)
  rw [d.deriv,norm_mul,Real.norm_eq_abs (1/(1+i.d y)),abs_of_pos (by positivity),mul_comm 2]
  exact mul_le_mul hb ((div_le_iff₀ hp).mpr (by linarith)) (by positivity) pos.le

private theorem fixed_displacement {l r C : ℝ} {P : ℝ → ℝ} (ord : l ≤ r)
    (hc : ContinuousOn P (Icc l r))
    (rate : ∀ t ∈ Ioo l r, DifferentiableAt ℝ P t ∧ ‖deriv P t‖ ≤ C) :
    |P r - P l| ≤ C*(r-l) := by
  rcases ord.eq_or_lt with h|h
  · rw [h,sub_self,sub_self,abs_zero,mul_zero]
  obtain ⟨z,hz,eq⟩ := exists_hasDerivAt_eq_slope P (deriv P) h hc
    (fun z hz => (rate z hz).1.hasDerivAt)
  have step := (eq_div_iff (sub_pos.mpr h).ne').mp eq
  rw [← step,abs_mul,abs_of_pos (sub_pos.mpr h)]
  exact mul_le_mul_of_nonneg_right (rate z hz).2 (sub_nonneg.mpr h.le)

private theorem label_displacement {r x y C : ℝ} {P Q : ℝ → ℝ}
    (hx : x ∈ Icc (-r) r) (hy : y ∈ Icc (-r) r)
    (rate : ∀ t ∈ Icc (-r) r, HasDerivAt P (Q t) t)
    (bound : ∀ t ∈ Icc (-r) r, |Q t| ≤ C) :
    |P x - P y| ≤ C*|x-y| := by
  have step {u v} (hu : u ∈ Icc (-r) r) (hv : v ∈ Icc (-r) r) (h : u < v) :
      |P v-P u| ≤ C*|v-u| := by
    obtain ⟨z,hz,eq⟩ := FromGraph.branch_secant rate hu hv h
    rw [eq,abs_mul]
    exact mul_le_mul_of_nonneg_right (bound z hz) (abs_nonneg _)
  rcases lt_trichotomy x y with h|h|h
  · rw [abs_sub_comm,abs_sub_comm x y]; exact step hx hy h
  · simp [h]
  · exact step hy hx h

variable {c : ∀ i : Parameter δ, Cut b J i} {m : ∀ i, (c i).graph.Graph}
  {k : Cuts (Parameter δ) 2 E}

variable [FiniteDimensional ℝ E]

theorem transfer_terminal (pos : 0 < L) (bound : b.JetBound L)
    (hδ : 0 < δ) (M : Matches b c m k.toSeparate)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (narrow : 160*Plane.T w x₀*δ ≤ τ)
    (orig : WeakPerturbation N per center radius J)
    (G : Geometry k) (all : k.Covered) (j : ℕ) (hj : j ≤ 4) (y : Plane)
    (a : ℝ) (ha : a ∈ Icc (-k.R) k.R) :
    |(chart all).P j (T all y) y a -
      (c (flat hδ)).P (m (flat hδ)) j (c (flat hδ)).S y a| ≤
        2*L*b.width G.a * size N center radius J := by
  let h := baseline hδ c m hτ hT narrow orig G M.top M.pos
  let i := pick all y
  have ord : h.Tf ≤ k.H i y := (h.flat y).ge.trans (le_top all _ _)
  have left : k.b < h.Tf := (k.high' h.base y).trans_eq (h.flat y)
  have live : h.Tf ∈ Icc k.b (k.H i y) := ⟨left.le,ord⟩
  have fLive : h.Tf ∈ Icc k.b (k.H h.base y) := ⟨left.le,(h.flat y).ge⟩
  have top : (chart all).P j (T all y) y a = k.P i j (k.H i y) y a :=
    pos_eq all j y _ ⟨(k.high' i y).le,le_rfl⟩ a ha
  have start : (c (flat hδ)).P (m (flat hδ)) j (c (flat hδ)).S y a =
      k.P i j h.Tf y a := by
    rw [k.P_eq i h.base y j hj h.Tf live fLive a ha,M.pos]
    rfl
  have ct : Continuous (fun s => k.P i j s y a) :=
    (k.cP i j hj).comp (continuous_id.prodMk (continuous_const (y := (y,a))))
  have rate (s : ℝ) (hs : s ∈ Ioo h.Tf (k.H i y)) :
      DifferentiableAt ℝ (fun t => k.P i j t y a) s ∧
      ‖deriv (fun t => k.P i j t y a) s‖ ≤ 2*L := by
    have ht : s ∈ Ioo k.b (k.H i y) := ⟨left.trans hs.1,hs.2⟩
    rw [M.top,M.base] at ht
    rw [M.pos]
    exact (c i).jet_rate (m i) pos bound hτ hT narrow j (by omega) y a s ht
  rw [top,start,mul_assoc (2*L)]
  apply (fixed_displacement ord ct.continuousOn rate).trans
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (h.upper i y)) (by positivity)

def FrameData.zeroCost (b : FrameData g N center radius τ) :=
  b.C*g.ref.c + b.C*(|w x₀| + |deriv (deriv (w ∘ g.ref.ξ)) 0|)

theorem Cut.flat_at_zero (hδ : 0 < δ) (c : Cut b J (flat hδ)) (m : c.graph.Graph)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (narrow : 160*Plane.T w x₀*δ ≤ τ)
    (orig : WeakPerturbation N per center radius J) (y : Plane) :
    |c.P m 0 c.S y 0 - (x₀ + Plane.T w x₀ * w x₀)| ≤ b.zeroCost * size N center radius J ∧
    |c.P m 2 c.S y 0| ≤ b.zeroCost * size N center radius J := by
  have top : c.S ∈ Icc (baseTime w x₀ τ) (c.H y) := by
    have h := (c.frame_time hτ hT narrow y).1
    rw [flat_height hδ c y] at *
    exact ⟨by linarith,le_rfl⟩
  have hw := g.ref.width
  have p := c.position_error m hτ hT narrow y c.S top 0 ⟨by linarith,hw.le⟩
  have q := c.first_error m hτ hT narrow y c.S top 0 ⟨by linarith,hw.le⟩
  simp only [flat_d,add_zero,div_one,g.plane_first,Reference.track,Function.comp_apply,
    g.ref.center] at p q
  have data := mul_le_mul_of_nonneg_right (b.flat_bound orig hδ) g.ref.positive.le
  have dt (v : ℝ) : |(c.S-Plane.T w x₀)*v| ≤ b.C * size N center radius J * |v| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (initial_time_error hδ c orig) (abs_nonneg _)
  have x := abs_le.mp (dt (w x₀))
  have a := abs_le.mp (dt (deriv (deriv (w ∘ g.ref.ξ)) 0))
  unfold FrameData.zeroCost
  constructor
  · apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp p).1,(abs_le.mp p).2,x.1,x.2,a.1,a.2,data]
  · apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp q).1,(abs_le.mp q).2,x.1,x.2,a.1,a.2,data]

theorem terminal_origin (pos : 0 < L) (bound : b.JetBound L)
    (hδ : 0 < δ) (M : Matches b c m k.toSeparate)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (narrow : 160*Plane.T w x₀*δ ≤ τ)
    (orig : WeakPerturbation N per center radius J)
    (G : Geometry k) (all : k.Covered) (y : Plane) :
    let X := x₀+Plane.T w x₀*w x₀
    let D := (b.zeroCost+2*L*b.width G.a) * size N center radius J
    |(chart all).P 0 (T all y) y 0 - X| ≤ D ∧ |(chart all).P 2 (T all y) y 0| ≤ D := by
  have ha : (0:ℝ) ∈ Icc (-k.R) k.R := ⟨neg_nonpos.mpr k.rad.le,k.rad.le⟩
  have dx := transfer_terminal pos bound hδ M hτ hT narrow orig G all 0 (by decide) y 0 ha
  have da := transfer_terminal pos bound hδ M hτ hT narrow orig G all 2 (by decide) y 0 ha
  obtain ⟨px,pa⟩ := (c (flat hδ)).flat_at_zero hδ (m _) hτ hT narrow orig y
  dsimp only
  constructor
  · apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp dx).1,(abs_le.mp dx).2,
      (abs_le.mp px).1,(abs_le.mp px).2]
  · apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp da).1,(abs_le.mp da).2,
      (abs_le.mp pa).1,(abs_le.mp pa).2]

omit [FiniteDimensional ℝ E] in
theorem contact_displacements (bound : b.JetBound L) (M : Matches b c m k.toSeparate)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (narrow : 160*Plane.T w x₀*δ ≤ τ)
    (tight : τ ≤ g.shapeTol) (all : k.Covered) (y : Plane) :
    (g.win.m/2)*|(chart all).center y| ≤ |(chart all).P 2 (T all y) y 0| ∧
    |(chart all).location y - (chart all).P 0 (T all y) y 0| ≤ L*|(chart all).center y| := by
  let a := (chart all).center y
  let i := pick all y
  have ha : |a| < k.R := abs_lt.mpr ((chart all).inside y)
  have hw (x : ℝ) (hx : x ∈ Icc (-|a|) |a|) :
      x ∈ Ioo (-(chart all).R) (chart all).R :=
    ⟨(neg_lt_neg ha).trans_le hx.1,hx.2.trans_lt ha⟩
  have top : T all y ∈ Icc k.b (k.H i y) := ⟨(k.high' i y).le,le_rfl⟩
  have calcP (j : ℕ) (x : ℝ) (hx : x ∈ Icc (-|a|) |a|) :
      (chart all).P j (T all y) y x = (c i).P (m i) j (T all y) y x := by
    change pos all j _ _ _ = _
    rw [pos_eq all j y _ top x (Ioo_subset_Icc_self (hw _ hx)),M.pos]
  have curv (x : ℝ) (hx : x ∈ Icc (-|a|) |a|) :
      g.win.m/2 ≤ (chart all).P 3 (T all y) y x := by
    have inR : x ∈ Icc (-k.R) k.R := Ioo_subset_Icc_self (hw _ hx)
    rw [M.rad] at inR
    rw [M.base,M.top] at top
    rw [calcP 3 x hx]
    exact ((c i).curvature (m i) hτ hT narrow tight y _ top x inR).1
  have sep (x : ℝ) (hx : x ∈ Icc (-|a|) |a|) : |(chart all).P 1 (T all y) y x| ≤ L := by
    rw [calcP 1 x hx]
    exact (norm_snd_le _).trans (bound (c i) (m i) [some 0] (by decide) _ _ _)
  have mem : a ∈ Icc (-|a|) |a| := abs_le.mp le_rfl
  have zero : (0 : ℝ) ∈ Icc (-|a|) |a| := ⟨neg_nonpos.mpr (abs_nonneg _),abs_nonneg _⟩
  have step (j : ℕ) (hj : j < 4) (x : ℝ) (hx : x ∈ Icc (-|a|) |a|) :=
    (chart all).pjet j hj y _ ((chart all).topMem y) x (hw x hx)
  have low := FromGraph.branch_lower (step 2 (by decide)) curv mem zero
  have high := label_displacement mem zero (step 0 (by decide)) sep
  have root : (chart all).P 2 (T all y) y a = 0 :=
    (chart all).zero_derivative y _ ((chart all).inside y) ((chart all).zero y)
  change g.win.m/2*|a-0| ≤ |(chart all).P 2 (T all y) y a - _| at low
  rw [root,zero_sub,abs_neg,sub_zero] at low
  rw [sub_zero] at high
  exact ⟨low,high⟩

/-- The constant is chosen before the angular cut size, the perturbation,
the clock solutions, or the selection of terminal points. -/
theorem FrameData.contact_bound (b : FrameData g N center radius τ)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (tight : τ ≤ g.shapeTol) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ : ℝ} (_hδ : 0 < δ) {J : Init E}
      {c : ∀ i : Parameter δ, Cut b J i} {m : ∀ i, (c i).graph.Graph}
      {k : Cuts (Parameter δ) 2 E}, Matches b c m k.toSeparate →
      160*Plane.T w x₀*δ ≤ τ → (∀ i : Parameter δ, b.ξ J i ≤ min τ 1) →
      WeakPerturbation N per center radius J → ∀ (all : k.Covered) (y : Plane),
      |T all y - Plane.T w x₀| + |(chart all).center y| +
        |(chart all).location y - (x₀+Plane.T w x₀*w x₀)| ≤ C*size N center radius J := by
  obtain ⟨L,hL,bound⟩ := b.entry_bound
  let W := b.width (g.ref.c/2)
  let D₀ := b.zeroCost + 2*L*W
  let A₀ := D₀ / (g.win.m/2)
  have hw : 0 ≤ W := b.width_nonneg (half_pos g.ref.positive)
  have hC := b.pos
  have hc := g.ref.positive
  have hd : 0 < D₀ := by unfold D₀ zeroCost; positivity
  have hm := half_pos g.win.lower
  have ha : 0 < A₀ := div_pos hd hm
  refine ⟨b.C+W+A₀+(L*A₀+D₀),by positivity,?_⟩
  intro δ hδ J c m k M narrow small orig all y
  let G := mkGeometry hτ hT narrow tight small c m k M.rad M.base M.top M.pos
  let ε := size N center radius J
  let X := x₀+Plane.T w x₀*w x₀
  let a := (chart all).center y
  let P := (chart all).P 0 (T all y) y 0
  have dt : |T all y - Plane.T w x₀| ≤ (b.C+W)*ε :=
    time_at_contact hδ M hτ hT narrow orig G all y
  have fixed := terminal_origin hL bound hδ M hτ hT narrow orig G all y
  have change := contact_displacements bound M hτ hT narrow tight all y
  have da : |a| ≤ A₀*ε := by
    unfold A₀
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀' hm).mpr (change.1.trans fixed.2)
  have dx : |(chart all).location y - X| ≤ (L*A₀+D₀)*ε := by
    rw [add_mul,mul_assoc]
    exact (abs_sub_le _ P _).trans (add_le_add
      (change.2.trans (mul_le_mul_of_nonneg_left da hL.le)) fixed.1)
  rw [add_mul,add_mul (b.C+W)]
  exact add_le_add (add_le_add dt da) dx

#print axioms FrameData.contact_bound

end
end Cusp.FullClock
