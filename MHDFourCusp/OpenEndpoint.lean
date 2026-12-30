import MHDFourCusp.CuspQuadratic

/-!
# The endpoint theorem from estimates strictly below the top

The data on the added region are regular for t < T. We construct the
terminal functions, rather than asking for their values or derivatives
at T. The auxiliary Lipschitz bounds need not be uniform in ε.
-/

set_option autoImplicit false
namespace MHDFourCusp.Localization.Profile
open Set Filter FirstContact
open scoped Topology NNReal
noncomputable section

/-- This is the first derivative bound used in the extension of one scalar. -/
def Bounded (box : Set (ℝ × ℝ)) (F : Scalar) : Prop :=
  ∃ C : ℝ≥0, ∀ p ∈ box, DifferentiableAt ℝ (Function.uncurry F) p ∧
    ‖fderiv ℝ (Function.uncurry F) p‖₊ ≤ C

/-- Only the common strip is used for the Lipschitz extension. -/
def strip (d : Profile) (δ r ε T : ℝ) :=
  Ico (d.time ε - δ) T ×ˢ Icc (d.a₀-r) (d.a₀+r)

/-- Estimates and continuation on the regular part. The functions may
take arbitrary values at and beyond T. -/
structure OpenRegion (d : Profile) (S : Set ℝ) (D δ r g ε T : ℝ) (U : Set (ℝ × ℝ))
    (J X v G A : Scalar) : Prop where
  start : d.time ε - δ < T
  cap : T ≤ d.time ε + δ
  times : ∀ p ∈ U, p.1 ∈ Ico (d.time ε - δ) T
  labels : ∀ p ∈ U, p.2 ∈ S
  common : d.strip δ r ε T ⊆ U
  positive : ∀ p ∈ U, 0 < J p.1 p.2
  spacing : ∀ p ∈ U, d.Spacing D ε p.1 p.2 (J p.1 p.2)
  position : ∀ p ∈ U, d.Position D ε p.1 p.2 (X p.1 p.2)
  continuation : ∀ c : ℝ, 0 < c → (∀ p ∈ U, c ≤ J p.1 p.2) → d.time ε + δ ≤ T
  jets : ∀ t ∈ Ioo (d.time ε - δ) T, ∀ a ∈ Ioo (d.a₀-r) (d.a₀+r), d.Jets D g ε t a J v G A
  Jbound : Bounded (d.strip δ r ε T) J
  firstBound : Bounded (d.strip δ r ε T) (fun t => deriv (J t))
  secondBound : Bounded (d.strip δ r ε T) (fun t => deriv (deriv (J t)))
  Xbound : Bounded (d.strip δ r ε T) X
  vbound : Bounded (d.strip δ r ε T) v
  ray : ∀ t ∈ Ioo (d.time ε-δ) T, ∀ a ∈ Ioo (d.a₀-r) (d.a₀+r), HasDerivAt (X t) (J t a) a
  Gcauchy : ∀ a ∈ Ioo (d.a₀-r) (d.a₀+r),
    Cauchy (Filter.map (fun s => G s a) (𝓝[<] T))
  Acauchy : ∀ a ∈ Ioo (d.a₀-r) (d.a₀+r),
    Cauchy (Filter.map (fun s => A s a) (𝓝[<] T))

variable {d : Profile} {S : Set ℝ} {D δ r g ε T t a : ℝ} {U : Set (ℝ × ℝ)}
  {J X v G A : Scalar} {w : Window}

theorem Bounded.label {box : Set (ℝ × ℝ)} {F : Scalar}
    (h : Bounded box F) (hp : (t,a) ∈ box) : HasDerivAt (F t) (deriv (F t) a) a := by
  obtain ⟨C,hC⟩ := h
  have h₁ := (hC _ hp).1
  have h₂ : DifferentiableAt ℝ (fun x => (t,x)) a :=
    (differentiableAt_const t).prodMk differentiableAt_id
  exact (h₁.comp _ h₂).hasDerivAt

private theorem cap_before {F H : Scalar} (ht : t < T) :
    cap F H T t = F t := funext fun _ => if_pos ht

private theorem cap_at {F H : Scalar} : cap F H T T = H T :=
  funext fun _ => if_neg (lt_irrefl T)

private theorem cap_closed {F H : Scalar} {C : ℝ≥0} (h : Trace w T F H C) :
    ContinuousOn (Function.uncurry (cap F H T)) (w.box T) := by
  apply h.lip.continuous.continuousOn.congr
  rintro ⟨s,x⟩ ⟨⟨hl,hu⟩,hx⟩
  change cap F H T s x = H s x
  change s ≤ T at hu
  rcases hu.eq_or_lt with rfl|ht
  · rw [cap_at]
  · rw [cap_before ht]
    exact h.eq (show (s,x) ∈ w.past T from ⟨⟨hl,ht⟩,hx⟩)

private def terminal (F : Scalar) (T : ℝ) : Scalar :=
  fun _ x => limUnder (𝓝[<] T) (fun s => F s x)

private theorem cap_cauchy {F : Scalar} (hl : Cauchy (Filter.map (fun s => F s a) (𝓝[<] T))) :
    Tendsto (fun s => cap F (terminal F T) T s a) (𝓝[<] T)
      (𝓝 (cap F (terminal F T) T T a)) := by
  rw [cap_at]
  have h : ∃ x, Tendsto (fun s => F s a) (𝓝[<] T) (𝓝 x) := CompleteSpace.complete hl
  refine (tendsto_nhds_limUnder h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [cap_before (show s < T from hs)]

private theorem cap_limit {F H : Scalar} {C : ℝ≥0} (h : Trace w T F H C)
    (ht : w.left < T) (ha : a ∈ w.band) :
    Tendsto (fun s => cap F H T s a) (𝓝[<] T) (𝓝 (cap F H T T a)) := by
  rw [cap_at]
  refine (h.limit ht ha).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs
  rw [cap_before hs.2]

private theorem Jets.extend (h : d.Jets D g ε t a J v G A) (ht : t < T) (J' v' G' A' : Scalar) :
    d.Jets D g ε t a (cap J J' T) (cap v v' T) (cap G G' T) (cap A A' T) := by
  have he : (fun s => cap J J' T s a) =ᶠ[𝓝 t] (fun s => J s a) := by
    filter_upwards [gt_mem_nhds ht] with s hs
    rw [cap_before (show s < T from hs)]
  have hd := h.ode.congr_of_eventuallyEq he
  constructor
  · rw [cap_before ht]; exact h.first
  · rw [cap_before ht]; exact h.second
  · rw [hd.deriv, ← h.ode.deriv]; exact h.rate
  · rw [cap_before ht]; exact h.wave
  · simp only [cap_before ht]; exact hd

/-- Equality on the whole past, including the part outside the shared
strip. Only the strip itself needs terminal values. -/
structure PastEq (T : ℝ) (J X v G A J' X' v' G' A' : Scalar) : Prop where
  spacing : ∀ t < T, J' t = J t
  position : ∀ t < T, X' t = X t
  wave : ∀ t < T, v' t = v t
  genuine : ∀ t < T, G' t = G t
  weak : ∀ t < T, A' t = A t

/-- The actual derivative of the terminal position is the terminal spacing. -/
def Tracks (d : Profile) (r T : ℝ) (J X : Scalar) : Prop :=
  ∀ a ∈ Ioo (d.a₀-r) (d.a₀+r), HasDerivAt (X T) (J T a) a

theorem OpenRegion.extend (h : d.OpenRegion S D δ r g ε T U J X v G A)
    (hw : w.left = d.time ε - δ) (hb : w.band = Icc (d.a₀-r) (d.a₀+r))
    (hi : w.inside = Ioo (d.a₀-r) (d.a₀+r)) :
    ∃ J' X' v' G' A', PastEq T J X v G A J' X' v' G' A' ∧ d.Tracks r T J' X' ∧
      d.JetRegion S D δ r g ε T U J' X' v' G' A' := by
  have hbox : w.past T = d.strip δ r ε T := by rw [Window.past,hw,hb]; rfl
  have extend (F : Scalar) (hf : Bounded (d.strip δ r ε T) F) : ∃ C H, Trace w T F H C := by
    rw [← hbox] at hf
    exact BoundedJet.extend hf
  obtain ⟨_,F,hF⟩ := extend J h.Jbound
  obtain ⟨_,F₁,hF₁⟩ := extend _ h.firstBound
  obtain ⟨_,F₂,hF₂⟩ := extend _ h.secondBound
  obtain ⟨_,Y,hY⟩ := extend _ h.Xbound
  obtain ⟨_,u,hu⟩ := extend _ h.vbound
  let H := terminal G T
  let B := terminal A T
  have hs : w.left < T := hw.trans_lt h.start
  have hm (s) (ht : s ∈ Ioo w.left T) (b) (ha : b ∈ w.inside) :
      (s,b) ∈ d.strip δ r ε T := by
    rw [← hbox]
    exact ⟨Ioo_subset_Ico_self ht,w.inside_sub ha⟩
  have hd := fun s ht b ha => h.Jbound.label (hm s ht b ha)
  have hd' := fun s ht b ha => h.firstBound.label (hm s ht b ha)
  have inside (b) (ha : b ∈ Ioo (d.a₀-r) (d.a₀+r)) : b ∈ w.inside := hi.symm ▸ ha
  refine ⟨FirstContact.cap J F T,FirstContact.cap X Y T,FirstContact.cap v u T,FirstContact.cap G H T,FirstContact.cap A B T,
    ⟨fun _ ht => cap_before ht,fun _ ht => cap_before ht,fun _ ht => cap_before ht,
      fun _ ht => cap_before ht,fun _ ht => cap_before ht⟩,
    ?_, ⟨h.start,h.cap,h.times,h.labels,h.common,?_,?_,?_,?_,?_,?_⟩,
    fun s ht b ha => (h.jets s ht b ha).extend ht.2 _ _ _ _,?_,?_,?_,?_,?_,?_⟩
  · intro b ha
    rw [cap_at,cap_at]
    have hr : ∀ s ∈ Ioo w.left T, ∀ x ∈ w.inside, HasDerivAt (X s) (J s x) x := by
      rw [hw,hi]
      exact h.ray
    exact hY.derivative hF hs hr (inside b ha)
  · intro p hp
    rw [cap_before (h.times _ hp).2]
    exact h.positive _ hp
  · intro p hp
    rw [cap_before (h.times _ hp).2]
    exact h.spacing _ hp
  · intro p hp
    rw [cap_before (h.times _ hp).2]
    exact h.position _ hp
  · intro c hc hl
    apply h.continuation c hc
    intro p hp
    simpa only [cap_before (h.times _ hp).2] using hl p hp
  · simpa only [Window.box,hw,hb] using cap_closed hF
  · simpa only [Window.box,hw,hb] using cap_closed hY
  · intro b ha
    rw [cap_at]
    exact (hF.derivative hF₁ hs hd (inside b ha)).differentiableAt
  · intro b ha
    rw [cap_at,(hF.derivative hF₁ hs hd (inside b ha)).deriv]
    refine (hF₁.limit hs (w.inside_sub (inside b ha))).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hs] with s ht
    rw [cap_before ht.2]
  · intro b ha
    rw [cap_at,hF.second hF₁ hF₂ hs hd hd' (inside b ha)]
    refine (hF₂.limit hs (w.inside_sub (inside b ha))).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hs] with s ht
    rw [cap_before ht.2]
  · exact fun b ha => cap_limit hu hs (w.inside_sub (inside b ha))
  · exact fun b ha => cap_cauchy (h.Gcauchy b ha)
  · exact fun b ha => cap_cauchy (h.Acauchy b ha)

/-- The four expansions and the unique contact are consequences of
the regular-side bounds. In particular no continuous trace, stationary
point or choice of terminal label is part of OpenRegion. -/
theorem endpoint_of_open (d : Profile) (hS : IsCompact S) (hv : Convex ℝ S) (hm : d.a₀ ∈ S)
    (hB : ContDiff ℝ 2 d.B) (hQ : ContDiff ℝ 2 d.Q)
    (hg : g ≠ 0) (hD : 0 ≤ D) (hδ : 0 < δ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r, 0 < r → r ≤ r₀ → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ T U J X v G A, d.OpenRegion S D δ r g ε T U J X v G A →
        ∃ J' X' v' G' A' a, PastEq T J X v G A J' X' v' G' A' ∧ d.Tracks r T J' X' ∧
          d.JetRegion S D δ r g ε T U J' X' v' G' A' ∧ d.Cusp δ r g ε T C J' X' v' G' a := by
  obtain ⟨r₀,h₀,hend⟩ := d.endpoint hS hv hm hB hQ hg hD hδ
  obtain ⟨η,K,h⟩ := d.control hS hv hm
  refine ⟨r₀,h₀,?_⟩
  intro r hr hr₀
  obtain ⟨C,hC,hc⟩ := hend r hr hr₀
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,h.windows hD hδ hr] with ε he hw
  obtain ⟨w,ht,ha,hd,hw',_⟩ := hw
  intro T U J X v G A hreg
  obtain ⟨J',X',v',G',A',hp,hx,hj⟩ := hreg.extend (w := w)
    (by rw [Window.left,ht,hd]) (by rw [Window.band,ha,hw']) (by rw [Window.inside,ha,hw'])
  obtain ⟨a,hcusp⟩ := he _ _ _ _ _ _ _ hj
  exact ⟨J',X',v',G',A',a,hp,hx,hj,hcusp⟩

/-- The gain from the quadratic bound also holds for the original
spacing on the regular part. -/
theorem PastEq.quadratic {J' X' v' G' A' : Scalar} {C : ℝ}
    (hp : PastEq T J X v G A J' X' v' G' A')
    (hr : d.JetRegion S D δ r g ε T U J' X' v' G' A')
    (hc : d.Cusp δ r g ε T C J' X' v' G' a) (he : 0 < ε)
    {b : ℝ} (ht : t ∈ Ico (d.time ε-δ) T) (hb : b ∈ Icc (d.a₀-r) (d.a₀+r)) :
    min (d.k/2) (d.curvature/4) * (ε*(T-t)+(b-a)^2) ≤ J t b ∧
    J t b ≤ max (3*d.k/2) (3*d.curvature/4) * (ε*(T-t)+(b-a)^2) := by
  rw [← hp.spacing t ht.2]
  exact hc.quadratic hr he (Ico_subset_Icc_self ht) hb

end
end MHDFourCusp.Localization.Profile
