import PlaneCell

/-!
# The comparison hypotheses for a plane simple wave

Choose a time interval centered on the first compression time. The
label interval and cutoff do not depend on its length. The comparison
argument needs only the time derivative of the reference spacing, its
minimum at the terminal slice and a strict gap off the central label.
All three follow from the initial wave.
-/
namespace Cusp.StripNorm
open MeasureTheory Slice Weights Chain Frame Equivalence Set Strip SimpleWave FromGraph
open scoped ContDiff Topology
noncomputable section

variable {ι E κ : Type} {D I : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [Fintype κ] [DecidableEq κ]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Normal.Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {θ l : D →L[ℝ] ℝ}
  {A : E → E →L[ℝ] E} {K W : Set (Q ι E)} {M H : ℝ}
  {n : ℕ} {lo up : Point n} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}

set_option maxHeartbeats 12000000 in
theorem UniformTest.reference_estimates
    (u : UniformTest b S K M H)
    (wave : Datum b A f w x₀)
    (hs : ∀ z ∈ K, ContDiffAt ℝ 1 S z)
    (hnorm : ContDiff ℝ 1 (fun v : E => ‖v‖ ^ 2))
    (hd : 2 ≤ n+1) (p : NormalRows.Region b K W) (hv : Convex ℝ K)
    (hadj : ∀ u ∈ K, ∀ v w, S u ((b.coeff u).M v) w = S u v ((b.coeff u).M w))
    (ref : Reference b f w x₀ K) (ax : Axes e t a y θ l lo up ref.r)
    (τ : ℝ) (hτ : 0 < τ) (hsmall : τ ≤ ref.r) :
    let tstar := Plane.T w x₀
    let t₀ := tstar - τ
    let Tmax := tstar + τ
    let r := planeState ι l θ (f ∘ ref.ξ) ref.ξ (w ∘ ref.ξ)
    let ψ := planePosition l θ ref.ξ (w ∘ ref.ξ)
    let X := ax.point
    let c := ref.c
    let U₀ := f x₀
    (∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {x : I → D} {k : ℕ} {U V : I → D → E} {Φ Ψ : I → D → ℝ} {P Q₀ : I → D → Q ι E}
      (w : Entry.RegularPair e t a y b l A U₀ x k N U V Φ Ψ P Q₀)
      (pre aux : Reg.Region e t (Axes.origin e t) ax.L E k N w.L)
      (first : Reg.MovingRegion pre ax.k) (second : Reg.MovingRegion aux ax.k)
      (cut : D → ℝ), Reg.Handoff pre aux first t₀ cut →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ 1 →
    ∀ (u₁ v₁ u₂ v₂ : D → E), Reg.Prepared pre aux ax.k cut U₀ u₁ v₁ u₂ v₂ →
    Reg.mass e t N pre.lo pre.up (Axes.origin e t) ax.L u₁ v₁ 0 ≤ (ξ*δ)^2 →
    ∀ g : GraphInterval e t a y b S X r l A U₀ ax.period t₀ Tmax,
    Reg.Matched w first u₁ v₁ X t₀ univ g.q r g.φ ψ g.U →
    (∀ s ∈ Icc t₀ g.stop,
      Reg.Matched w second u₂ v₂ X s (leftBand ax.k ref.r) g.q r g.φ ψ g.U ∧
      Reg.Matched w second u₂ v₂ X s (rightBand ax.k ref.r) g.q r g.φ ψ g.U) →
    ∀ s ∈ Icc t₀ g.stop, g.energy (Cell.cellVolume lo up) (n+1) N ψ s ≤ ξ/2 ∧
      g.low (n+1) ψ s ≤ ξ*(c/100) ∧ ∀ z, graphJ g.q X s z ≤ 1 + c) ∧
    (∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {x : I → D} {k : ℕ} {U V : I → D → E} {Φ Ψ : I → D → ℝ} {P Q₀ : I → D → Q ι E}
      (w : Entry.RegularPair e t a y b l A U₀ x k N U V Φ Ψ P Q₀)
      (pre aux : Reg.Region e t (Axes.origin e t) ax.L E k N w.L)
      (first : Reg.MovingRegion pre ax.k) (second : Reg.MovingRegion aux ax.k)
      (cut : D → ℝ), Reg.Handoff pre aux first t₀ cut →
    ∃ ρ δ : ℝ, 0 < ρ ∧ ρ ≤ c/50 ∧ 0 < δ ∧
    ∀ (T : ℝ) (J : ℝ → Icc lo up → ℝ) (ξ : ℝ), t₀ < T → 0 ≤ ξ → ξ ≤ 1 →
    ∀ (u₁ v₁ u₂ v₂ : D → E), Reg.Prepared pre aux ax.k cut U₀ u₁ v₁ u₂ v₂ →
    Reg.mass e t N pre.lo pre.up (Axes.origin e t) ax.L u₁ v₁ 0 ≤ (ξ*δ)^2 →
    ∀ (g : Ico t₀ (min T Tmax) → GraphInterval e t a y b S X r l A U₀ ax.period t₀ Tmax),
    ∀ {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}, PhysicalRun g (n+1) K μ n u₁ u₂ →
    (∀ v, (g v).stop = ↑v) →
    (∀ v : Ico t₀ (min T Tmax), ∀ s ∈ Icc t₀ (v : ℝ), graphJ (g v).q X s = J s) →
    (∀ v, Reg.Matched w first u₁ v₁ X t₀ univ (g v).q r (g v).φ ψ (g v).U ∧
      ∀ s ∈ Icc t₀ (g v).stop,
        Reg.Matched w second u₂ v₂ X s (leftBand ax.k ref.r) (g v).q r (g v).φ ψ (g v).U ∧
        Reg.Matched w second u₂ v₂ X s (rightBand ax.k ref.r) (g v).q r (g v).φ ψ (g v).U) →
    T < Tmax ∧ |T-tstar| ≤ ξ*(ρ/2)/c ∧
    ∃ G : Icc lo up → ℝ, Continuous G ∧ TendstoUniformly J G (𝓝[<] T) ∧ (∀ z, 0 ≤ G z) ∧
      ∃ z, G z = 0 ∧ ∀ s ∈ Ico t₀ T,
        c*(T-s) ≤ leastSpacing J s ∧ leastSpacing J s ≤ J s z ∧
        J s z ≤ ((1+1/20)*c)*(T-s)) := by
  intro tstar t₀ Tmax r ψ X c U₀
  letI := ax.nonempty
  have hΓ := wave.smooth.comp ref.smooth
  have hw := wave.speed.comp ref.smooth
  have hr : ContDiff ℝ ∞ r := planeState_smooth ι l θ hΓ ref.smooth hw
  have htime (s) (hs' : s ∈ Icc t₀ Tmax) : |s - tstar| < 2*ref.r := by
    change tstar - τ ≤ s ∧ s ≤ tstar + τ at hs'
    rw [abs_lt]
    constructor <;> linarith only [hs'.1,hs'.2,hsmall,hτ]
  have coords (s : ℝ) (z : Icc lo up) :
      r (X s z) = profileAt ι f w ref.ξ s (z.val ax.k) := by
    simp only [r,X,planeState,(ax.at_point s z).1,(ax.at_point s z).2,profileAt,Function.comp_apply]
  have fit (s) (hs' : s ∈ Icc t₀ Tmax) (z) :
      r (X s z) ∈ interior K ∧ (r (X s z)).2.1.1 < 1 := by
    rw [coords]
    exact ref.fits _ _ (htime s hs') (ax.reach z)
  have label (s : ℝ) (z : Icc lo up) : |l (X s z)| < 2*ref.r := by
    rw [(ax.at_point s z).2]
    exact ax.reach z
  have href (s : ℝ) (_ : s ∈ Icc t₀ Tmax) (z : Icc lo up) :
      Frozen.LabelReference e t a b r ψ (X s z) :=
    plane_reference hΓ ref.smooth hw ax.frame.2.1 ax.frame.1 ax.fixed ax.time
      (labels := {x : ℝ | |x| < 2*ref.r}) (isOpen_lt continuous_abs continuous_const)
      ref.tangent ref.selected (label s z)
  have rate (s) (_ : s ∈ Icc t₀ Tmax) (z : Icc lo up) :
      let v := (mixed e [t] r (X s z)).2.1.1
      c + c/50 ≤ -v ∧ -v ≤ (1+1/20)*c - c/50 := by
    dsimp only [r]
    rw [plane_rate ι hΓ ref.smooth hw ax.fixed ax.time]
    exact ref.band _ (label s z)
  have hχ := taper_spec ref.width
  have hχc : Continuous ax.cutoff :=
    hχ.1.continuous.comp ((continuous_apply ax.k).comp continuous_subtype_val)
  have one (z : Icc lo up) (hz : |z.val ax.k| ≤ ref.r/2) :
      ax.cutoff z = 1 := hχ.2.2.2.2.1 _ hz
  have low (z : Icc lo up) : ref.lower*(z.val ax.k)^2 ≤ (r (X tstar z)).2.1.1 := by
    rw [coords]
    exact (ref.quadratic _ (ax.reach z)).1
  have nonneg (z : Icc lo up) : 0 ≤ (r (X tstar z)).2.1.1 :=
    (mul_nonneg ref.low.le (sq_nonneg _)).trans (low z)
  obtain ⟨z₀,hz⟩ := ax.center
  have zero : (r (X tstar z₀)).2.1.1 = 0 := by
    refine le_antisymm ?_ (nonneg z₀)
    rw [coords]
    exact (ref.quadratic _ (ax.reach z₀)).2.trans (by rw [hz]; simp)
  have strict (z : Icc lo up) (h : 0 < |z.val ax.k - 0|) :
      0 < (r (X tstar z)).2.1.1 := by
    rw [sub_zero,abs_pos] at h
    exact (mul_pos ref.low (sq_pos_of_ne_zero h)).trans_le (low z)
  have before : t₀ < tstar := sub_lt_self _ hτ
  have past : tstar < Tmax := lt_add_of_pos_right _ hτ
  constructor
  · obtain ⟨N₀,est⟩ := u.moving_box (I := I) (l := l) (A := A) (U₀ := U₀)
      (ax.box (f ∘ ref.ξ) ref.ξ (w ∘ ref.ξ) t₀ Tmax) hs hnorm ax.continuous hχc
      (fun z => hχ.2.2.2.1 _) hd rfl p hv (fun s h z => (fit s h z).1)
      ax.spatial.1 ax.spatial.2 href
      (fun s _ z i => plane_phi_y ref.smooth hw ax.frame.2.2.2 ax.frame.2.2.1 (X s z) i)
      ax.positive ax.full ref.positive (fun s _ z => ax.velocity z s) rate
      (leftBand_measurable _ _) (rightBand_measurable _ _)
      (fun z h => one z (le_of_not_ge (mt (mem_bands_iff _ _ z).mpr h))) hadj l 0
      ax.fixed (fun s _ => by change l (s • e t) = 0; simp [ax.fixed]) ax.read
      (half_pos ref.width) (fun z h => one z (by simpa only [sub_zero] using h))
      (fun z h => by rw [sub_zero]; exact (mem_bands_iff _ _ z).mp h)
      hr (fun s h z => (fit s h z).2) ⟨before.le,past.le⟩ z₀ zero nonneg before strict
    refine ⟨N₀,?_⟩
    intro N hN x k U V Φ Ψ P Q₀ w' pre aux first second cut join
    obtain ⟨ρ,R,δ,hρ,hρc,_,hR,hδ,run⟩ := est N hN w' pre aux first second cut join
    refine ⟨δ,hδ,?_⟩
    intro ξ hx hx' u₁ v₁ u₂ v₂ sol init g entry side s h
    obtain ⟨high,low,_⟩ := run g ξ hx hx' u₁ v₁ u₂ v₂ sol init entry side s h
    change ρ ≤ c/50 at hρc
    have low' : g.low (n+1) ψ s ≤ ξ*(c/100) :=
      low.trans (mul_le_mul_of_nonneg_left (by linarith only [hρc]) hx)
    refine ⟨high.trans ?_,low',?_⟩
    · simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hR hx
    intro z
    let v := g.q (X s z) - r (X s z)
    have close : ‖v‖ ≤ ξ*(c/100) :=
      g.close_value (planePosition_smooth l θ ref.smooth hw) ax.continuous low' z
    have diff : graphJ g.q X s z - (r (X s z)).2.1.1 ≤ ξ*(c/100) :=
      (le_abs_self v.2.1.1).trans ((norm_fst_le v.2.1).trans
        ((norm_fst_le v.2).trans ((norm_snd_le v).trans close)))
    have top := (fit s ⟨h.1,h.2.trans g.time.2⟩ z).2
    have hc : 0 < c := ref.positive
    linarith only [diff,top,hc,mul_le_of_le_one_left (by positivity : 0 ≤ c/100) hx']
  · exact u.moving_contact (I := I) (l := l) (A := A) (U₀ := U₀)
      (ax.box (f ∘ ref.ξ) ref.ξ (w ∘ ref.ξ) t₀ Tmax) hs hnorm ax.continuous hχc
      (fun z => hχ.2.2.2.1 _) hd rfl p hv (fun s h z => (fit s h z).1)
      ax.spatial.1 ax.spatial.2 href
      (fun s _ z i => plane_phi_y ref.smooth hw ax.frame.2.2.2 ax.frame.2.2.1 (X s z) i)
      ax.positive ax.full ref.positive (fun s _ z => ax.velocity z s) rate
      (leftBand_measurable _ _) (rightBand_measurable _ _)
      (fun z h => one z (le_of_not_ge (mt (mem_bands_iff _ _ z).mpr h))) hadj l 0
      ax.fixed (fun s _ => by change l (s • e t) = 0; simp [ax.fixed]) ax.read
      (half_pos ref.width) (fun z h => one z (by simpa only [sub_zero] using h))
      (fun z h => by rw [sub_zero]; exact (mem_bands_iff _ _ z).mp h)
      hr (fun s h z => (fit s h z).2) ⟨before.le,past.le⟩ z₀ zero nonneg before strict
      past p.compact ax.dirs

set_option maxHeartbeats 12000000 in
theorem UniformTest.reference_contact
    (u : UniformTest b S K M H)
    (wave : Datum b A f w x₀)
    (hs : ∀ z ∈ K, ContDiffAt ℝ 1 S z)
    (hnorm : ContDiff ℝ 1 (fun v : E => ‖v‖ ^ 2))
    (hd : 2 ≤ n+1) (p : NormalRows.Region b K W) (hv : Convex ℝ K)
    (hadj : ∀ u ∈ K, ∀ v w, S u ((b.coeff u).M v) w = S u v ((b.coeff u).M w))
    (ref : Reference b f w x₀ K) (ax : Axes e t a y θ l lo up ref.r)
    (τ : ℝ) (hτ : 0 < τ) (hsmall : τ ≤ ref.r) :
    let tstar := Plane.T w x₀
    let t₀ := tstar - τ
    let Tmax := tstar + τ
    let r := planeState ι l θ (f ∘ ref.ξ) ref.ξ (w ∘ ref.ξ)
    let ψ := planePosition l θ ref.ξ (w ∘ ref.ξ)
    let X := ax.point
    let c := ref.c
    let U₀ := f x₀
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {x : I → D} {k : ℕ} {U V : I → D → E} {Φ Ψ : I → D → ℝ} {P Q₀ : I → D → Q ι E}
      (w : Entry.RegularPair e t a y b l A U₀ x k N U V Φ Ψ P Q₀)
      (pre aux : Reg.Region e t (Axes.origin e t) ax.L E k N w.L)
      (first : Reg.MovingRegion pre ax.k) (second : Reg.MovingRegion aux ax.k)
      (cut : D → ℝ), Reg.Handoff pre aux first t₀ cut →
    ∃ ρ δ : ℝ, 0 < ρ ∧ ρ ≤ c/50 ∧ 0 < δ ∧
    ∀ (T : ℝ) (J : ℝ → Icc lo up → ℝ) (ξ : ℝ), t₀ < T → 0 ≤ ξ → ξ ≤ 1 →
    ∀ (u₁ v₁ u₂ v₂ : D → E), Reg.Prepared pre aux ax.k cut U₀ u₁ v₁ u₂ v₂ →
    Reg.mass e t N pre.lo pre.up (Axes.origin e t) ax.L u₁ v₁ 0 ≤ (ξ*δ)^2 →
    ∀ (g : Ico t₀ (min T Tmax) → GraphInterval e t a y b S X r l A U₀ ax.period t₀ Tmax),
    ∀ {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}, PhysicalRun g (n+1) K μ n u₁ u₂ →
    (∀ v, (g v).stop = ↑v) →
    (∀ v : Ico t₀ (min T Tmax), ∀ s ∈ Icc t₀ (v : ℝ), graphJ (g v).q X s = J s) →
    (∀ v, Reg.Matched w first u₁ v₁ X t₀ univ (g v).q r (g v).φ ψ (g v).U ∧
      ∀ s ∈ Icc t₀ (g v).stop,
        Reg.Matched w second u₂ v₂ X s (leftBand ax.k ref.r) (g v).q r (g v).φ ψ (g v).U ∧
        Reg.Matched w second u₂ v₂ X s (rightBand ax.k ref.r) (g v).q r (g v).φ ψ (g v).U) →
    T < Tmax ∧ |T-tstar| ≤ ξ*(ρ/2)/c ∧
    ∃ G : Icc lo up → ℝ, Continuous G ∧ TendstoUniformly J G (𝓝[<] T) ∧ (∀ z, 0 ≤ G z) ∧
      ∃ z, G z = 0 ∧ ∀ s ∈ Ico t₀ T,
        c*(T-s) ≤ leastSpacing J s ∧ leastSpacing J s ≤ J s z ∧
        J s z ≤ ((1+1/20)*c)*(T-s) :=
  (u.reference_estimates (I := I) wave hs hnorm hd p hv hadj ref ax τ hτ hsmall).2

end
end Cusp.StripNorm
