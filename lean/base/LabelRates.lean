import PlaneContact
import GraphRate

/-!
# Time decay of the spacing at every label

Fix the earlier time and the label. On each longer regular interval
the low norm controls the compression rate. Apply the two affine bounds
there and let the later time approach first contact. The limiting spacing
remains in both bounds, including on fibers away from contact.
-/
namespace Cusp.StripNorm
open Set Filter Frame Chain Strip SimpleWave
open scoped Topology ContDiff

variable {ι E κ : Type} {D : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Fintype κ] [DecidableEq κ] {e : κ → D} {t a : κ} {y : ι → κ} {b : Normal.Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {θ l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E}
  {U₀ : E} {K : Set (Q ι E)} {r : D → Q ι E} {t₀ T Tmax : ℝ}
  {n : ℕ} {lo up : Point n} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ref : Reference b f w x₀ K} {J : ℝ → Icc lo up → ℝ} {G : Icc lo up → ℝ}

set_option maxHeartbeats 2400000 in
theorem Realizes.all_rates (ax : Axes e t a y θ l lo up ref.r)
    (wave : Datum b A f w x₀)
    (hr : r = planeState ι l θ (f ∘ ref.ξ) ref.ξ (w ∘ ref.ξ))
    {h : ∀ v : Ico t₀ (min T Tmax), SliceData e t a y b S ax.point r θ l A U₀ ax.period t₀ v}
    {g : Ico t₀ (min T Tmax) → GraphInterval e t a y b S ax.point r l A U₀ ax.period t₀ Tmax}
    (ok : ∀ v, Realizes (h v) (g v))
    (agree : ∀ v : Ico t₀ (min T Tmax), ∀ s ∈ Icc t₀ (v : ℝ), graphJ (g v).q ax.point s = J s)
    (late : T < Tmax)
    (low : ∀ v : Ico t₀ (min T Tmax), ∀ s ∈ Icc t₀ (v : ℝ),
      (g v).low (n+1) (planePosition l θ ref.ξ (w ∘ ref.ξ)) s ≤ ref.c/50)
    (lim : TendstoUniformly J G (𝓝[<] T)) :
    ∀ s ∈ Ico t₀ T, ∀ z,
      G z + ref.c*(T-s) ≤ J s z ∧ J s z ≤ G z + ((1+1/20)*ref.c)*(T-s) := by
  letI := ax.nonempty
  have hw := wave.speed.comp ref.smooth
  have hψ := planePosition_smooth l θ ref.smooth hw
  have rate (u : ℝ) (z : Icc lo up) :
      let v := (mixed e [t] r (ax.point u z)).2.1.1
      ref.c + ref.c/50 ≤ -v ∧ -v ≤ (1+1/20)*ref.c - ref.c/50 := by
    dsimp only
    rw [hr,plane_rate ι (wave.smooth.comp ref.smooth) ref.smooth hw ax.fixed ax.time,
      (ax.at_point u z).2]
    exact ref.band _ (ax.reach z)
  intro s hs z
  have compare (u : ℝ) (hu : u ∈ Ioo s T) :
      J u z + ref.c*(u-s) ≤ J s z ∧ J s z ≤ J u z + ((1+1/20)*ref.c)*(u-s) := by
    let v : Ico t₀ (min T Tmax) :=
      ⟨u,hs.1.trans hu.1.le,lt_min hu.2 (hu.2.trans late)⟩
    have motion := graph_motion (e := e) (t := t) (t₀ := s) (t₁ := (g v).stop)
      ((g v).initial z).graph ax.continuous (fun p _ x => ax.velocity x p)
    rw [(ok v).stop] at motion
    have comp : Formation.Compression (graphJ (g v).q ax.point) s u ref.c ((1+1/20)*ref.c) := by
      refine ⟨hu.1,ref.positive,by linarith only [ref.positive],?_,?_⟩
      · intro x
        exact (motion.joint.comp (continuous_id.prodMk (continuous_const (y := x)))).continuousOn
      · intro x p hp
        have hlow := low v p ⟨hs.1.trans hp.1,hp.2.le⟩
        exact ⟨_,(motion.deriv p hp x).hasDerivWithinAt,
          (g v).compression hψ ax.continuous hlow (rate p) x⟩
    rw [← agree v u ⟨v.property.1,le_rfl⟩,← agree v s ⟨hs.1,hu.1.le⟩]
    exact Formation.spacing_at comp z
  have ht : Tendsto (fun v => v-s) (𝓝[<] T) (𝓝 (T-s)) :=
    (continuous_id.sub continuous_const).continuousAt.continuousWithinAt
  constructor
  · apply le_of_tendsto ((lim.tendsto_at z).add (ht.const_mul ref.c))
    filter_upwards [Ioo_mem_nhdsLT hs.2] with u hu using (compare u hu).1
  · apply ge_of_tendsto ((lim.tendsto_at z).add (ht.const_mul ((1+1/20)*ref.c)))
    filter_upwards [Ioo_mem_nhdsLT hs.2] with u hu using (compare u hu).2

end Cusp.StripNorm
