import OuterProfile
import GlobalTube
import SlabFlow

/-!
# Propagation of the exterior trace

Fix a point whose longitudinal distance from the center is greater
than the cutoff radius plus the distance traveled since the restart.
The excess gives room for a comparison band wholly in the exterior.
Compactness of the label interval supplies one neighborhood in time
on which this argument works for every trajectory in the interval.
-/
namespace Cusp.Reg
open Set Filter Frame Normal SimpleWave Strip
open scoped ContDiff Topology

variable {D : Type*} {ι κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R : ℝ}
  {b : Symbols ι E} {A : E → E →L[ℝ] E}
  {ax : Axes e t a y θ l lo up R}
  {aux : Region e t (Axes.origin e t) ax.L E k N L}
  {ν : ℝ} {V : D → E} {f : ℝ → E} {w : ℝ → ℝ}
  {x₀ : ℝ} {K : Set (Q ι E)} {ref : Reference b f w x₀ K}

theorem outer_gap (ref : Reference b f w x₀ K) (wave : Datum b A f w x₀)
    {s c i j p d : ℝ}
    (gap : ∀ u ∈ Icc i j, d + ν*|s-c| < |ref.track s u-p|) :
    ∀ᶠ v in 𝓝 s, ∀ u ∈ Icc i j, d + ν*|v-c| < |ref.track v u-p| := by
  have travel : Continuous (fun z : ℝ × ℝ => d + ν*|z.1-c|) :=
    continuous_const.add (continuous_const.mul (continuous_fst.sub continuous_const).abs)
  have pos : Continuous (fun z : ℝ × ℝ => ref.track z.1 z.2) :=
    (ref.smooth.continuous.comp continuous_snd).add
      (continuous_fst.mul ((wave.speed.comp ref.smooth).continuous.comp continuous_snd))
  have space : Continuous (fun z : ℝ × ℝ => |ref.track z.1 z.2-p|) :=
    (pos.sub continuous_const).abs
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro u hu
  exact (travel.continuousAt (x := (s,u))).eventually_lt space.continuousAt (gap u hu)

variable [DecidableEq κ] [Fintype κ]

/-- Only points of the comparison band need to solve the exterior
equation. The band may extend backwards from the restart time. -/
theorem Geometry.exterior_agree (geo : Geometry ax aux b A ν)
    {c s r T σ p d : ℝ} {O : D → E} (sol : Tube ax aux s r V)
    (order : s < r) (hc : c ∈ Icc s r) (hcσ : |c-T| ≤ σ)
    (sm : ContDiff ℝ ∞ O)
    (planar : ∀ x y, θ x = θ y → l x = l y → O x = O y)
    (phys : ∀ z, |θ z-T| ≤ σ → d ≤ |l z-p| → aux.Physical O z)
    (same : ∀ z, θ z = c → d ≤ |l z-p| → V z = O z)
    (x : D) (hx : θ x ∈ Icc s r) (hxσ : |θ x-T| ≤ σ)
    (wide : d + ν*|θ x-c| < |l x-p|) : V x = O x := by
  let η := |l x-p| - (d + ν*|θ x-c|)
  have pos : 0 < η := sub_pos.mpr wide
  have exterior (z : D) (hz : |l z-l x| ≤ ν*|θ x-c|+η) : d ≤ |l z-p| := by
    have tri := abs_sub_le (l x) (l z) p
    rw [abs_sub_comm (l x) (l z)] at tri
    unfold η at hz
    linarith only [hz,tri]
  have per (i : ι) : Function.Periodic O (ax.period i) := by
    intro z
    apply planar
    · rw [map_add,(ax.common_period i).1,add_zero]
    · rw [map_add,(ax.common_period i).2,add_zero]
  refine propagate_band ax aux.zeroOrder aux.chart.normal geo.speed geo.nonneg geo.span
    sol.smooth sm sol.per per order hc x hx pos ?_ ?_ ?_
  · intro z htime _
    exact sol.phys z ⟨(le_min hc.1 hx.1).trans htime.1,htime.2.trans (max_le hc.2 hx.2)⟩
  · intro z htime hz
    apply phys z _ (exterior z hz)
    obtain ⟨cl,cr⟩ := abs_le.mp hcσ
    obtain ⟨xl,xr⟩ := abs_le.mp hxσ
    have low : T-σ ≤ min c (θ x) := le_min (by linarith only [cl]) (by linarith only [xl])
    have high : max c (θ x) ≤ T+σ := max_le (by linarith only [cr]) (by linarith only [xr])
    rw [abs_le]
    exact ⟨by linarith only [low,htime.1],by linarith only [high,htime.2]⟩
  · intro z ht hz
    exact same z ht (exterior z hz)

local notation "T₀" => Plane.T w x₀
local notation "p₀" => ref.track T₀ 0

/-- The restarted solution agrees with the prescribed plane wave
along each separated trajectory, uniformly for nearby times. -/
theorem Geometry.outer_transfer (geo : Geometry ax aux b A ν) (wave : Datum b A f w x₀)
    {α d τ σ ε : ℝ} (ha : 0 < α) (upper : ∀ q, α * deriv w q ≤ 1)
    (hd : 0 < d) (h0 : T₀-τ ∈ Ico 0 T₀) (range : ∀ q, f q ∈ aux.sys.W)
    (O : D → E) (sm : ContDiff ℝ ∞ O)
    (planar : ∀ x y, θ x = θ y → l x = l y → O x = O y)
    (valid : ∀ x, |θ x-T₀| ≤ σ → d ≤ |l x-Plane.X w T₀ x₀| →
      (∃ q, O x = f q) ∧
      (∀ q, Plane.X w (θ x) q = l x → O x = f q) ∧
      ∀ {k N : ℕ} {B : ℝ} {o : ℝ → D} {L : Point n →L[ℝ] D}
        (region : Region e t o L E k N B),
        region.Compatible a y b A → Solves e t region.dir region.C O x)
    (short : τ < σ) (sol : Tube ax aux (T₀-τ-ε) (T₀+τ+ε) V) (he : 0 < ε)
    (trace : ∀ x, θ x = T₀-τ →
      V x = modify (restartCut l p₀ d) (f x₀) (f ∘ preLabel w x₀ α (T₀-τ) θ l) x)
    (s : ℝ) (hs : s ∈ Icc (T₀-τ) (T₀+τ)) (travel : ν*(s-(T₀-τ)) ≤ d)
    (i j : ℝ) (far : ∀ u ∈ Icc i j, 3*d ≤ |ref.track s u-p₀|) :
    ref.TrackTrace θ l V s i j := by
  have center : p₀ = Plane.X w T₀ x₀ := by
    simp only [Reference.track,Function.comp_apply,ref.center,Plane.X]
  rw [← center] at valid
  have hτ : 0 < τ := by linarith only [h0.2]
  have order : T₀-τ-ε < T₀+τ+ε := by linarith only [he,hτ]
  have inside : T₀-τ ∈ Icc (T₀-τ-ε) (T₀+τ+ε) :=
    ⟨by linarith only [he],by linarith only [he,hτ]⟩
  have start : |T₀-τ-T₀| ≤ σ := by
    rw [abs_le]
    constructor <;> linarith only [short,hτ]
  have phys (z : D) (ht : |θ z-T₀| ≤ σ) (hz : d ≤ |l z-p₀|) :
      aux.Physical O z := by
    obtain ⟨⟨q,hq⟩,_,law⟩ := valid z ht hz
    exact ⟨hq.symm ▸ range q,law aux geo.law⟩
  have same (z : D) (ht : θ z = T₀-τ) (hz : d ≤ |l z-p₀|) : V z = O z := by
    have time : |θ z-T₀| ≤ σ := by rw [ht]; exact start
    have hz₀ : θ z ∈ Icc 0 (T₀-τ) := ht.symm ▸ right_mem_Icc.mpr h0.1
    have inv := (preLabel_germ θ l wave.compression ha upper h0 hz₀).eq_of_nhds
    rw [trace z ht,modify_one _ _ (restartCut_one hd hz)]
    exact ((valid z time hz).2.1 _ inv).symm
  have gap : ∀ u ∈ Icc i j, d + ν*|s-(T₀-τ)| < |ref.track s u-p₀| := by
    rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
    intro u hu
    linarith only [far u hu,travel,hd]
  have near : s ∈ Ioo (T₀-τ-ε) (T₀+τ+ε) :=
    ⟨by linarith only [he,hs.1],by linarith only [he,hs.2]⟩
  have close : s ∈ Ioo (T₀-σ) (T₀+σ) :=
    ⟨by linarith only [short,hs.1],by linarith only [short,hs.2]⟩
  filter_upwards [isOpen_Ioo.mem_nhds near,isOpen_Ioo.mem_nhds close,outer_gap ref wave gap]
    with v hv hσ sep
  intro u hu x ht hx
  have slab : θ x ∈ Icc (T₀-τ-ε) (T₀+τ+ε) := ht.symm ▸ Ioo_subset_Icc_self hv
  have time : |θ x-T₀| ≤ σ := by
    rw [ht,abs_le]
    constructor <;> linarith only [hσ.1,hσ.2]
  have wide : d + ν*|θ x-(T₀-τ)| < |l x-p₀| := by
    rw [ht,hx]
    exact sep u hu
  have away : d ≤ |l x-p₀| :=
    (le_add_of_nonneg_right (mul_nonneg geo.nonneg (abs_nonneg _))).trans wide.le
  rw [geo.exterior_agree sol order inside start sm planar phys same x slab time wide]
  apply (valid x time away).2.1
  rw [ht,hx]
  rfl

end Cusp.Reg
