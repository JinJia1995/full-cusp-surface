import FiberMinimum
import FiberCubic
import FiberLocate
import FiberTrace
import PositionLimit

/-!
# Longitudinal shape of the first contact set

Fix a transverse coordinate. The reference has positive second label
derivative near its minimum. The low norm controls the difference of
the two second derivatives on every regular slice. We pass the two
Taylor inequalities to the terminal slice without differentiating a
limit. Integrating the resulting bounds gives the cubic law for position.
-/
namespace Cusp.SimpleWave
open Set Filter Frame Normal Strip
open scoped Topology ContDiff
noncomputable section

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : Symbols ι E} {A : E → E →L[ℝ] E} {f : ℝ → E} {w : ℝ → ℝ}
  {x₀ : ℝ} {K : Set (Q ι E)}

structure ShapeWindow (ref : Reference b f w x₀ K) where
  r : ℝ
  m : ℝ
  M : ℝ
  L : ℝ
  tol : ℝ
  radius : 0 < r
  small : r < ref.r
  lower : 0 < m
  upper : 0 < M
  lip : 0 < L
  positive : 0 < tol
  admissible : ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ tol →
    ξ*(ref.c/20) < ref.lower*r^2 ∧ ξ/100 < r ∧ ξ*(ref.c/100) ≤ m/2
  convex : ∀ s : ℝ, |s-Plane.T w x₀| < r → ∀ p : ℝ, |p| ≤ r →
    m ≤ deriv (deriv (fun a => deriv ref.ξ a + s * deriv (w ∘ ref.ξ) a)) p ∧
    deriv (deriv (fun a => deriv ref.ξ a + s * deriv (w ∘ ref.ξ) a)) p ≤ M
  rate : ∀ p : ℝ, |p| ≤ r →
    |deriv (w ∘ ref.ξ) p - deriv (w ∘ ref.ξ) 0| ≤ L * |p|

theorem Reference.shape_window (ref : Reference b f w x₀ K) (wave : Datum b A f w x₀) :
    Nonempty (ShapeWindow ref) := by
  obtain ⟨r,m,M,L,hr,small,hm,hM,hL,convex,rate⟩ := ref.fiber_window wave
  have hc := ref.positive
  have hl := ref.low
  let tol := min (ref.lower*r^2*10/ref.c) (min r (m/ref.c))
  have ht : 0 < tol := by unfold tol; positivity
  refine ⟨⟨r,m,M,L,tol,hr,small,hm,hM,hL,ht,?_,convex,rate⟩⟩
  intro ξ _ hx
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hx
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h₂
  have hp := mul_pos hl (sq_pos_of_pos hr)
  exact ⟨by linarith only [(le_div_iff₀ hc).mp h₁,hp],
    by linarith only [h₃,hr],by linarith only [(le_div_iff₀ hc).mp h₄,hm]⟩

end
end Cusp.SimpleWave

namespace Cusp.StripNorm
open Set Filter Frame Chain FromGraph Normal SimpleWave Strip
open scoped Topology ContDiff
noncomputable section

variable {ι E κ : Type} {D : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {r : D → Q ι E}
  {θ l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E} {U₀ : E}
  {t₀ T Tmax ξ : ℝ} {n : ℕ} {lo up : Point n}
  {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ} {K : Set (Q ι E)}
  {ref : Reference b f w x₀ K} {ax : Axes e t a y θ l lo up ref.r}

/-- The constants are independent of the transverse coordinate and the
perturbation. A line is tested only if its limiting spacing has a zero. -/
def Longitudinal (ax : Axes e t a y θ l lo up ref.r) (win : ShapeWindow ref)
    (ξ : ℝ) (G P : Icc lo up → ℝ) : Prop :=
  ∀ z, G z = 0 →
    let u := z.val ax.k
    |u| < win.r ∧ |u| ≤ ((ref.c+win.L)/(100*ref.lower))*ξ ∧
    ∀ p ∈ Icc (-win.r) win.r, let z' := ax.withLabel z p
      let c := win.m/2/2
      let C := (win.M+win.m/2)/2
      c*(p-u)^2 ≤ G z' ∧ G z' ≤ C*(p-u)^2 ∧
      c/3*|p-u|^3 ≤ |P z'-P z| ∧ |P z'-P z| ≤ C/3*|p-u|^3

set_option maxHeartbeats 7500000 in
theorem Realizes.longitudinal (ax : Axes e t a y θ l lo up ref.r)
    (wave : Datum b A f w x₀) (win : ShapeWindow ref)
    (hr : r = planeState ι l θ (f ∘ ref.ξ) ref.ξ (w ∘ ref.ξ))
    {h : ∀ v : Ico t₀ (min T Tmax), SliceData e t a y b S ax.point r θ l A U₀ ax.period t₀ v}
    {g : Ico t₀ (min T Tmax) → GraphInterval e t a y b S ax.point r l A U₀ ax.period t₀ Tmax}
    (ok : ∀ v, Realizes (h v) (g v))
    (hT : t₀ < T) (late : T < Tmax) (time : |T-Plane.T w x₀| ≤ ξ/100)
    (hx : 0 ≤ ξ) (tiny : ξ ≤ win.tol)
    (low : ∀ v : Ico t₀ (min T Tmax),
      (g v).low (n+1) (planePosition l θ ref.ξ (w ∘ ref.ξ)) v ≤ ξ*(ref.c/100))
    {G P : Icc lo up → ℝ}
    (hn : ∀ z, 0 ≤ G z)
    (jlim : TendstoUniformly (fun v => graphJ (g v).q ax.point v) G atTop)
    (plim : TendstoUniformly (fun v z => (g v).φ (ax.point v z)) P atTop)
    [NeBot (atTop : Filter (Ico t₀ (min T Tmax)))] :
    Longitudinal ax win ξ G P := by
  intro z zero
  let u := z.val ax.k
  let W := Ico t₀ (min T Tmax)
  let R := fun (s x : ℝ) => deriv ref.ξ x + s * deriv (w ∘ ref.ξ) x
  let F := fun p => G (ax.withLabel z p)
  let H := fun p => P (ax.withLabel z p)
  let E₀ := fun (v : W) j => (g v).fiberJet v z j
  let J := fun (v : W) (x : ℝ) => ((g v).q (ax.labelLine v z x)).2.1.1
  let φ := fun (v : W) (x : ℝ) => (g v).φ (ax.labelLine v z x)
  have hψ := planePosition_smooth l θ ref.smooth (wave.speed.comp ref.smooth)
  have approach := contact_approach hT late
  have toward : Tendsto (fun v : W => (v : ℝ)) atTop (𝓝 T) :=
    approach.mono_right nhdsWithin_le_nhds
  have mem : u ∈ Icc (-ref.r) ref.r := ax.label_mem z
  have inc : Icc (-win.r) win.r ⊆ Icc (-ref.r) ref.r :=
    Icc_subset_Icc (neg_le_neg win.small.le) win.small.le
  have origin : (0:ℝ) ∈ Icc (-ref.r) ref.r := ⟨neg_nonpos.mpr ref.width.le,ref.width.le⟩
  have feq : F u = 0 := by simp only [F,u,ax.withLabel_self,zero]
  have ident (v : W) : J v = fun x => E₀ v [] x + R v x :=
    funext fun x => ((g v).line_value hr v z x).symm
  have jconv (p) (hp : p ∈ Icc (-ref.r) ref.r) :
      Tendsto (fun v => J v p) atTop (𝓝 (F p)) := by
    simpa only [J,F,graphJ,ax.point_withLabel _ z hp] using jlim.tendsto_at (ax.withLabel z p)
  have econv (p) (hp : p ∈ Icc (-ref.r) ref.r) :
      Tendsto (fun v => E₀ v [] p) atTop (𝓝 (F p - R T p)) := by
    have hR : Tendsto (fun v : W => R v p) atTop (𝓝 (R T p)) :=
      tendsto_const_nhds.add (toward.mul_const _)
    have hh := (jconv p hp).sub hR
    simpa only [ident,add_sub_cancel_right] using hh
  obtain ⟨size,short,loss⟩ := win.admissible ξ hx tiny
  have close (p) (hp : p ∈ Icc (-ref.r) ref.r) : |F p - R T p| ≤ ξ*(ref.c/100) :=
    le_of_tendsto (econv p hp).abs (Eventually.of_forall fun v =>
      (g v).fiberJet_le hψ (low v) z [] (by simp) hp)
  have tilt (p) (hp : p ∈ Icc (-ref.r) ref.r) :
      |(F p - R T p) - (F 0 - R T 0)| ≤ ξ*(ref.c/100)*|p| :=
    le_of_tendsto ((econv p hp).sub (econv 0 origin)).abs (Eventually.of_forall fun v =>
      (g v).line_tilt hψ (low v) z hp)
  obtain ⟨inside,location⟩ :=
    ref.locate win.radius win.lip hx size time win.rate close tilt (hn _) mem feq
  have eventuallyNear : ∀ᶠ v : W in atTop, |(v:ℝ)-Plane.T w x₀| < win.r :=
    (toward.sub_const _).abs.eventually (gt_mem_nhds (time.trans_lt short))
  have regular (v : W) : ContDiff ℝ ∞ (R v) :=
    (contDiff_infty_iff_deriv.mp ref.smooth).2.add
      (contDiff_const.mul (contDiff_infty_iff_deriv.mp (wave.speed.comp ref.smooth)).2)
  let J₁ := fun (v : W) p => E₀ v [a] p + deriv (R v) p
  let J₂ := fun (v : W) p => E₀ v [a,a] p + deriv (deriv (R v)) p
  have bounds : ∀ᶠ v : W in atTop, ∀ p ∈ Icc (-win.r) win.r,
      HasDerivAt (J v) (J₁ v p) p ∧ HasDerivAt (J₁ v) (J₂ v p) p ∧
      win.m/2 ≤ J₂ v p ∧ J₂ v p ≤ win.M+win.m/2 := by
    filter_upwards [eventuallyNear] with v hv
    intro p hp
    obtain ⟨d₁,d₂⟩ := contDiff_infty_iff_deriv.mp (regular v)
    refine ⟨?_,?_,?_⟩
    · rw [ident]
      exact ((g v).fiberJet_deriv v z [] p).add (d₁ p).hasDerivAt
    · exact ((g v).fiberJet_deriv v z [a] p).add
        (((contDiff_infty_iff_deriv.mp d₂).1 p).hasDerivAt)
    · have bd : |E₀ v [a,a] p| ≤ win.m/2 :=
        ((g v).fiberJet_le hψ (low v) z [a,a] (by simp) (inc hp)).trans loss
      have refbd : win.m ≤ deriv (deriv (R v)) p ∧ deriv (deriv (R v)) p ≤ win.M :=
        win.convex v hv p (abs_le.mpr hp)
      unfold J₂
      constructor <;> linarith only [refbd.1,refbd.2,(abs_le.mp bd).1,(abs_le.mp bd).2]
  have quadratic := fiber_minimum inside feq (fun _ _ => hn _)
    (fun x hx' => jconv x (inc hx')) (half_pos win.lower) bounds
  have poslim (p) (hp : p ∈ Icc (-win.r) win.r) :
      Tendsto (fun v => φ v p) atTop (𝓝 (H p)) := by
    simpa only [φ,H,ax.point_withLabel _ z (inc hp)] using plim.tendsto_at (ax.withLabel z p)
  have uniform (ε : ℝ) (he : 0 < ε) : ∀ᶠ v in atTop,
      ∀ p ∈ Icc (-win.r) win.r, |J v p - F p| < ε := by
    filter_upwards [Metric.tendstoUniformly_iff.mp jlim ε he] with v hv
    intro p hp
    have step := hv (ax.withLabel z p)
    rw [dist_comm,Real.dist_eq,graphJ,ax.point_withLabel _ z (inc hp)] at step
    exact step
  have derivative : ∀ᶠ v in atTop, ∀ p ∈ Icc (-win.r) win.r, HasDerivAt (φ v) (J v p) p := by
    exact Eventually.of_forall fun v p hp => (g v).fiber_position_deriv
      ⟨v.property.1,(ok v).stop.ge⟩ z (inc hp)
  have cubic := fiber_cubic inside (half_pos (half_pos win.lower)) poslim uniform derivative quadratic
  refine ⟨inside,location,?_⟩
  intro p hp
  have hpos : H u = P z := by simp only [H,u,ax.withLabel_self]
  have h₃ := cubic p hp
  rw [hpos] at h₃
  exact ⟨(quadratic p hp).1,(quadratic p hp).2,h₃⟩

end
end Cusp.StripNorm
