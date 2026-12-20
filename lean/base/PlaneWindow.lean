import PlaneDatum
import PlaneInvert
import PlaneMinimum
import PlaneLift

/-!
# A comparison window determined by the plane datum

The inverse of the initial label and the comparison scale are chosen
before the perturbation. All estimates on the label interval hold on
a slightly larger open interval. The time window can later be shortened
without changing the label interval.
-/
namespace Cusp.SimpleWave
open Filter Set Frame Normal
open scoped Topology ContDiff
noncomputable section

variable {ι : Type} {E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : Symbols ι E} {A : E → E →L[ℝ] E} {f : ℝ → E} {w : ℝ → ℝ}
  {x₀ : ℝ} {K : Set (Q ι E)}

def profileAt (ι : Type) (f : ℝ → E) (w ξ : ℝ → ℝ) (s a : ℝ) : Q ι E :=
  (f (ξ a),(deriv ξ a + s * deriv (w ∘ ξ) a,0),0,0)

structure Reference (b : Symbols ι E) (f : ℝ → E) (w : ℝ → ℝ)
    (x₀ : ℝ) (K : Set (Q ι E)) where
  ξ : ℝ → ℝ
  c : ℝ
  r : ℝ
  lower : ℝ
  upper : ℝ
  smooth : ContDiff ℝ ∞ ξ
  center : ξ 0 = x₀
  inverse : ∀ᶠ x in 𝓝 x₀, ξ (stateLabel b f x₀ x) = x
  positive : 0 < c
  width : 0 < r
  time : r < Plane.T w x₀
  low : 0 < lower
  high : 0 < upper
  label : ∀ a, |a| < 2*r → stateLabel b f x₀ (ξ a) = a
  slope : ∀ a, |a| < 2*r → 0 < deriv ξ a
  tangent : ∀ a, |a| < 2*r → deriv (f ∘ ξ) a = b.R (f (ξ a),0)
  selected : ∀ a, |a| < 2*r → w (ξ a) = b.Λ (f (ξ a),0)
  band : ∀ a, |a| < 2*r → c + c/50 ≤ -deriv (w ∘ ξ) a ∧
    -deriv (w ∘ ξ) a ≤ (1+1/20)*c - c/50
  quadratic : ∀ a, |a| < 2*r →
    let j := deriv ξ a + Plane.T w x₀ * deriv (w ∘ ξ) a
    lower * a^2 ≤ j ∧ j ≤ upper * a^2
  fits : ∀ s a, |s - Plane.T w x₀| < 2*r → |a| < 2*r →
    profileAt ι f w ξ s a ∈ interior K ∧ (profileAt ι f w ξ s a).2.1.1 < 1

theorem small_rectangle {T : ℝ} {P : ℝ → Prop} {R : ℝ → ℝ → Prop}
    (ht : 0 < T) (hp : ∀ᶠ a in 𝓝 (0:ℝ), P a)
    (hr : ∀ᶠ x in 𝓝 (T,(0:ℝ)), R x.1 x.2) :
    ∃ r : ℝ, 0 < r ∧ r < T ∧ (∀ a, |a| < 2*r → P a) ∧
      ∀ s a, |s-T| < 2*r → |a| < 2*r → R s a := by
  obtain ⟨u,hu,one⟩ := Metric.eventually_nhds_iff.mp hp
  obtain ⟨v,hv,two⟩ := Metric.eventually_nhds_iff.mp hr
  let m := min T (min u v)
  have hm : 0 < m := lt_min ht (lt_min hu hv)
  have ht' : m ≤ T := min_le_left _ _
  have hu' : m ≤ u := (min_le_right _ _).trans (min_le_left _ _)
  have hv' : m ≤ v := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨m/3,by positivity,by linarith,?_,?_⟩
  · intro a ha
    exact one (by rw [Real.dist_eq,sub_zero]; linarith)
  · intro s a hs ha
    apply two (y := (s,a))
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero]
    constructor <;> linarith

theorem Datum.window (p : Datum b A f w x₀)
    (room : (f x₀, (0,0), 0, 0) ∈ interior K) :
    Nonempty (Reference b f w x₀ K) := by
  have hf : ContDiff ℝ ∞ (stateLabel b f x₀) :=
    b.ℓ.contDiff.comp (p.smooth.sub contDiff_const)
  obtain ⟨ξ,hξ,center,inv,back⟩ := invert_label hf
    (by simp [stateLabel]) p.label_pos
  have pos := inv.self_of_nhds.2.2
  obtain ⟨c,hc,band⟩ := p.compression_band hξ center pos
  obtain ⟨zero,_,_,_,d,D,hd,hD,hj⟩ :=
    terminal_of_compression p.speed hξ center pos p.compression
  let F := Function.uncurry (profileAt ι f w ξ)
  let z := (Plane.T w x₀,(0:ℝ))
  have cont : Continuous F := by
    have h₁ := (hξ.continuous_deriv (by simp)).comp
      (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
    have h₂ := ((p.speed.comp hξ).continuous_deriv (by simp)).comp
      (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
    exact ((p.smooth.comp hξ).continuous.comp continuous_snd).prodMk
      (((h₁.add (continuous_fst.mul h₂)).prodMk continuous_const).prodMk continuous_const)
  have at_center : F z = (f x₀, (0,0), 0, 0) := by
    change (f (ξ 0),(deriv ξ 0 + Plane.T w x₀ * deriv (w ∘ ξ) 0,0),0,0) = _
    change deriv ξ 0 + Plane.T w x₀ * deriv (w ∘ ξ) 0 = 0 at zero
    rw [center,zero]
  have fit : ∀ᶠ x in 𝓝 z, F x ∈ interior K ∧ (F x).2.1.1 < 1 :=
    ((cont.tendsto z).eventually (isOpen_interior.mem_nhds
      (show F z ∈ interior K by rwa [at_center]))).and
      ((cont.snd.fst.fst.tendsto z).eventually
        (gt_mem_nhds (show (F z).2.1.1 < 1 by rw [at_center]; exact zero_lt_one)))
  obtain ⟨r,hr,ht,hlocal,hfit⟩ := small_rectangle
    (R := fun s a => F (s,a) ∈ interior K ∧ (F (s,a)).2.1.1 < 1)
    p.compression.time_pos (((p.in_level hξ center inv).and band).and hj) fit
  exact ⟨⟨ξ,c,r,d,D,hξ,center,back,hc,hr,ht,hd,hD,
    fun a ha => (hlocal a ha).1.1.1,fun a ha => (hlocal a ha).1.1.2.1,
    fun a ha => (hlocal a ha).1.1.2.2.1,fun a ha => (hlocal a ha).1.1.2.2.2,
    fun a ha => (hlocal a ha).1.2,fun a ha => (hlocal a ha).2,hfit⟩⟩

omit [Fintype ι] in
theorem Reference.spacing (p : Reference b f w x₀ K) {a s : ℝ}
    (ha : |a| < 2*p.r) (hs : s ≤ Plane.T w x₀) :
    p.lower*a^2 + p.c*(Plane.T w x₀-s) ≤ (profileAt ι f w p.ξ s a).2.1.1 ∧
    (profileAt ι f w p.ξ s a).2.1.1 ≤ p.upper*a^2 + ((1+1/20)*p.c)*(Plane.T w x₀-s) := by
  obtain ⟨hl,hu⟩ := p.quadratic a ha
  obtain ⟨d₁,d₂⟩ := p.band a ha
  have lo := mul_le_mul_of_nonneg_right
    (show p.c ≤ -deriv (w ∘ p.ξ) a by linarith only [d₁,p.positive]) (sub_nonneg.mpr hs)
  have up := mul_le_mul_of_nonneg_right
    (show -deriv (w ∘ p.ξ) a ≤ (1+1/20)*p.c by linarith only [d₂,p.positive]) (sub_nonneg.mpr hs)
  simp only [profileAt]
  constructor
  · linarith only [hl,lo]
  · linarith only [hu,up]

end
end Cusp.SimpleWave
