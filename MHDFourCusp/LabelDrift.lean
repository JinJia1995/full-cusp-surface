import MHDFourCusp.MixedTheorem

/-!
# Variation of the label derivatives of the spacing rate

For the comparison with the initial section split Jₜ = g v + E. The
weak part E is already O(ε³), and we only use its size at the two ends.
For the principal part, both terms of (g v)ₜ are O(ε⁴), also after
differentiating in the label. Thus it changes by O(ε³) on the long
interval. We can use the same integral comparison for v.
-/
set_option autoImplicit false
namespace MHDFourCusp.Mixed
open Set Filter Topology MHD MHD.PlaneEquations
open PlaneFlow (Below)
open PlaneRays (Background Entrance X α event)
open scoped ContDiff
noncomputable section

variable {c : Parameters} {k : ℕ}

def main (s : Site c) (z : Point) := genuine c.i (s.V z) * s.v z
def tail (s : Site c) (z : Point) := time s.J z - main s z

theorem Cell.drift (h : Cell c k 0) :
    Box k 0 (Site.η (c := c)) tail ∧
    Box k 0 (fun s : Site c => s.ε*s.η) (fun s => time (main s)) ∧
    Box k 0 (fun s : Site c => s.ε*s.η) (fun s => time s.v) := by
  have hg (j) : PureTime.SmoothState (fun u => speedDerivative c.i u j) :=
    fun _ hu => speedDerivative_smooth _ _ hu
  have h₁ := h.strong.J.left (Box.sum Site.η_nonneg
    (fun j => (h.reg.coeff (hg j)).left (h.reg.waves j)))
  have hv : Box k 0 (fun s : Site c => s.ε*s.η) (fun s => time s.v) := by
    simpa only [one_mul] using (h.reg.strong_time h.strong).2
  refine ⟨h₁.congr ?_,?_,hv⟩
  · intro s
    filter_upwards [s.input.j_equation] with z hz
    unfold tail time
    rw [show Commuted.D (1,0) s.J z = s.input.jSource z from hz]
    exact (add_sub_cancel_left (main s z)
      (s.J z * ∑ j, Site.val (fun u => speedDerivative c.i u j) s z * Site.W j s z)).symm
  · have hb := (h.reg.coeff (hg c.i)).left hv
    have hd := h.amplitude.mul (h.reg.state_time (hg c.i))
    apply (hb.add hd).congr
    intro s
    have a : Local (Site.val (genuine c.i) s) (pt s) := s.smooth_val (hg c.i)
    have b := s.smooth_v
    unfold Local at a b
    filter_upwards [a,b] with z ha hv'
    have hh := ((ha.differentiableAt (by simp)).hasFDerivAt.mul
      (hv'.differentiableAt (by simp)).hasFDerivAt).fderiv
    show _ = Commuted.D (1,0) (fun x => Site.val (genuine c.i) s x * s.v x) z
    unfold Commuted.D
    rw [hh]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    rfl

theorem Site.main_smooth (s : Site c) : Local (main s) (pt s) := by
  have a : Local (Site.val (genuine c.i) s) (pt s) :=
    s.smooth_val (fun _ hu => speedDerivative_smooth c.i c.i hu)
  have b := s.smooth_v
  unfold Local at *
  filter_upwards [a,b] with z ha hb
  exact ha.mul hb

/-- Changing the sample time leaves the underlying function unchanged.
This lets us use a single mixed bound along the entire ray. -/
theorem box_integrate {f : Obs (Site c)}
    (move : ∀ (s : Site c) y (hy : y ∈ Icc s.r s.t), f (s.move hy) = f s)
    (hf : ∀ s, Local (f s) (pt s))
    (hb : Box k 0 (fun s => s.ε*s.η) (fun s => time (f s))) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s, |label k (f s) (pt s) - label k (f s) (s.r,s.a)| ≤ D*s.η := by
  obtain ⟨C,hc,ht⟩ := hb.top
  refine ⟨C*c.L,mul_nonneg hc c.length,?_⟩
  intro s
  have hs (y) (hy : y ∈ Icc s.r s.t) : Local (f s) (y,s.a) := by
    rw [←move s y hy]
    exact hf (s.move hy)
  have hd (y) (hy : y ∈ Ico s.r s.t) :
      ‖fderiv ℝ (label k (f s)) (y,s.a) (1,0)‖ ≤ C*(s.ε*s.η) := by
    have h := Ico_subset_Icc_self hy
    have hw := ht (s.move h)
    rw [move s y h,part,Commuted.T_zero] at hw
    rw [Real.norm_eq_abs]
    change |time (label k (f s)) (y,s.a)| ≤ _
    rw [(commute (hs _ h) k).eq_of_nhds]
    exact hw
  have h := StrongEstimate.along_label
    (fun y hy => (((hs y hy).labels k).here.differentiableAt (by simp))) hd s.here
  rw [Real.norm_eq_abs] at h
  have ha := (le_div_iff₀ s.pos).mp ((sub_le_sub_right s.here.2 s.r).trans s.length)
  refine h.trans ?_
  calc
    _ = C*((s.y-s.r)*s.ε)*s.η := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hc) s.η_nonneg


theorem label_sub {f g : Scalar} {z : Point} (hf : Local f z) (hg : Local g z) (k : ℕ) :
    label k (fun y => f y - g y) z = label k f z - label k g z := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    have he : Commuted.L (fun y => f y - g y) =ᶠ[𝓝 z] fun y => Commuted.L f y - Commuted.L g y := by
      unfold Local at *
      filter_upwards [hf,hg] with y hy hy'
      unfold Commuted.L Commuted.D
      rw [fderiv_sub (hy.differentiableAt (by simp)) (hy'.differentiableAt (by simp))]
      rfl
    rw [label_succ,label_succ k f,label_succ k g,(label_congr k he).eq_of_nhds]
    exact ih (hf.deriv _) (hg.deriv _)

theorem Cell.change (h : Cell c k 0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s : Site c,
      |label k s.v (pt s) - label k s.v (s.r,s.a)| ≤ D*s.η ∧
      |label k (time s.J) (pt s) - label k (time s.J) (s.r,s.a)| ≤ D*s.η := by
  obtain ⟨ht,hm,hv⟩ := h.drift
  obtain ⟨A,ha,hA⟩ := box_integrate (fun _ _ _ => rfl) Site.smooth_v hv
  obtain ⟨B,hb,hB⟩ := box_integrate (fun _ _ _ => rfl) Site.main_smooth hm
  obtain ⟨C,hc,hC⟩ := ht.top
  have he (s : Site c) : |label k (time s.J) (pt s) - label k (main s) (pt s)| ≤ C*s.η := by
    unfold time
    rw [← label_sub (s.smooth_J.deriv (1,0)) s.main_smooth]
    exact hC s
  refine ⟨max A (C+B+C),le_max_of_le_left ha,fun s => ⟨(hA s).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) s.η_nonneg),?_⟩⟩
  have h₀ := he (s.move (left_mem_Icc.mpr (s.here.1.trans s.here.2)))
  have h₁ := abs_sub_le (label k (time s.J) (pt s)) (label k (main s) (s.r,s.a))
    (label k (time s.J) (s.r,s.a))
  rw [abs_sub_comm (label k (main s) (s.r,s.a))] at h₁
  refine h₁.trans ?_
  calc
    _ ≤ (C*s.η+B*s.η) + C*s.η := add_le_add
      ((abs_sub_le _ _ _).trans (add_le_add (he s) (hB s))) h₀
    _ = (C+B+C)*s.η := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) s.η_nonneg

/-- On the long interval both drifts are cubic. A common bound
on the three relevant orders is chosen before integrating J. -/
def Drift (i : Family) (U : Field) (x : Scalar) (a r t ε D : ℝ) : Prop :=
  ∀ k ≤ 2, ∀ y ∈ Icc r t,
    |label k (amplitude i U x) (y,a) - label k (amplitude i U x) (r,a)| ≤ D*ε^3 ∧
    |label k (time (Interaction.spacing x)) (y,a) -
      label k (time (Interaction.spacing x)) (r,a)| ≤ D*ε^3

theorem Drift.mono {i : Family} {U : Field} {x : Scalar} {a r t ε C D : ℝ}
    (h : Drift i U x a r t ε C) (he : 0 ≤ ε) (hd : C ≤ D) :
    Drift i U x a r t ε D := by
  have hm := mul_le_mul_of_nonneg_right hd (pow_nonneg he 3)
  exact fun k hk y hy => ⟨(h k hk y hy).1.trans hm,(h k hk y hy).2.trans hm⟩

theorem drift (c : Parameters) (hn : c.N = 2) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s : Site c, 3 ≤ s.p → Drift c.i s.U s.X s.a s.r s.t s.ε D := by
  choose d hd hb using fun k : Fin 3 =>
    (cell c (q := k.val) (m := 0) (by omega)).change
  refine ⟨∑ k, d k,Finset.sum_nonneg (fun k _ => hd k),?_⟩
  intro s hp k hk y hy
  let j : Fin 3 := ⟨k,by omega⟩
  have h := hb j (s.move hy)
  have hη : s.η ≤ s.ε^3 := pow_le_pow_of_le_one s.pos.le s.small hp
  have h₁ := mul_le_mul (Finset.single_le_sum (f := d) (fun l _ => hd l) (Finset.mem_univ j))
    hη s.η_nonneg (Finset.sum_nonneg (fun l _ => hd l))
  exact ⟨h.1.trans h₁,h.2.trans h₁⟩


theorem Bounds.raw {i : Family} {U : Field} {x : Scalar} {z : Point} {N p : ℕ} {M ε : ℝ}
    (h : Bounds i U x z N p M ε) : WeakEstimate.RawStrip i U x z N p M ε where
  J0 := by simpa only [part,Commuted.T_zero,label_zero,Row.obs,Row.scale,mul_one]
      using h .spacing 0 0 (Nat.zero_le _)
  v0 := h .amplitude 0 0 (Nat.zero_le _)
  W0 := by
    intro j hj m hm
    have hh := h (.weak j) 0 m (by omega)
    rwa [part,label_zero,Row.obs,weak_eq hj,←WeakEstimate.chart_time,Row.scale] at hh

/-- Apply `Mixed.from_data` at order two to every point of the
principal trajectory. The reconstructed site uses the same bound at
entry, so no extra high-order entrance condition appears here. -/
theorem drift_from_data {K : Set State} {τ A δ L : ℝ}
    (hc : IsCompact K) (ho : K ⊆ oblique)
    (e : Entrance K τ A δ) (ha : Entry.radius δ 3 < A) (hl : 0 ≤ L) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ T U b, Background T U b K →
      Entry.Datum T U ε → ∀ z, Below T z → τ ≤ z.1 → z.1-τ ≤ L/ε →
        ∀ i, |α U i z| ≤ A → Drift i U (X U i) (α U i z) τ z.1 ε D := by
  obtain ⟨M,hm,hu⟩ := from_data 2 (p := 3) (by decide) hc ho e ha hl
  let cfg := fun i => Parameters.mk i 2 K M M L hc ho hm.le hm.le hl
  choose d hd hb using fun i => drift (cfg i) rfl
  refine ⟨∑ i, d i,Finset.sum_nonneg (fun i _ => hd i),?_⟩
  filter_upwards [hu,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)]
    with ε h hε h₁ T U b bg data z hz hτ hL i hi
  let a := α U i z
  have sub : Icc τ z.1 ⊆ Icc 0 z.1 := Icc_subset_Icc_left e.time_pos.le
  have below (y) (hy : y ∈ Icc τ z.1) := bg.event_below i hz (sub hy)
  have tr (y) (hy : y ∈ Icc τ z.1) := ((bg.velocity i).on_ray hz (sub hy)).2
  have ray (y) (hy : y ∈ Icc τ z.1) :
      Bounds i U (X U i) (y,a) 2 3 M ε := by
    have hh := h T U b bg data _ (below y hy) hy.1 ((sub_le_sub_right hy.2 τ).trans hL)
    have he := bg.own_label i hz (sub hy)
    have eq : Bootstrap.q (α U) i (event U i z y) = (y,a) := Prod.ext rfl he
    rw [←eq]
    exact hh.strip i (by rwa [he])
  let s : Site (cfg i) := {
    U := U
    X := X U i
    b := b
    a := a
    r := τ
    t := z.1
    y := z.1
    p := 3
    ε := ε
    pos := hε
    small := le_of_lt h₁
    order := by decide
    length := hL
    here := right_mem_Icc.mpr hτ
    sol := fun y hy => bg.physical _ (below y hy)
    ray := fun y hy =>
      ⟨(tr y hy).smooth.of_le (by decide),(tr y hy).near.mono fun _ he => he.speed⟩
    smoothU := fun y hy => bg.smooth _ (below y hy)
    smoothX := fun y hy => (tr y hy).near.mono fun _ he => he.smooth
    state := fun y hy => bg.states _ (below y hy)
    prior := fun y hy => (ray y hy).raw
    entry := (ray τ (left_mem_Icc.mpr hτ)).next }
  exact (hb i s (le_refl 3)).mono s.pos.le
    (Finset.single_le_sum (fun j _ => hd j) (Finset.mem_univ i))

end
end MHDFourCusp.Mixed
