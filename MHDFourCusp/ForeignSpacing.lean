import MHDFourCusp.EntryTheorem
import MHDFourCusp.LongTime

/-!
# Principal and foreign rays of an arbitrary regular graph

For rays with labels outside their own strip, the derivative of log J is
the spatial derivative of the speed. A crossing of another strip costs
only order ε by the oriented label estimate, even if the other spacing is
very small. We sum the changes of the same scalar across all pieces.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Regional
open Set Filter Topology MHD StrongEstimate WeakEstimate
open PlaneRays (α X event speed Background Entrance Matches)
open PlaneFlow (Below)
open Wall (w mhd Point)
open scoped ContDiff

variable {U : PlaneRays.Profile} {T : ℝ → ℝ} {K : Set State} {z : Point}
variable {τ A δ R G B I L ε b u v y : ℝ} {i j : Family} {P : WeakEstimate.Track}

def Strict (T : ℝ → ℝ) (U : PlaneRays.Profile) (τ R A B L ε : ℝ) : Prop :=
  ∀ z, Below T z → τ ≤ z.1 → z.1-τ ≤ L/ε →
    Bootstrap.Strict U (X U) (α U) 0 3 R A B ε z

theorem regional (hc : IsCompact K) (ho : K ⊆ oblique)
    (e : Entrance K τ A δ) (ha : Entry.radius δ 3 < A) (hl : 0 ≤ L) :
    ∃ R B : ℝ, 0 ≤ B ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ T U,
      Background T U 1 K → Entry.Datum T U ε → Strict T U τ R A B L ε := by
  obtain ⟨R,G,I,B,H,C,_,_,_,hI,hB,_,_,hb⟩ :=
    Entry.regional_from_data 0 (n := 3) (by decide) hc ho e ha hl
  have hi : I ≤ baseline 0 I G L := le_max_of_le_right (le_max_left _ _)
  refine ⟨R,B,hI.le.trans (hi.trans hB.le),?_⟩
  filter_upwards [hb] with ε he T U bg d z hz ht hL
  exact (he T U 1 bg d z hz ht hL).toStrict

/-- The bootstrap supplies a principal characteristic up to the given
event with the exact hypotheses of the propagation theorem. -/
theorem Strict.principal (s : Strict T U τ R A B L ε) (h : Background T U b K)
    (hτ : 0 ≤ τ) (he : 0 < ε) (he' : ε ≤ 1) (hz : Below T z)
    (ht : τ ≤ z.1) (hl : z.1 - τ ≤ L/ε) (hi : |α U i z| ≤ A) :
    Linearized.LongTime.Ray i U (X U i) (α U i z) τ z.1 b ε K B L := by
  have sub : Icc τ z.1 ⊆ Icc 0 z.1 := Icc_subset_Icc_left hτ
  have hy (y) (h₁ : y ∈ Icc τ z.1) := h.event_below i hz (sub h₁)
  have eq (y) (h₁ : y ∈ Icc τ z.1) :
      Bootstrap.q (α U) i (event U i z y) = (y,α U i z) :=
    Prod.ext rfl (h.own_label i hz (sub h₁))
  refine ⟨ht,hl,he,he',fun y h₁ => h.physical _ (hy y h₁),?_,
    fun y h₁ => (h.smooth _ (hy y h₁)).self_of_nhds,?_,
    fun y h₁ => h.states _ (hy y (Ico_subset_Icc_self h₁)),?_⟩
  · intro y h₁
    rw [← eq y h₁]
    exact h.characteristic i (hy y h₁)
  · intro y h₁
    rw [← eq y h₁]
    exact ((h.velocity i).travel (hy y h₁)).smooth
  · intro y h₁
    have h₂ := Ico_subset_Icc_self h₁
    have hs := s _ (hy y h₂) h₁.1 ((sub_le_sub_right h₂.2 τ).trans hl)
    rw [← eq y h₂]
    exact (hs.inside i (by rw [h.own_label i hz (sub h₂)]; exact hi)).raw

namespace Foreign

def rate (U : PlaneRays.Profile) (i : Family) (z : Point) := PlaneFlow.dx (speed U i) z

theorem weighted (hf : Flow P U b K) (c : Coeff K G) (hy : y ∈ Icc P.a P.b)
    {J M : ℝ} (hw : ∀ j, |J * w mhd j U (P.z y)| ≤ M) :
    ‖J • rate U P.j (P.z y)‖ ≤ StrongEstimate.total G * M := by
  have hu := hf.physical y hy
  have hd := (hu.speed_diff P.j).hasFDerivAt.comp (P.z y) hu.diff.hasFDerivAt
  have hh := sum_bound
    (r := fun j => PlaneEquations.speedDerivative P.j (U (P.z y)) j)
    (w := fun j => J * w mhd j U (P.z y))
    (fun j => by rw [Real.norm_eq_abs]; exact c.speed _ (hf.states y hy) P.j j) hw
  change ‖J • fderiv ℝ (eigenvalue P.j ∘ U) (P.z y) (0,1)‖ ≤ _
  rw [hd.fderiv,ContinuousLinearMap.comp_apply,hu.decomposition,map_sum,Finset.smul_sum]
  simp only [map_smul,smul_smul]
  exact hh

def logJ (U : PlaneRays.Profile) (i : Family) (a y : ℝ) :=
  Real.log (Interaction.spacing (X U i) (y,a))

theorem derivative (h : Background T U b K) (hz : Below T z)
    (i : Family) (hy : y ∈ Icc 0 z.1) :
    HasDerivAt (logJ U i (α U i z)) (rate U i (event U i z y)) y := by
  have hb := h.event_below i hz hy
  have hx := h.characteristic i hb
  rw [h.own_label i hz hy] at hx
  have hu := h.physical _ hb
  have hd : DifferentiableAt ℝ (speed U i) (Interaction.graph (X U i) (y,α U i z)) :=
    (hu.speed_diff i).comp _ hu.diff
  have hj := Interaction.spacing_derivative hx.smooth hd hx.flow
  have hp := h.jacobian i hb
  rw [h.own_label i hz hy] at hp
  have hp' : 0 < Interaction.spacing (X U i) (y,α U i z) := hp.symm ▸ Real.exp_pos _
  have hs := (Interaction.spacing_differentiable hx.smooth).hasFDerivAt.comp_hasDerivAt
    (f := fun t => (t,α U i z)) y ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  have hv := hs.log hp'.ne'
  rw [hj] at hv
  simp only [Function.comp_apply,event,mul_div_cancel_left₀ _ hp'.ne'] at hv
  exact hv

structure TrackBounds (P : WeakEstimate.Track) (U : PlaneRays.Profile) (b : ℝ)
    (K : Set State) (B L A δ ε : ℝ) : Prop extends Flow P U b K where
  size : Size 3 0 B B L ε
  length : P.b - P.a ≤ L/ε
  width : P.A = A
  margin : P.δ = δ
  outside : ∀ y ∈ P.region none, ∀ j, |w mhd j U (P.z y)| ≤ B*ε^3
  inside : ∀ i, ∀ y ∈ P.region (some i), RawStrip i U (P.X i) (P.q i y) 0 3 B ε

theorem track_bounds (s : Strict T U τ R A B L ε) (h : Background T U b K)
    (e : Entrance K τ A δ) (hz : Below T z) (hl : z.1 - τ ≤ L/ε)
    (m : Matches U τ A δ z P) (hs : Size 3 0 B B L ε) :
    TrackBounds P U b K B L A δ ε := by
  have hb (y) (hy : y ∈ Icc P.a P.b) :=
    s _ (m.below h e hz hy) (show τ ≤ y from m.start.ge.trans hy.1)
      ((sub_le_sub_right (hy.2.trans_eq m.stop) τ).trans hl)
  refine ⟨m.flow h e hz,hs,by rw [m.start,m.stop]; exact hl,m.width,m.margin,?_,?_⟩
  · intro y hy j
    exact ((hb y hy.1).outside ((Bootstrap.exterior_eq m hy.1).mp hy) j 0 le_rfl).le
  · intro i y hy
    rw [m.chart,Bootstrap.q_eq m]
    exact ((hb y hy.1).inside i ((Bootstrap.strip_eq m hy.1).mp hy).2).raw

variable {F : ℝ → ℝ} (f : TrackBounds P U b K B L A δ ε) (c : Coeff K G)
variable (hd : ∀ s ∈ Icc P.a P.b, HasDerivAt F (rate U P.j (P.z s)) s)
include f c hd

theorem outside (huv : u ≤ v) (sub : Icc u v ⊆ P.region none) :
    ‖F v - F u‖ ≤ outsideCost G B L * ε := by
  have ha := (sub (left_mem_Icc.mpr huv)).1.1
  have hv := (sub (right_mem_Icc.mpr huv)).1.2
  have hp := f.size.duration ((sub_le_sub hv ha).trans f.length) (sub_nonneg.mpr huv)
  have hb (y : ℝ) (hy : y ∈ Ico u v) :
      ‖rate U P.j (P.z y)‖ ≤ StrongEstimate.total G * (B*ε^3) := by
    have ht := sub (Ico_subset_Icc_self hy)
    simpa only [one_smul] using weighted f.toFlow c ht.1 (J := 1) (M := B*ε^3)
      (fun j => by rw [one_mul]; exact f.outside _ ht j)
  refine (norm_image_sub_le_of_norm_deriv_le_segment'
    (fun y hy => (hd y (sub hy).1).hasDerivWithinAt) hb v
    (right_mem_Icc.mpr huv)).trans ?_
  calc
    _ = StrongEstimate.total G * B * (ε^3*(v-u)) := by ring
    _ ≤ StrongEstimate.total G * B * (L*ε) := mul_le_mul_of_nonneg_left hp
      (mul_nonneg c.total_nonneg f.size.bootstrap)
    _ = _ := by unfold outsideCost; ring

theorem inside (huv : u ≤ v) (sub : Icc u v ⊆ P.region (some i)) :
    ‖F v - F u‖ ≤ insideCost G B A δ * ε := by
  have hB := f.size.bootstrap
  have he := f.size.pos
  have hG := c.total_nonneg
  have hb (y : ℝ) (hy : y ∈ Ico u v) :
      ‖Interaction.spacing (P.X i) (P.q i y) • rate U P.j (P.z y)‖ ≤
        StrongEstimate.total G * ((B+B^2)*ε) := by
    have ht := sub (Ico_subset_Icc_self hy)
    have r := f.inside i _ ht
    refine weighted f.toFlow c ht.1 ?_
    intro j
    rw [← Wall.Ray.physical_point ht.2.1 ht.1,add_mul]
    by_cases hji : j = i
    · subst j
      exact r.v0.trans (le_add_of_nonneg_right (by positivity))
    · have hw : |w mhd j U (Interaction.graph (P.X i) (P.q i y))| ≤ B*ε^3 :=
        r.W0 j hji 0 le_rfl
      rw [abs_mul]
      refine (mul_le_mul r.J0 hw (abs_nonneg _) hB).trans ?_
      calc
        _ ≤ B*(B*ε) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left f.size.one hB) hB
        _ = B^2*ε := by ring
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
  refine (crossing (by positivity : 0 ≤ StrongEstimate.total G * ((B+B^2)*ε)) huv sub
    (fun y hy => hd y (sub hy).1) hb).trans_eq ?_
  rw [f.width,f.margin,insideCost]
  ring

theorem variation :
    |F P.b - F P.a| ≤ 9 * pathCost G B L A δ * ε := by
  have hG := c.total_nonneg
  have hB := f.size.bootstrap
  have he := f.size.pos
  have hL := f.size.length
  have hn : 0 ≤ pathCost G B L A δ * ε :=
    mul_nonneg (le_max_of_le_left (by unfold outsideCost; positivity)) he.le
  obtain ⟨v,hv⟩ := P.cover (right_mem_Icc.mpr P.order)
  obtain ⟨k,n,hn',path⟩ := P.partition hv
  have hc : n ≤ 8 := hn'.trans (by decide)
  have hb (k : Option Family) (u v : ℝ) (huv : u ≤ v) (sub : Icc u v ⊆ P.region k) :
      ‖F v - F u‖ ≤ pathCost G B L A δ * ε := by
    cases k with
    | none =>
      exact (outside f c hd huv sub).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) he.le)
    | some i =>
      exact (inside f c hd huv sub).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) he.le)
  have hw := partition_sum (F := F) path hb
  have ht : (n:ℝ)+1 ≤ 9 := by exact_mod_cast (show n+1 ≤ 9 by omega)
  rw [Real.norm_eq_abs] at hw
  exact (hw.trans (mul_le_mul_of_nonneg_right ht hn)).trans_eq (by ring)

omit f c hd in
theorem log_change (s : Strict T U τ R A B L ε) (h : Background T U b K)
    (e : Entrance K τ A δ) (hz : Below T z) (ht : τ ≤ z.1) (hl : z.1 - τ ≤ L/ε)
    (hj : A ≤ |α U j z|) (hs : Size 3 0 B B L ε) (co : Coeff K G) :
    |logJ U j (α U j z) z.1 - logJ U j (α U j z) τ| ≤ 9 * pathCost G B L A δ * ε := by
  obtain ⟨P,m,hj'⟩ := h.track e hz ht hj
  change Matches U τ A δ z P at m
  subst j
  have hd' (y) (hy : y ∈ Icc P.a P.b) :
      HasDerivAt (logJ U P.j (α U P.j z)) (rate U P.j (P.z y)) y := by
    rw [m.path]
    exact derivative h hz P.j (m.time e hy)
  have hh := variation (track_bounds s h e hz hl m hs) co hd'
  rwa [m.start,m.stop] at hh

end Foreign

theorem early (hc : IsCompact K) (ho : K ⊆ oblique) (ht : 0 < τ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ T U, Background T U 1 K → Entry.Datum T U ε →
      ∀ z, Below T z → z.1 ≤ τ → ∀ j, 1/2 ≤ Bootstrap.J (X U) (α U) j z := by
  obtain ⟨M,hM⟩ := Entry.initial 0
  obtain ⟨C,hC⟩ := Entry.costs 0 hc ho
  have hh : ∀ᶠ ε in 𝓝 (0:ℝ), (4*C*M*τ)*ε < 1/2 :=
    (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const (by norm_num)
  filter_upwards [Entry.small_window hM hC ht, eventually_nhdsWithin_of_eventually_nhds hh]
    with ε hw he T U bg d z hz hτ j
  have h₀ := (hw T U 1 bg d).spacing hz hτ j
  linarith only [he,(abs_le.mp h₀).1]

/-- Throughout the early interval and outside the strong strip for
a given family the spacing has a uniform positive lower bound. -/
theorem away (hc : IsCompact K) (ho : K ⊆ oblique) (e : Entrance K τ A δ)
    (hB : 0 ≤ B) (hL : 0 ≤ L) (R : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ T U, Background T U 1 K → Entry.Datum T U ε →
      Strict T U τ R A B L ε → ∀ z, Below T z → z.1-τ ≤ L/ε → ∀ j,
        z.1 ≤ τ ∨ A ≤ |α U j z| → 1/4 ≤ Bootstrap.J (X U) (α U) j z := by
  obtain ⟨G,hG⟩ := compact_coeff hc ho
  have hh : ∀ᶠ ε in 𝓝 (0:ℝ), 9 * pathCost G B L A δ * ε < 1/2 :=
    (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const (by norm_num)
  filter_upwards [early hc ho e.time_pos, eventually_nhdsWithin_of_eventually_nhds hh,
    self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)]
    with ε h₁ h₂ hε hsmall T U bg d s z hz hlen j hout
  by_cases he : z.1 ≤ τ
  · exact le_trans (by norm_num) (h₁ T U bg d z hz he j)
  have ht := le_of_not_ge he
  have hs : Size 3 0 B B L ε := ⟨by decide,le_rfl,hB,le_rfl,hL,hε,hsmall.le⟩
  have h₃ := (Foreign.log_change s bg e hz ht hlen (hout.resolve_left he) hs hG).trans h₂.le
  have hτ : τ ∈ Icc 0 z.1 := ⟨e.time_pos.le,ht⟩
  have h₄ := h₁ T U bg d _ (bg.event_below j hz hτ) le_rfl j
  unfold Bootstrap.J Bootstrap.q at h₄
  rw [bg.own_label j hz hτ] at h₄
  let J := fun t => Interaction.spacing (X U j) (t,α U j z)
  change 1/2 ≤ J τ at h₄
  change |Real.log (J z.1) - Real.log (J τ)| ≤ 1/2 at h₃
  have hpt : 0 < J z.1 := by rw [show J z.1 = _ from bg.jacobian j hz]; exact Real.exp_pos _
  have hpr : 0 < J τ := lt_of_lt_of_le (by norm_num) h₄
  have h₅ := Real.add_one_le_exp (Real.log (J z.1) - Real.log (J τ))
  rw [Real.exp_sub,Real.exp_log hpt,Real.exp_log hpr] at h₅
  have h₆ : 1/2 ≤ J z.1 / J τ := by linarith only [(abs_le.mp h₃).1,h₅]
  change 1/4 ≤ J z.1
  linarith only [(le_div_iff₀ hpr).mp h₆,h₄]

end MHDFourCusp.Regional
end
