import MHDFourCusp.TiltedJointFineWindow
import MHDFourCusp.TiltedJointWindow
import MHDFourCusp.TiltedJointPrices
import MHDFourCusp.SmallWeight

/-!
# The fine contribution in the three-rate estimate

The order test uses the unscaled clock speed. Its scaling is exact and
does not involve the integrable coefficients. For every right derivative
of the common clock the actual fine work is paid by the first rate and
the nonnegative retained dissipation. The two other supplements allow
the same choices as in the joint estimate.
-/
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set
open PressureEnergy (Box event)
open PressureRows (D dy)
open LowerMaterial
open Recovery.Product
open Closing (combinedRate)
open scoped ContDiff

/-- The fine, local and metric prices all have one factor of ε.
The order can therefore be fixed once, even across different amplitudes. -/
theorem fine_large {N : ℕ} {κ T E c ε : ℝ} (he : 0 < ε) (h : 0 ≤ κ+(T+E))
    (hl : Large N (κ+(T+E)) c) :
    0 ≤ κ*ε+(T+E)*ε ∧ Large N (κ*ε+(T+E)*ε) (c*ε) := by
  rw [← add_mul]
  exact ⟨mul_nonneg h he.le,hl.scale he.ne'⟩

/-- Specialize the scalar order inequality of the common four-chart
choice to the number of time letters in each actual top word. -/
theorem fine_large_of_order {N : ℕ} {κ T E c ε : ℝ}
    (hn : 2 ≤ N) (he : 0 < ε) (h : 0 ≤ κ+(T+E))
    (ho : ∀ p : ℝ, p ≤ N → 1 < Weights.b (Weights.s₀ 3) N p -
      (1+1/20)*p - (κ+(T+E))*ε/(2*(c*ε))) :
    0 ≤ κ*ε+(T+E)*ε ∧ Large N (κ*ε+(T+E)*ε) (c*ε) := by
  refine fine_large he h ⟨hn,?_⟩
  intro α hα
  have hc : α.count none ≤ N :=
    List.count_le_length.trans_eq (StripNorm.mem_topWords.mp hα)
  have hp := ho (count α) (by unfold count; exact_mod_cast hc)
  rw [← mul_assoc 2, mul_div_mul_right _ _ he.ne'] at hp
  rw [StripNorm.topPower, Top.count_eq]
  exact hp

/-- Only the actual rate of the common clock enters this statement.
The remaining hypotheses are local bounds on the chart and its jets,
not a postulated estimate of the commutator or its work. -/
theorem fine_paid_family (b : NativeData.TopBasis) {D H : ℝ} {W : Set Q} {X : Set Point}
    (t : Point →L[ℝ] ℝ) (Ξ : ClockProfiles) (reg : NormalRows.Region (symbols b.e) b.K W)
    (hX : IsCompact X) (hD : 1 ≤ D) (hH : 0 ≤ H) :
    ∃ ε₀ > (0:ℝ), ∃ κ, 0 ≤ κ ∧ ∀ (w : RowBounds) (N : ℕ) (M L P A : ℝ),
      (⟨w.e,w.region,M,L,w.lapse,A⟩ : NativeData.TopBasis) = b → 1 ≤ w.low → 23 ≤ N →
      ∃ F, 0 ≤ F ∧ ∀ ψ, Ξ.Mem ψ → ∀ (k : Cut) (box : Box) (m : ℝ → ℝ) (ε c B K C c₀ : ℝ),
        k.N = N → k.t = t → k.g = lowerLapse ψ ε → ε ≤ ε₀ →
        box.On (fun x => x ∈ X) → box.On (fun x => 1/2 ≤ k.g x) →
        m box.start ≤ 2*H*ε^50 →
        box.On (fun x => (k.row w x (m (x none)) ε M L P A).Regular) →
        Time.Clock m box.start box.stop c₀ →
        box.On (fun x => k.Core x (m (x none)) ε M L c P A B K C) →
        box.On k.Germs → box.On (fun x => SmallCoefficient.Low k.q (k.F x) ε D) →
        box.On (fun x => k.smallAngle K x) →
        (∀ u ∈ Ico box.start box.stop, ∀ v, HasDerivWithinAt m v (Ici u) u →
          ∀ z ∈ Icc box.lo box.hi,
            let x := event u z
            k.compression x / k.q.J (k.F x) ≤ (101/100)*(-v/m u)) →
        ∀ (a₉ b₉ a₄ b₄ a₁ b₁ : ℝ),
          ∀ u ∈ Ico box.start box.stop, ∀ v, HasDerivWithinAt m v (Ici u) u →
            v ≤ -c₀ → ∀ z ∈ Icc box.lo box.hi,
              let x := event u z
              k.fineExcess (m u) v (κ*ε) x ≤ k.retained (m u) c₀ x +
                combinedRate (supplement a₉ b₉ (F*ε^5)) (supplement a₄ b₄ 0)
                  (supplement a₁ b₁ 0) (m u) * (k.packed ε (m u) x)^2 := by
  obtain ⟨ε₀,hε,κ,hκ,hf⟩ :=
    fine_family b t Ξ reg hX hD (show 0 ≤ 2*H by positivity)
  refine ⟨ε₀,hε,κ,hκ,?_⟩
  intro w N M L P A hb hu hn
  let n : NativeData.TopOrder := ⟨N,w.low,w.derivative,w.spacing⟩
  obtain ⟨F,hF,hprice⟩ := hf n P hu hn
  refine ⟨F,hF,?_⟩
  intro ψ hmem k box m ε c B K C c₀ hk ht hg he hx hl hstart hd hc hp hgerm hlow ha hrate
    a₉ b₉ a₄ b₄ a₁ b₁ u hu' v hv hvc z hz x
  have hi := Ico_subset_Icc_self hu'
  have hr := hd u hi z hz
  have h := hp u hi z hz
  have hcap := clock_window hc hstart u hi z hz
  simp only [event_none] at hr h hcap
  have horder : (k.row w x (m u) ε M L P A).order = n := by
    change (⟨k.N,w.low,w.derivative,w.spacing⟩ : NativeData.TopOrder) = n
    rw [hk]
  have hsign : v ≤ 0 := hvc.trans (neg_nonpos.mpr hc.rate.le)
  have herr : 0 ≤ ε/(4*(k.N:ℝ)*m u) :=
    div_nonneg hr.amp.le (mul_nonneg (by positivity) (hc.pos u hi).le)
  have hplus := (hrate u hu' v hv z hz).trans (le_add_of_nonneg_right herr)
  have hpaid := hprice ψ hmem k w x (m u) ε M L c A B K C v hb horder ht hg (hx u hi z hz)
    hr (hl u hi z hz) (hlow u hi z hz) he hcap h (hgerm u hi z hz) (ha u hi z hz) hsign hplus
  exact paid_fine a₉ b₉ a₄ b₄ a₁ b₁ (hc.pos u hi) (h.retained_nonneg hc.rate) hpaid

theorem fine_paid_window (b : NativeData.TopBasis) {D H : ℝ} {W : Set Q} {X : Set Point}
    (t : Point →L[ℝ] ℝ) (ψ : Point → ℝ) (reg : NormalRows.Region (symbols b.e) b.K W)
    (hX : IsCompact X) (hψ : ContDiff ℝ ∞ ψ) (hD : 1 ≤ D) (hH : 0 ≤ H) :
    ∃ ε₀ > (0:ℝ), ∃ κ, 0 ≤ κ ∧ ∀ (w : RowBounds) (N : ℕ) (M L P A : ℝ),
      (⟨w.e,w.region,M,L,w.lapse,A⟩ : NativeData.TopBasis) = b → 1 ≤ w.low → 23 ≤ N →
      ∃ F, 0 ≤ F ∧ ∀ (k : Cut) (box : Box) (m : ℝ → ℝ) (ε c B K C c₀ : ℝ),
        k.N = N → k.t = t → k.g = lowerLapse ψ ε → ε ≤ ε₀ →
        box.On (fun x => x ∈ X) → box.On (fun x => 1/2 ≤ k.g x) →
        m box.start ≤ 2*H*ε^50 →
        box.On (fun x => (k.row w x (m (x none)) ε M L P A).Regular) →
        Time.Clock m box.start box.stop c₀ →
        box.On (fun x => k.Core x (m (x none)) ε M L c P A B K C) →
        box.On k.Germs → box.On (fun x => SmallCoefficient.Low k.q (k.F x) ε D) →
        box.On (fun x => k.smallAngle K x) →
        (∀ u ∈ Ico box.start box.stop, ∀ v, HasDerivWithinAt m v (Ici u) u →
          ∀ z ∈ Icc box.lo box.hi,
            let x := event u z
            k.compression x / k.q.J (k.F x) ≤ (101/100)*(-v/m u)) →
        ∀ (a₉ b₉ a₄ b₄ a₁ b₁ : ℝ),
          ∀ u ∈ Ico box.start box.stop, ∀ v, HasDerivWithinAt m v (Ici u) u →
            v ≤ -c₀ → ∀ z ∈ Icc box.lo box.hi,
              let x := event u z
              k.fineExcess (m u) v (κ*ε) x ≤ k.retained (m u) c₀ x +
                combinedRate (supplement a₉ b₉ (F*ε^5)) (supplement a₄ b₄ 0)
                  (supplement a₁ b₁ 0) (m u) * (k.packed ε (m u) x)^2 := by
  obtain ⟨ε₀,hε,κ,hκ,h⟩ := fine_paid_family b t (.fixed ψ hψ) reg hX hD hH
  refine ⟨ε₀,hε,κ,hκ,?_⟩
  intro w N M L P A hb hu hn
  obtain ⟨F,hF,hf⟩ := h w N M L P A hb hu hn
  exact ⟨F,hF,hf ψ (ClockProfiles.fixed_mem ψ hψ)⟩

private theorem small_angle_price {η K ε C : ℝ}
    (hη : 0 ≤ η) (he : 0 < ε) (hC : 0 ≤ C) (hs : η ≤ 2*(ε*C))
    (hε : ε ≤ (1/2)/(1+2*C*(7*|K|+7/8))) :
    η*(7*K) ≤ (1-(7/4:ℝ)*η)/2 := by
  have hp : 0 < 1+2*C*(7*|K|+7/8) := by positivity
  have h₁ := (le_div_iff₀ hp).mp hε
  have h₂ := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 7*|K|+7/8)
  have h₃ := mul_le_mul_of_nonneg_left (le_abs_self K) hη
  linarith only [h₁,h₂,h₃,he]

private theorem small_angle_bound_family (t : Point →L[ℝ] ℝ) (Ξ : ClockProfiles) (K : ℝ) {X : Set Point}
    (hX : IsCompact X) :
    ∃ δ > (0:ℝ), ∀ ψ, Ξ.Mem ψ → ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ x ∈ X,
      let η := ∑ i, |lowerClockSlope t (lowerLapse ψ ε) x i|
      η*(7*K) ≤ (1-(7/4:ℝ)*η)/2 := by
  obtain ⟨C,hC,h⟩ := profile_slope_jets t Ξ 0 hX
  refine ⟨(1/2)/(1+2*C*(7*|K|+7/8)),by positivity,?_⟩
  intro ψ hmem ε he hε x hx η
  have hψ := hmem.smooth
  have hη : 0 ≤ η := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine small_angle_price hη he hC ?_ hε
  apply axis_two
  intro i
  have ha : lowerClockSlope t (lowerLapse ψ ε) x i = ε * lowerClockSlope t ψ x i := by
    change t x * D (dy i) (lowerLapse ψ ε) x = ε * (t x * D (dy i) ψ x)
    rw [lowerLapse_derivative ψ ε x _ (hψ.differentiable (by simp) x)]
    ring
  rw [ha,abs_mul,abs_of_pos he,← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (lowerClockSlope t ψ x) i).trans (h ψ hmem x hx [] le_rfl)) he.le

/-- The small angle holds uniformly for all members of the compact
clock family on the patch. No derivative budget depending on
the top order is used to choose this radius. -/
theorem small_angle_family (t : Point →L[ℝ] ℝ) (Ξ : ClockProfiles) (K : ℝ) {X : Set Point}
    (hX : IsCompact X) :
    ∃ δ > (0:ℝ), ∀ ψ, Ξ.Mem ψ → ∀ (k : Cut) (ε : ℝ), k.t = t → k.g = lowerLapse ψ ε →
      0 < ε → ε ≤ δ → ∀ x ∈ X, k.smallAngle K x := by
  obtain ⟨δ,hδ,h⟩ := small_angle_bound_family t Ξ K hX
  refine ⟨δ,hδ,?_⟩
  intro ψ hmem k ε ht hg he hε x hx
  unfold smallAngle a
  rw [ht,hg]
  exact h ψ hmem ε he hε x hx

theorem small_angle_profile (t : Point →L[ℝ] ℝ) (ψ : Point → ℝ) (K : ℝ) {X : Set Point}
    (hX : IsCompact X) (hψ : ContDiff ℝ ∞ ψ) :
    ∃ δ > (0:ℝ), ∀ (k : Cut) (ε : ℝ), k.t = t → k.g = lowerLapse ψ ε →
      0 < ε → ε ≤ δ → ∀ x ∈ X, k.smallAngle K x := by
  obtain ⟨δ,hδ,h⟩ := small_angle_family t (.fixed ψ hψ) K hX
  exact ⟨δ,hδ,h ψ (ClockProfiles.fixed_mem ψ hψ)⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.fine_large
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.fine_large_of_order
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.fine_paid_window
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.small_angle_profile

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.fine_paid_family

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.small_angle_family
