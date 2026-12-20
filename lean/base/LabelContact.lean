import LevelBlowup
import FiberJet
import CoreFamily

/-!
# The physical gradient along each fixed label

The time comparison determines the size of the spacing at every label.
For the lower bound we apply the fixed linear functional to the physical
derivative. The upper bound uses the first label derivative of the state.
Together they distinguish the labels where blowup occurs from all the
other labels.
-/
namespace Cusp.StripNorm
open Set Filter Frame Chain FromGraph Normal SimpleWave Strip
open scoped Topology ContDiff
noncomputable section

variable {ι E κ : Type} {D : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {r : D → Q ι E} {ψ : D → ℝ}
  {θ l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E} {U₀ : E}
  {t₀ v s T Tmax R : ℝ} {n : ℕ} {lo up : Point n}
  {ax : Axes e t a y θ l lo up R} {U : D → E}

variable {c : ℝ} {J : ℝ → Icc lo up → ℝ} {G P : Icc lo up → ℝ}
  {F : Ico t₀ (min T Tmax) → D → E}
  {h : ∀ v : Ico t₀ (min T Tmax), SliceData e t a y b S ax.point r θ l A U₀ ax.period t₀ v}
  {g : Ico t₀ (min T Tmax) → GraphInterval e t a y b S ax.point r l A U₀ ax.period t₀ Tmax}

/-- A label is held fixed as the time increases. The point in the
physical domain therefore follows the reconstructed inverse. -/
def AlongLabels (ax : Axes e t a y θ l lo up R)
    (F : Ico t₀ (min T Tmax) → D → E)
    (h : ∀ v : Ico t₀ (min T Tmax), SliceData e t a y b S ax.point r θ l A U₀ ax.period t₀ v)
    (g : Ico t₀ (min T Tmax) → GraphInterval e t a y b S ax.point r l A U₀ ax.period t₀ Tmax)
    (J : ℝ → Icc lo up → ℝ) (G P : Icc lo up → ℝ) (c : ℝ) : Prop :=
  (∀ s ∈ Ico t₀ T, ∀ z,
    G z+c*(T-s) ≤ J s z ∧ J s z ≤ G z+((1+1/20)*c)*(T-s)) ∧
  ∃ B : ℝ, 0 < B ∧ ∀ z,
    let Y := fun v => graphMap e a l (g v).φ (ax.point v z)
    let D₁ := fun v => ‖directional e a (F v) (Y v)‖
    Tendsto Y atTop (𝓝 (ax.labelLine T z (P z))) ∧
    (∀ v, 1/‖b.ℓ‖ ≤ (G z+((1+1/20)*c)*(T-v))*D₁ v ∧ (G z+c*(T-v))*D₁ v ≤ B) ∧
    (G z = 0 → Breakdown h g z c) ∧ (Tendsto D₁ atTop atTop ↔ G z = 0)

set_option maxHeartbeats 2400000 in
theorem Realizes.along_labels
    (ok : ∀ v, Realizes (h v) (g v)) (align : ∀ v, (h v).u = F v)
    (agree : ∀ v : Ico t₀ (min T Tmax), ∀ s ∈ Icc t₀ (v : ℝ), graphJ (g v).q ax.point s = J s)
    (hT : t₀ < T) (late : T < Tmax) (hc : 0 < c) (proj : 0 < ‖b.ℓ‖)
    (hn : ∀ z, 0 ≤ G z)
    (plim : TendstoUniformly (fun v z => (g v).φ (ax.point v z)) P atTop)
    (rate : ∀ s ∈ Ico t₀ T, ∀ z, G z+c*(T-s) ≤ J s z ∧ J s z ≤ G z+((1+1/20)*c)*(T-s))
    (grad : ∃ B : ℝ, 0 < B ∧ ∀ v z, graphJ (g v).q ax.point v z *
      ‖directional e a (F v) (graphMap e a l (g v).φ (ax.point v z))‖ ≤ B)
    [NeBot (atTop : Filter (Ico t₀ (min T Tmax)))] :
    AlongLabels ax F h g J G P c := by
  obtain ⟨B,hB,upper⟩ := grad
  refine ⟨rate,B,hB,?_⟩
  intro z
  let Y := fun v => graphMap e a l (g v).φ (ax.point v z)
  let D₁ := fun v => ‖directional e a (F v) (Y v)‖
  have ht := (contact_approach hT late).mono_right nhdsWithin_le_nhds
  have xx : Tendsto (fun v : Ico t₀ (min T Tmax) => ax.point v z) atTop (𝓝 (ax.point T z)) :=
    (ax.continuous.tendsto (T,z)).comp (ht.prodMk_nhds tendsto_const_nhds)
  have path : Tendsto Y atTop (𝓝 (ax.labelLine T z (P z))) :=
    xx.add (((plim.tendsto_at z).sub ((l.continuous.tendsto _).comp xx)).smul tendsto_const_nhds)
  have times (v : Ico t₀ (min T Tmax)) : (v : ℝ) ∈ Ico t₀ T :=
    ⟨v.property.1,(lt_min_iff.mp v.property.2).1⟩
  have product (v : Ico t₀ (min T Tmax)) :
      1/‖b.ℓ‖ ≤ (G z+((1+1/20)*c)*(T-v))*D₁ v ∧ (G z+c*(T-v))*D₁ v ≤ B := by
    obtain ⟨h₁,h₂⟩ := rate v (times v) z
    have pos := (add_pos_of_nonneg_of_pos (hn z) (mul_pos hc (sub_pos.mpr (times v).2))).trans_le h₁
    have hv : (v : ℝ) ∈ Icc t₀ (v : ℝ) := ⟨v.property.1,le_rfl⟩
    have up := upper v z
    rw [agree v v hv] at up
    have dn : 0 ≤ D₁ v := norm_nonneg _
    refine ⟨le_trans ?_ (mul_le_mul_of_nonneg_right h₂ dn),
      (mul_le_mul_of_nonneg_right h₁ dn).trans up⟩
    have iden : (J v z)⁻¹ = b.ℓ (directional e a (F v) (Y v)) := by
      rw [← agree v v hv,((ok v).inverse v hv z).2,align v,inv_inv]
      rfl
    have low : (J v z)⁻¹ ≤ ‖b.ℓ‖ * D₁ v := by
      rw [iden]
      exact (le_abs_self _).trans (b.ℓ.le_opNorm _)
    rw [div_le_iff₀ proj,mul_assoc,mul_comm (D₁ v)]
    exact (mul_inv_cancel₀ pos.ne').symm.le.trans (mul_le_mul_of_nonneg_left low pos.le)
  have hit (hz : G z = 0) : Breakdown h g z c := by
    apply Realizes.blowup ok agree hT late hc z
    intro s hs
    simpa only [hz,zero_add] using rate s hs z
  refine ⟨path,product,hit,?_,?_⟩
  · intro diverges
    by_contra hz
    have hp := lt_of_le_of_ne (hn z) (Ne.symm hz)
    obtain ⟨v,hv⟩ := (diverges.eventually (eventually_gt_atTop (B/G z))).exists
    have more := (div_lt_iff₀ hp).mp hv
    rw [mul_comm] at more
    apply not_lt_of_ge (product v).2
    exact more.trans_le (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg hc.le (sub_nonneg.mpr (times v).2.le))) (norm_nonneg _))
  · intro hz
    have eq : (fun v => (h v).u) = F := funext align
    rw [← eq]
    exact (hit hz).diverges

end
end Cusp.StripNorm
