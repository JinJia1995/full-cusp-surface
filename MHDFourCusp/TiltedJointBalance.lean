import MHDFourCusp.TiltedJointDensity
import MHDFourCusp.TiltedJointFlow

/-!
# Energy and dissipation on a positive prefix

The cutoff and both periods are common to all the words. The collar
is the signed integral against the derivative of the cutoff square.
The three sums below contain no coefficient from norm comparison.

The final estimate allows an integrated source bound. For a pointwise
bound, only the errors carrying an integrable power of the minimum
spacing are converted from the packed norm.
-/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set MeasureTheory
open PressureEnergy (Box Flux event)
open Recovery.Product (power pulledScaledSize)
open StripNorm (topWords)
open Closing (combinedRate combinedPotential accumulate_combined)
open scoped ContDiff

variable (k : Cut)

/-- The primal contribution has only a time component. -/
def auxFlux (α : Word) : Flux
  | .t => k.companion α
  | .a => k.geomFlux α .a
  | .y i => k.geomFlux α (.y i)

def energy (b : Box) (m : ℝ → ℝ) (s : ℝ) :=
  part b (Hierarchy.lower k.N) k.lowFlux m s +
  part b (topWords Index k.N) k.highFlux m s +
  part b (Hierarchy.positive k.N) k.auxFlux m s

def bulk (r v : ℝ) (x : Point) :=
  signed (Hierarchy.lower k.N) k.lowFlux r v x +
  signed (topWords Index k.N) k.highFlux r v x +
  signed (Hierarchy.positive k.N) k.auxFlux r v x

def faces (b : Box) (r s : ℝ) :=
  face b (Hierarchy.lower k.N) k.lowFlux r s +
  face b (topWords Index k.N) k.highFlux r s +
  face b (Hierarchy.positive k.N) k.auxFlux r s

structure Regular (k : Cut) (b : Box) : Prop where
  low : ∀ α ∈ Hierarchy.lower k.N, b.RegularFlux (k.lowFlux α)
  high : ∀ α ∈ topWords Index k.N, b.RegularFlux (k.highFlux α)
  aux : ∀ α ∈ Hierarchy.positive k.N, b.RegularFlux (k.auxFlux α)

variable {k} {b : Box} {m : ℝ → ℝ} {s v c₀ ε M L : ℝ}

namespace Regular
variable (h : k.Regular b)
include h

theorem density_joint (r : ℝ) : b.Joint (k.density r) := by
  have hJ {I : Finset Word} {F : Word → Flux} (hr : ∀ α ∈ I, b.RegularFlux (F α)) :
      b.Joint (fun x => ∑ α ∈ I, r^(2*power α) * F α .t x) :=
    sum_joint fun α ha => ((hr α ha).joint .t).const_mul _
  exact ((hJ h.low).add (hJ h.high)).add (hJ h.aux)

theorem energy_eq (m : ℝ → ℝ) (hs : s ∈ Icc b.start b.stop) :
    b.mass (k.density (m s)) s = k.energy b m s := by
  have hJ {I : Finset Word} {F : Word → Flux} (hr : ∀ α ∈ I, b.RegularFlux (F α)) :
      b.Joint (fun x => ∑ α ∈ I, m s^(2*power α) * F α .t x) :=
    sum_joint fun α ha => ((hr α ha).joint .t).const_mul _
  change b.mass (fun x =>
    ((∑ α ∈ Hierarchy.lower k.N, m s^(2*power α) * k.lowFlux α .t x) +
      ∑ α ∈ topWords Index k.N, m s^(2*power α) * k.highFlux α .t x) +
      ∑ α ∈ Hierarchy.positive k.N, m s^(2*power α) * k.auxFlux α .t x) s = _
  rw [((hJ h.low).add (hJ h.high)).mass_add (hJ h.aux) hs,
    (hJ h.low).mass_add (hJ h.high) hs, part_eq h.low m hs,
    part_eq h.high m hs, part_eq h.aux m hs]
  rfl

theorem energy_cont (hc : Time.Clock m b.start b.stop c₀) :
    ContinuousOn (k.energy b m) (Icc b.start b.stop) :=
  ((part_cont h.low hc.cont hc.pos).add (part_cont h.high hc.cont hc.pos)).add
    (part_cont h.aux hc.cont hc.pos)

theorem energy_nonneg (ht : s ∈ Icc b.start b.stop) (hm : 0 ≤ m s)
    (hpoint : ∀ z ∈ Icc b.lo b.hi, k.AtPoint ε M L (event s z)) :
    0 ≤ k.energy b m s := by
  rw [← h.energy_eq m ht]
  exact setIntegral_nonneg measurableSet_Icc fun z hz =>
    mul_nonneg (sq_nonneg _) ((hpoint z hz).density_nonneg hm)

theorem bulk_joint (r v : ℝ) : b.Joint (k.bulk r v) :=
  ((signed_joint h.low r v).add (signed_joint h.high r v)).add (signed_joint h.aux r v)

theorem rate (hs : s ∈ Ico b.start b.stop) (hm : 0 < m s)
    (hd : HasDerivWithinAt m v (Ici s) s) :
    HasDerivWithinAt (k.energy b m)
      (b.mass (k.bulk (m s) v) s + k.faces b (m s) s) (Ici s) s := by
  have hs' := Ico_subset_Icc_self hs
  have hl := signed_joint h.low (m s) v
  have hh := signed_joint h.high (m s) v
  have ha := signed_joint h.aux (m s) v
  have hr := ((part_rate h.low hs hm hd).add (part_rate h.high hs hm hd)).add
    (part_rate h.aux hs hm hd)
  unfold bulk faces
  rw [(hl.add hh).mass_add ha hs', hl.mass_add hh hs',
    add_add_add_comm, add_add_add_comm
      (b.mass (signed (Hierarchy.lower k.N) k.lowFlux (m s) v) s)]
  exact hr

/-- The source need only be bounded after integration in space.
There is no regularity assumption on the derivative of m. -/
theorem integrated
    (hc : Time.Clock m b.start b.stop c₀)
    (hp : b.On (k.AtPoint ε M L))
    {D : ℝ → ℝ} (hD : ContinuousOn D (Icc b.start b.stop))
    (hD₀ : ∀ s ∈ Icc b.start b.stop, 0 ≤ D s)
    {G₉ G₄ G₁ Λ : ℝ} (h₉ : 0 ≤ G₉) (h₄ : 0 ≤ G₄) (h₁ : 0 ≤ G₁) (hΛ : 0 ≤ Λ)
    (hwork : ∀ s ∈ Ico b.start b.stop, ∀ v, HasDerivWithinAt m v (Ici s) s → v ≤ -c₀ →
      b.mass (k.bulk (m s) v) s + k.faces b (m s) s + D s ≤
        combinedRate G₉ G₄ G₁ (m s) * k.energy b m s + Λ)
    (hs : s ∈ Icc b.start b.stop) :
    k.energy b m s + (∫ u in b.start..s, D u) ≤
      Real.exp (combinedPotential G₉ G₄ G₁ c₀ (m b.start)) *
        (k.energy b m b.start + Λ * (s-b.start)) := by
  apply accumulate_combined hc h₉ h₄ h₁ hΛ (h.energy_cont hc) hD
    (fun t ht => ⟨h.energy_nonneg ht (hc.pos t ht).le (hp t ht), hD₀ t ht⟩) _ hs
  intro t ht
  obtain ⟨w,hw,hw'⟩ := hc.falls t ht
  exact ⟨_,h.rate ht (hc.pos t (Ico_subset_Icc_self ht)) hw,hwork t ht w hw hw'⟩

/-- The density comparison is used only after all critical transfers
have been included in the signed left side. -/
theorem pointwise
    (hc : Time.Clock m b.start b.stop c₀)
    (hp : b.On (k.AtPoint ε M L))
    {D : ℝ → Point → ℝ} (hD : ∀ s ∈ Icc b.start b.stop, b.Joint (D s))
    (hD₀ : ∀ s ∈ Icc b.start b.stop, ∀ z ∈ Icc b.lo b.hi, 0 ≤ D s (event s z))
    (hDc : ContinuousOn (fun s => b.mass (D s) s) (Icc b.start b.stop))
    {G₉ G₄ G₁ Λ : ℝ} (h₉ : 0 ≤ G₉) (h₄ : 0 ≤ G₄) (h₁ : 0 ≤ G₁) (hΛ : 0 ≤ Λ)
    (hface : ∀ s ∈ Ico b.start b.stop, k.faces b (m s) s ≤ Λ)
    (hwork : ∀ s ∈ Ico b.start b.stop, ∀ v, HasDerivWithinAt m v (Ici s) s → v ≤ -c₀ →
      ∀ z ∈ Icc b.lo b.hi, let x := event s z
        k.bulk (m s) v x + D s x ≤ combinedRate G₉ G₄ G₁ (m s) *
          (pulledScaledSize k.q k.F ε k.N (m s) x)^2)
    (hs : s ∈ Icc b.start b.stop) :
    let C := cost M L
    k.energy b m s + (∫ u in b.start..s, b.mass (D u) u) ≤
      Real.exp (combinedPotential (C*G₉) (C*G₄) (C*G₁) c₀ (m b.start)) *
        (k.energy b m b.start + Λ * (s-b.start)) := by
  intro C
  obtain ⟨_,_,_,hT,_⟩ := (hp b.start (left_mem_Icc.mpr b.time) b.lo
    (left_mem_Icc.mpr b.sides)).test
  have hC : 0 ≤ C := zero_le_one.trans (cost_one hT.major hT.metric)
  have hW (u : ℝ) (hu : u ∈ Icc b.start b.stop) : 0 ≤ b.mass (D u) u :=
    setIntegral_nonneg measurableSet_Icc fun z hz => mul_nonneg (sq_nonneg _) (hD₀ u hu z hz)
  apply h.integrated hc hp hDc hW (mul_nonneg hC h₉) (mul_nonneg hC h₄)
    (mul_nonneg hC h₁) hΛ _ hs
  intro u hu w hw hv
  have hu' := Ico_subset_Icc_self hu
  let A := combinedRate G₉ G₄ G₁ (m u)
  let B := combinedRate (C*G₉) (C*G₄) (C*G₁) (m u)
  have hA : 0 ≤ A := by
    have hm := hc.pos u hu'
    unfold A combinedRate
    positivity
  have he : B = A*C := by unfold B A combinedRate; ring
  have hh := h.bulk_joint (m u) w
  have hL : b.mass (fun x => k.bulk (m u) w x + D u x) u ≤
      b.mass (fun x => B * k.density (m u) x) u := by
    apply setIntegral_mono_on ((hh.add (hD u hu')).integrable hu')
      (((h.density_joint (m u)).const_mul B).integrable hu') measurableSet_Icc
    intro z hz
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [he,mul_assoc]
    exact (hwork u hu w hw hv z hz).trans
      (mul_le_mul_of_nonneg_left ((hp u hu' z hz).packed (hc.pos u hu').le) hA)
  rw [hh.mass_add (hD u hu') hu', b.mass_const_mul, h.energy_eq m hu'] at hL
  rw [add_right_comm]
  exact add_le_add hL (hface u hu)

end Regular
end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.Regular.rate
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.Regular.pointwise
