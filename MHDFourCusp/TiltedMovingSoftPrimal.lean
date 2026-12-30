import MHDFourCusp.TiltedMovingSoftValue

/-!
# Value work with independent derivative and spacing scales
-/
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Set Filter Topology
open PressureRows (Chart Axis Eigen D dy db clockChange)
open Divergence (dt)
open Top (ClockProfiles lowerLapse lowerLapse_derivative)
open Top.LowerMaterial
open Top.Joint.Higher (plainRaw plainSize plainDensity plain_geometry_and_state)
open scoped ContDiff

theorem primal_price_at {w m J s S B X u v : ℝ}
    (hw₀ : 0 < w) (hm : 0 < m) (hj : m ≤ J) (hs : 0 ≤ S) (hv : 0 ≤ v)
    (hx : X ≤ 4*u*v) (hu : w^s*u ≤ S) (hb : w^s*(Real.sqrt J*v) ≤ B*S) :
    w^(2*s)*X ≤ 4*B*m^(-(1:ℝ)/2)*S^2 := by
  let b := w^s
  have hw : 0 ≤ b := Real.rpow_nonneg hw₀.le _
  have hp : b*(Real.sqrt m*v) ≤ B*S :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hj) hv) hw).trans hb
  have h := mul_le_mul hu hp (mul_nonneg hw (mul_nonneg (Real.sqrt_nonneg _) hv)) hs
  rw [← sq_weight hw₀.le,neg_div,Real.rpow_neg hm.le,← Real.sqrt_eq_rpow]
  have hr := Real.sqrt_pos.mpr hm
  apply le_of_mul_le_mul_left _ hr
  calc
    _ ≤ Real.sqrt m * (b^2*(4*u*v)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (sq_nonneg b)) hr.le
    _ = 4 * ((b*u)*(b*(Real.sqrt m*v))) := by ring
    _ ≤ 4 * (S * (B*S)) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by field_simp <;> ring

theorem primal_paid_sum_at
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (e : Eigen) (K : Set Q) (N : ℕ) (m w ε U C Γ : ℝ)
    (hN : 0 < N) (hw : w ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (hmin : m ≤ q.J (affineClock t d₀ g x))
    (hJ : q.J (affineClock t d₀ g x) ≤ 1)
    (he : 0 < ε) (he₁ : ε ≤ 1) (hU : 1 ≤ U) (hqe : q.e = e.scaled ε)
    (ht : t dt = 1) (hy : t (dy 0) = 0)
    (hq : Smooth q (affineClock t d₀ g x))
    (hgn : g x ≠ 0) (hg₀ : ∀ᶠ y in 𝓝 x, D dt g y = 0)
    (hgs : ContDiffAt ℝ ∞ g x)
    (hΓ : 0 ≤ Γ)
    (hΓg : ∀ β : Word, 0 < β.length → β.length ≤ N →
      ‖jet β (clockScalar (F := State × ℝ) g) x‖ ≤ Γ)
    (hk : LowerMatrix.normalized ε (state q (affineClock t d₀ g x)) ∈ K)
    (hr : ∀ z ∈ K, (symbols e).RegularAt z)
    (hc : 0 ≤ C) (hC : Composition N N K U C (ValueRate.rhs (symbols e)))
    (hLow : ∀ β : Word, β.length ≤ N → 2*β.length ≤ N+1 →
      w ^ low β * ‖jet β (LowerMatrix.normalized ε ∘ state q ∘ affineClock t d₀ g) x‖ ≤ U) :
    let F := affineClock t d₀ g
    let S := plainSize q F ε N w x
    (∑ α ∈ Hierarchy.positive N, w ^ (2 * power α) *
      |D dt (fun y => ‖(pulledStateJet q F α y).1‖^2 + (pulledPositionJet q F α y)^2) x|) ≤
      ((Hierarchy.positive N).card : ℝ) * (4 * primalRateCost N (C / ε) (g x) Γ) *
        m ^ (-(1:ℝ)/2) * S^2 := by
  intro F S
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hF : ContDiffAt ℝ ∞ F x :=
    (contDiffAt_id.add ((t.contDiff.contDiffAt.mul
      (hgs.sub contDiffAt_const)).smul contDiffAt_const)).add contDiffAt_const
  have hz := hq.packed.comp x hF
  have hΦ := hq.graph.comp x hF
  obtain ⟨hR,hRB⟩ := primal_native_rate_at q F x e K N w ε U C hw.1 hw.2 (hm.trans_le hmin) hJ he he₁ hU hqe
    hz hk hr hC hLow
  let X := 4 * primalRateCost N (C / ε) (g x) Γ * m ^ (-(1:ℝ)/2) * S^2
  refine (Finset.sum_le_sum (g := fun _ => X) ?_).trans_eq ?_
  · intro α hα
    obtain ⟨ha,hn⟩ := primal_positive_lengths hN α hα
    have hb := primal_source_size_at q t d₀ g x α N w ε Γ (C/ε) hw.1 hw.2 (hm.trans_le hmin) hJ hΓ
      (div_nonneg hc he.le) ha hn ht hy hq hgn hg₀ hgs hR hΓg hRB
    have hu := primal_jet_size_at q F x α N ε w hw.1 (hm.le.trans hmin) ha hn hz hΦ
    exact primal_price_at hw.1 hm hmin hS (norm_nonneg _) (primal_density_derivative hz hΦ α) hu hb
  · rw [Finset.sum_const,nsmul_eq_mul]
    unfold X
    ring

theorem primal_paid_family_at
    (e : Eigen) (K : Set Q) (N : ℕ) (U : ℝ) (P : ClockProfiles) (A : Set Point)
    (hN : 0 < N) (hU : 1 ≤ U) (hK : IsCompact K)
    (hr : ∀ z ∈ K, (symbols e).RegularAt z)
    (hA : IsCompact A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ, P.Mem ψ → (∀ z, D dt ψ z = 0) →
    ∀ (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ x : Point) (m w ε : ℝ),
      let g := lowerLapse ψ ε
      let F := affineClock t d₀ g
      x ∈ A → -(1/2 : ℝ) ≤ ε * ψ x →
      w ∈ Ioc (0:ℝ) 1 → 0 < m → m ≤ q.J (F x) → q.J (F x) ≤ 1 →
      0 < ε → ε ≤ 1 → q.e = e.scaled ε → t dt = 1 → t (dy 0) = 0 →
      Smooth q (F x) → LowerMatrix.normalized ε (state q (F x)) ∈ K →
      (∀ β : Word, β.length ≤ N → 2*β.length ≤ N+1 →
        w ^ low β * ‖jet β (LowerMatrix.normalized ε ∘ state q ∘ F) x‖ ≤ U) →
      let S := plainSize q F ε N w x
      let E := ∑ α ∈ Hierarchy.positive N, w ^ (2 * power α) *
        |D dt (fun y => ‖(pulledStateJet q F α y).1‖^2 + (pulledPositionJet q F α y)^2) x|
      E ≤ C / ε * m ^ (-(1:ℝ)/2) * S^2 ∧
      ∀ H : ℝ, 0 ≤ H → m ≤ 2 * H * ε^50 →
        E ≤ C * (2*H)^((2:ℝ)/5) * ε^19 * m^(-(9:ℝ)/10) * S^2 := by
  obtain ⟨C,hc,hC⟩ := primal_composition e K N U hK hr hU
  obtain ⟨L,hL,hl⟩ := primal_profile_family P N hA
  let M := ((Hierarchy.positive N).card : ℝ) * (4 * primalProfileCost N C L)
  have hM : 0 ≤ M := by unfold M primalProfileCost; positivity
  refine ⟨M,hM,?_⟩
  intro ψ hp h₀
  have hψ := hp.smooth
  intro q t d₀ x m w ε g F hx hx₀ hw hm hmin hJ he he₁ hqe ht hy hq hk hLow S E
  have hgn : 1/2 ≤ g x := by unfold g lowerLapse; linarith only [hx₀]
  have hne : g x ≠ 0 := by linarith only [hgn]
  have hg₀ : ∀ᶠ y in 𝓝 x, D dt g y = 0 := by
    refine Eventually.of_forall fun y => ?_
    rw [lowerLapse_derivative ψ ε y _ (hψ.differentiable (by simp) y),h₀,mul_zero]
  have hgs : ContDiffAt ℝ ∞ g x := contDiffAt_const.add (contDiffAt_const.mul hψ.contDiffAt)
  obtain ⟨hG,hΓg⟩ := hl ψ hp ε he.le he₁ x hx
  have hh := primal_paid_sum_at q t d₀ g x e K N m w ε U C (ε * L) hN hw hm hmin hJ
    he he₁ hU hqe ht hy hq hne hg₀ hgs (mul_nonneg he.le hL) hΓg hk hr hc hC hLow
  have hbound : E ≤ M / ε * m ^ (-(1:ℝ)/2) * S^2 := by
    refine hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hm.le _)) (sq_nonneg S))
    have hcost := primal_rate_cost_le N hc hL he he₁ hgn hG
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hcost (by norm_num : (0:ℝ) ≤ 4))
      (Nat.cast_nonneg (Hierarchy.positive N).card)).trans_eq ?_
    unfold M
    ring
  exact ⟨hbound,fun H hH hcap => hbound.trans (primal_amplitude_window hm he hH hM hcap)⟩

end MHDFourCusp.MHD.PressureWord.Recovery.Product
end
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.primal_price_at
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.primal_paid_sum_at
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.primal_paid_family_at
