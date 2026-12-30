import MHDFourCusp.GeneralJetSection

/-!
# Accurate physical entrance jets for general plane data

For fixed separation time τ we obtain V₂ in the amplitude, the
linear-in-time compression and the B correction in the spacing,
and the first variation of the full physical state. All errors
include two label derivatives and the constants are uniform on
the prescribed compact family before selecting a development.
-/

set_option autoImplicit false
set_option maxHeartbeats 610000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology Triple
open PlaneRays (Profile Background X α)
open PlaneFlow (Below)
open PlaneEquations (Point pulled amplitude)
open Interaction (spacing)
open scoped ContDiff

theorem entrance_jets {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {b : P → ℝ} {φ : P → ℝ → State} {R A τ : ℝ} {K : Set State}
    (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (h : ∀ p, PlaneProfile (φ p)) (hf : ∀ n, Continuous (jet h n))
    (hr : 0 ≤ R) (hs : ∀ p x, R < |x| → φ p x = 0)
    (hk : IsCompact K) (hv : Convex ℝ K) (ho : K ⊆ oblique)
    (hK : ∀ p, background (b p) ∈ K) (ha : R ≤ A) (ht : 4*A < τ) :
    ∃ E > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p T U,
      Background T U (b p) K → (∀ x, 0 < T x) →
      (∀ x, U (0,x) = data (b p) (φ p) ε x) →
      ∀ z, Below T z → z.1 = τ → ∀ i, |α U i z| ≤ A →
        let a := α U i z
        let F := projection (b p) (φ p) i
        let u := background (b p)
        ‖lift (0,1) (amplitude i U (X U i)) (τ,a) -
          ε • Triple.trace (deriv F) a - ε^2 • Triple.trace (V₂ (b p) (φ p) i) a‖ ≤ E*ε^3 ∧
        ‖lift (0,1) (spacing (X U i)) (τ,a) - ((1,0,0) : Triple ℝ) -
          ε • Triple.trace (fun y => τ * compression u (φ p) i y + B (b p) (φ p) i y) a‖ ≤ E*ε^2 ∧
        ‖lift (0,1) (pulled U (X U i)) (τ,a) - ((u,0,0) : Triple State) -
          ε • Triple.trace (fun y => F y • column i u) a‖ ≤ E*ε^2 := by
  have hτ : 0 < τ := by linarith only [hr,ha,ht]
  obtain ⟨C,hC,rates⟩ := source_rates hb hc h hf hs hk hv ho hK hτ
  obtain ⟨M,_,hM,_,window⟩ := windows hb hc h hf hs 2 hk ho hτ
  refine ⟨C*τ+M,by positivity,?_⟩
  filter_upwards [rates,window] with ε hrate win
  intro p T U bg hp h₀ z hz he i hi
  have late : 4*(|α U i z|+R)/3 < τ := by linarith only [hi,ha,ht,hr]
  have htime : 8*R/3 ≤ τ := by linarith only [hr,ha,ht]
  obtain ⟨v,j,u⟩ := section_integrals (i := i) bg (hb p) (h p) hz he
    (fun y hy hτ => hrate p T U bg hp h₀ y hy hτ i)
  have vi := amplitude_expansion (win p T U bg hp h₀) hp le_rfl i (α U i z)
  rw [amplitude_coefficient (hb p) (h p) i hr (hs p) htime] at v
  rw [spacing_initial bg hp i,primitive_J (hb p) (h p) hr (hs p) i late] at j
  rw [initial_U bg hp (h p) h₀ i,primitive_U (hb p) (h p) hr (hs p) i late] at u
  have hbound : C*τ*ε^2 ≤ (C*τ+M)*ε^2 :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hM.le) (sq_nonneg _)
  exact ⟨amplitude_chain v vi,j.trans ((show C*ε^2*τ = C*τ*ε^2 by ring).le.trans hbound),
    (state_chain u).trans hbound⟩

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.entrance_jets
