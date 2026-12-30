import MHDFourCusp.GeneralJetCorrection
import MHDFourCusp.GeneralJetSeparated
import MHDFourCusp.GeneralLateDrift

/-!
# The second-order physical compression on each principal ray

Evaluate the outgoing genuine rate at the common separation section
of the actual solution. The drift and foreign-wave error on that ray
are cubic, so the estimate survives one time integration of length L/ε.
-/

set_option autoImplicit false
set_option maxHeartbeats 580000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology Triple
open PlaneRays (Profile Background X α event Entrance)
open PlaneFlow (Below)
open PlaneEquations (Point pulled amplitude)
open Interaction (spacing)
open Mixed (time)
open scoped ContDiff

theorem main_lift {T : ℝ → ℝ} {K : Set State} {U : Profile} {b : ℝ}
    {z : Point} {s : ℝ} {i : Family}
    (bg : Background T U b K) (hz : Below T z) (hs : s ∈ Icc 0 z.1) :
    let y := (s,α U i z)
    lift (0,1) (mainRate i U (X U i)) y =
      product (Triple.map (genuine i) (lift (0,1) (pulled U (X U i)) y))
        (lift (0,1) (amplitude i U (X U i)) y) := by
  obtain ⟨hv,_,hu⟩ := (smooth_ray bg hz i hs).self_of_nhds
  have hg : ContDiffAt ℝ ∞ (genuine i) (pulled U (X U i) (s,α U i z)) :=
    PlaneEquations.speedDerivative_smooth i i
      (bg.physical _ (bg.event_below i hz hs)).admissible
  exact (lift_product (0,1) (hg.comp _ hu) hv).trans
    (congrArg (fun x => product x _) (lift_comp (0,1) hu hg))

theorem three_errors {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y z u v : E} {D C ε : ℝ}
    (h₁ : ‖x-y‖ ≤ D*ε^3) (h₂ : ‖y-z‖ ≤ D*ε^3) (h₃ : ‖z-u-v‖ ≤ C*ε^3) :
    ‖x-u-v‖ ≤ (2*D+C)*ε^3 := by
  rw [show x-u-v = ((x-y)+(y-z))+(z-u-v) by abel]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq (by ring))

theorem compression_rate {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {b : P → ℝ} {φ : P → ℝ → State} {R A τ δ L : ℝ} {K : Set State}
    (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (h : ∀ p, PlaneProfile (φ p)) (hf : ∀ n, Continuous (jet h n))
    (hr : 0 ≤ R) (hs : ∀ p x, R < |x| → φ p x = 0)
    (hk : IsCompact K) (hv : Convex ℝ K) (hz : K ⊆ zone)
    (hK : ∀ p, background (b p) ∈ K)
    (e : Entrance K τ A δ) (ha : R * Entry.radius δ 3 < A)
    (hA : R ≤ A) (ht : 4*A < τ) (hl : 0 ≤ L) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p T U,
      Background T U (b p) K → (∀ x, 0 < T x) →
      (∀ x, U (0,x) = data (b p) (φ p) ε x) →
      ∀ z, Below T z → τ ≤ z.1 → z.1-τ ≤ L/ε → ∀ i, |α U i z| ≤ A →
        ∀ s ∈ Icc τ z.1,
        let a := α U i z
        ‖lift (0,1) (time (spacing (X U i))) (s,a) -
          ε • Triple.trace (compression (background (b p)) (φ p) i) a -
          ε^2 • Triple.trace (Q (b p) (φ p) i) a‖ ≤ E*ε^3 := by
  have ho : K ⊆ oblique := fun _ hu => (hz hu).1
  obtain ⟨B,hB,inlet⟩ := entrance_jets hb hc h hf hr hs hk hv ho hK hA ht
  obtain ⟨C,hC,cost⟩ := corrected_product hb hc h hf hs hk hv ho hK A hB.le
  obtain ⟨D,hD,drift⟩ := late_drift hb hc h hf hr hs hk hz e ha hl
  refine ⟨2*D+C,by positivity,?_⟩
  filter_upwards [inlet,drift,Ioo_mem_nhdsGT zero_lt_one] with ε bound late he
  intro p T U bg hp h₀ z hbelow hτ hL i hi s hseg
  obtain ⟨hd,hf'⟩ := late p T U bg hp h₀ z hbelow hτ hL i hi
  have hy : τ ∈ Icc 0 z.1 := ⟨e.time_pos.le,hτ⟩
  have hw := bg.event_below i hbelow hy
  have hw' := bg.own_label i hbelow hy
  have hh := bound p T U bg hp h₀ _ hw rfl i (by rwa [hw'])
  rw [hw'] at hh
  obtain ⟨h₁,_,h₃⟩ := hh
  have hcost := cost p i _ hi ε he.1 he.2.le _ (bg.states _ hw) _ h₃ h₁
  rw [←main_lift bg hbelow hy] at hcost
  refine three_errors ?_ hf' hcost
  exact scalar_le.mpr ⟨(hd 0 (by decide) s hseg).2,
    (hd 1 (by decide) s hseg).2,(hd 2 le_rfl s hseg).2⟩

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.compression_rate
