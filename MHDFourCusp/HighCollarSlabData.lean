import MHDFourCusp.HighCollarPlaneBuffer
import MHDFourCusp.HighCollarUniform

/-! A single horizontal slab in Cartesian coordinates lies in the
true entrance, for every transverse point. Its data inherit all the
uniform exterior bounds. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology MHD MHD.Pressure Regional
open Cusp.FullAtlas
open FullBoundary (Development)
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (perturbedProblem spaceJet Word)
open scoped ContDiff
variable {ε D r R ρ L F ζ δ : ℝ} {N q p₀ P : ℕ}
  {C τ a x : Family → ℝ} {T : ℝ → ℝ} {U : PlaneRays.Profile} {i : Family}
  {d : Development (planeProblem ε)} {ξ : PressureEnergy.Space → State}
  {u : Development (perturbedProblem ε ξ)} {w : Reference ε 1 R U τ a x i}
  {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}

theorem slab_label (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
    (g : EntranceStrip N q ρ u d w t)
    (hd : 0 < δ) (hw : δ ≤ ρ/4) (he : ε^26/2 ≤ δ/8)
    {s b : ℝ} (hs : s ∈ Times ε τ i)
    (hb : δ/4 ≤ |b|) (hB : |b| ≤ 5*δ/4) (y : Y 2) :
    let l := pressureLevel u w s y b
    δ/8 ≤ |l| ∧ |l| < ρ/2 ∧ oldLabel u w ρ s l y = b := by
  let l := pressureLevel u w s y b
  have hρ := g.size.1
  have hb' : |b| ≤ ρ := hB.trans (by linarith only [hw,hρ])
  have hdiff : |l-b| ≤ δ/8 :=
    ((g.levels hs y).error b hb').trans ((h.threshold.error (by have := h.gain; omega) i).trans he)
  have hnear := (abs_sub_abs_le_abs_sub l b).trans hdiff
  have hnear' : |b| - |l| ≤ δ / 8 := (abs_sub_abs_le_abs_sub b l).trans (by rwa [abs_sub_comm b l])
  have h₁ : δ/8 ≤ |l| := by linarith only [hnear',hb]
  have h₂ : |l| < ρ/2 := by linarith only [hnear,hB,hw,hρ]
  have ho := g.old hs h₂.le y
  exact ⟨h₁,h₂,(g.levels hs y).strict.injOn (abs_le.mp ho.1.le) (abs_le.mp hb') ho.2.1⟩

theorem slab_representation (g : EntranceStrip N q ρ u d w t)
    (hd : 0 < δ) (hw : δ ≤ ρ/4) {s X : ℝ} (hs : s ∈ Times ε τ i)
    (hx : X ∈ Icc (w.Φ (s,-(5*δ/4))) (w.Φ (s,-(δ/4))) ∨
      X ∈ Icc (w.Φ (s,δ/4)) (w.Φ (s,5*δ/4))) :
    ∃ b, δ/4 ≤ |b| ∧ |b| ≤ 5*δ/4 ∧ w.Φ (s,b) = X := by
  have hρ := g.size.1
  have hsub : Icc (-(5*δ/4)) (5*δ/4) ⊆ Icc (-ρ) ρ := by
    intro z hz
    exact ⟨by linarith only [hz.1,hw,hρ],by linarith only [hz.2,hw,hρ]⟩
  rcases hx with hx|hx
  · have hsub' : Icc (-(5*δ/4)) (-(δ/4)) ⊆ Icc (-ρ) ρ :=
      fun z hz => hsub ⟨hz.1,by linarith only [hz.2,hd]⟩
    obtain ⟨b,hb,hv⟩ := intermediate_value_Icc (by linarith only [hd] : -(5*δ/4) ≤ -(δ/4))
      ((g.position_cont hs).mono hsub') hx
    exact ⟨b,by rw [le_abs]; right; linarith only [hb.2],abs_le.mpr ⟨hb.1,by linarith only [hb.2,hd]⟩,hv⟩
  · have hsub' : Icc (δ/4) (5*δ/4) ⊆ Icc (-ρ) ρ :=
      fun z hz => hsub ⟨by linarith only [hz.1,hd],hz.2⟩
    obtain ⟨b,hb,hv⟩ := intermediate_value_Icc (by linarith only [hd] : δ/4 ≤ 5*δ/4)
      ((g.position_cont hs).mono hsub') hx
    exact ⟨b,by rw [le_abs]; left; exact hb.1,abs_le.mpr ⟨by linarith only [hb.1,hd],hb.2⟩,hv⟩

open Dilation
theorem exterior_slab_from_entrance {V : ℝ} (δ : ℝ) (hd : 0 < δ) (n : ℕ) :
    ∃ C₁ > (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {D r R F ζ : ℝ} {N q p₀ P : ℕ} {C τ a x : Family → ℝ}
      {T : ℝ → ℝ} {U : PlaneRays.Profile} {d : Development (planeProblem ε)}
      {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
      {w : Reference ε 1 R U τ a x i}
      {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}
      {κ M : ℝ},
      FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d →
      EntranceStrip N q ρ u d w t →
      PlaneGap ε 1 R ρ L U τ a x i w →
      (∃ Z, Regional.Control ε Z V) → L*ε < (fixedSelection i).r →
      260 ≤ q → n+3 ≤ N → δ ≤ ρ/4 →
      (∀ s ∈ interior (Times ε τ i), ∀ l, |l| < ρ/2 → ∀ y : Y 2,
        AtPoint q ρ L κ M u w (event s l y)) →
      ∀ s ∈ interior (Times ε τ i), ∀ X : ℝ,
      (X ∈ Icc (w.Φ (s,-(5*δ/4))) (w.Φ (s,-(δ/4))) ∨
       X ∈ Icc (w.Φ (s,δ/4)) (w.Φ (s,5*δ/4))) →
      ∀ y : Y 2, ∀ k ≤ n, ∀ α : Word k,
        ‖spaceJet α (fun z => ε⁻¹ • (u.sol z - MHD.rest)) (event s X y)‖ ≤ C₁ := by
  obtain ⟨C₁,hC₁,h⟩ := actual_collar_entrance (i := i) (ρ := ρ) (L := L) (B := V)
    (δ/2) (half_pos hd) n
  refine ⟨C₁,hC₁,?_⟩
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε^26/2 ≤ δ/8 := by
    apply eventually_nhdsWithin_of_eventually_nhds
    exact (((continuousAt_id.pow 26).div_const 2).eventually_lt continuousAt_const
      (by simpa using (show 0 < δ/8 by positivity))).mono fun ε h => h.le
  filter_upwards [h,he] with ε hε hsmall
  intro D r R F ζ N q p₀ P C τ a x T U d ξ u w t κ M hf g hg hV hflat hq hN hw hain s hs X hx y k hk α
  obtain ⟨b,hb,hB,hX⟩ := slab_representation g hd hw (interior_subset hs) hx
  let l := pressureLevel u w s y b
  obtain ⟨hl,hL,hol⟩ := slab_label hf g hd hw hsmall (interior_subset hs) hb hB y
  have hp := hain s hs l hL y
  let c : Sample i ρ L V :=
    ⟨ε,D,r,R,F,ζ,N,q,p₀,P,C,τ,a,x,T,U,d,ξ,u,w,t,s,l,y,hf,g,hg,hq,hV,hs,hL,
      hp.smooth,hp.gap,hflat⟩
  have h' := hε c rfl (by linarith only [hl] : δ/2/4 ≤ |l|) hN k hk α
  have hcz : c.z = event s X y := by
    change w.base (s,oldLabel u w ρ s l y) y = _
    rw [hol,Window.base,hX]
  rw [hcz] at h'
  exact h'

end MHDFourCusp.Terminal.EntranceCell
end

#print axioms MHDFourCusp.Terminal.EntranceCell.exterior_slab_from_entrance
