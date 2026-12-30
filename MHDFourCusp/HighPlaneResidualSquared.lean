import MHDFourCusp.HighEntrance
import MHDFourCusp.SmallJetPlane

/-! Optional stronger order-bounded residual estimate: V and W are O(ε²), not merely O(ε). -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Dilation
open Cusp Chain Filter Set Topology
open MHD MHD.PlaneEquations MHD.Pressure MHD.PressureWord Regional
open scoped ContDiff
variable {i : Family} {ρ L B : ℝ}
local notation "Σ₀" => Sample i ρ L B
local notation "𝓕" => Sample.incoming i ρ L B

theorem scaledWeakJets₂ (n : ℕ) :
    PlaneJets 𝓕 original n (fun c : Σ₀ => fun z => (c.ε^2)⁻¹ • c.weak z) := by
  apply PlaneJets.pi
  intro j
  apply old_scaled (f := fun c z => c.weak z j) (w := fun c => (c.ε^2)⁻¹)
    (D := 1) n (.weak j) (fun c => contDiffOn_pi.mp c.w.ch.other.smooth j)
    (fun c z hz => congrFun (c.w.ch.other.eq hz) j)
  intro c
  change |(c.ε^2)⁻¹| * c.ε^3 ≤ 1
  rw [abs_of_pos (inv_pos.mpr (pow_pos c.pos 2)),
    show c.ε^3 = c.ε^2*c.ε by ring, ← mul_assoc,
    inv_mul_cancel₀ (pow_pos c.pos 2).ne', one_mul]
  exact c.small

theorem scaledResidualJets₂ (n : ℕ) :
    PlaneJets 𝓕 original n (fun c : Σ₀ => fun z => (c.ε^2)⁻¹ • oldResidual c z) := by
  have hg := (state_jets (i := i) (ρ := ρ) (L := L) (B := B) n).prod (scaledWeakJets₂ n)
  have hw : Tendsto (fun c : Σ₀ => (c.ε^2)⁻¹ • c.weak (original c)) 𝓕 (𝓝 0) := by
    simpa only [Sample.W₂, original] using (Sample.tend_W₂ (i := i) (ρ := ρ) (L := L) (B := B))
  have ht : Tendsto (fun c : Σ₀ => (c.w.ch.state (original c),(c.ε^2)⁻¹ • c.weak (original c)))
      𝓕 (𝓝 (rest,0)) := (Sample.tend_Z (i := i) (ρ := ρ) (L := L) (B := B)).prodMk_nhds hw
  have hh := hg.smooth (G := regular i (row (slope i))) ht
    (regular_smooth rest_oblique (row_ne i rest_oblique.1 (slope_ne i)))
    (fun c => regular_smooth (c.w.state_domain c.box)
      (row_ne i (c.w.state_domain c.box).1 (slope_ne i)))
  exact hh.congr fun c => Eventually.of_forall fun z =>
    regular_smul i (c.w.ch.state z) (c.weak z) (c.ε^2)⁻¹ (slope i)

theorem scaledPlaneResidual₂ (α : Word) :
    Uniform 𝓕 (fun c : Σ₀ => jet α (fun z => (c.ε^2)⁻¹ • c.w.V (planeProj z)) c.p) := by
  have hh := lift_bound (scaledResidualJets₂ (i := i) (ρ := ρ) (L := L) (B := B) α.length)
    α le_rfl
  apply hh.congr
  refine Eventually.of_forall fun c => ?_
  have hfun : liftOld c (fun z => (c.ε^2)⁻¹ • oldResidual c z) =
      fun z => (c.ε^2)⁻¹ • c.w.V (planeProj z) := by
    funext z
    exact congrArg (fun q : Q => (c.ε^2)⁻¹ • q.2.2.1)
      (congrFun (old_state_eq c) z)
  exact congrArg (fun f : PressureWord.Point → State => jet α f c.p) hfun


/-- The full residual consists of the two state-column slots. -/
def residualProj₂ : Q →L[ℝ] H :=
  (ContinuousLinearMap.snd ℝ (ℝ × PressureRows.Slopes) H).comp
    (ContinuousLinearMap.snd ℝ State ((ℝ × PressureRows.Slopes) × H))

private theorem residualProj₂_diff (a b : Q) :
    ‖residualProj₂ a - residualProj₂ b‖ ≤ ‖a-b‖ := by
  rw [← map_sub]
  exact (norm_snd_le (a-b).2).trans (norm_snd_le (a-b))

theorem reference_residual_word₂ (c : Σ₀) (α : Word) (C : ℝ)
    (h : ‖jet α (fun z => (c.ε^2)⁻¹ • c.w.V (planeProj z)) c.p‖ ≤ C) :
    ‖(jet α (planeState c.w ∘ planeProj) c.p).2.2‖ ≤ C*c.ε^2 := by
  let V : PressureWord.Point → State := fun z => c.w.V (planeProj z)
  have hs : ContDiffAt ℝ ∞ V c.p := (reference_state_smooth c).snd.snd.fst
  have hv : ‖jet α V c.p‖ ≤ C*c.ε^2 := by
    have he := jet_linear hs ((c.ε^2)⁻¹ • ContinuousLinearMap.id ℝ State) α
    change jet α (fun z => (c.ε^2)⁻¹ • V z) c.p = (c.ε^2)⁻¹ • jet α V c.p at he
    rw [show (fun z => (c.ε^2)⁻¹ • c.w.V (planeProj z)) =
        (fun z => (c.ε^2)⁻¹ • V z) by rfl,
      he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pow_pos c.pos 2))] at h
    exact ((inv_mul_le_iff₀ (pow_pos c.pos 2)).mp h).trans_eq (mul_comm _ _)
  have hp := jet_linear (reference_state_smooth c) residualProj₂ α
  have hk := jet_linear hs (ContinuousLinearMap.inl ℝ State PressureRows.Bundle) α
  rw [show (fun z => residualProj₂ ((planeState c.w ∘ planeProj) z)) =
      (fun z => (ContinuousLinearMap.inl ℝ State PressureRows.Bundle) (V z)) by rfl, hk] at hp
  change (jet α V c.p, (0 : PressureRows.Bundle)) =
      (jet α (planeState c.w ∘ planeProj) c.p).2.2 at hp
  rw [← hp,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
  exact hv

theorem AtLabel.actual_residual₂ {n : ℕ} {c : Σ₀}
    (h : AtLabel c.ε n c.f c.target c.w c.p) (α : Word) (hα : α.length ≤ n) (C : ℝ)
    (hv : ‖jet α (fun z => (c.ε^2)⁻¹ • c.w.V (planeProj z)) c.p‖ ≤ C) :
    ‖(jet α (state c.f) c.target).2.2‖ ≤ (C+1)*c.ε^2 := by
  have hd := (residualProj₂_diff (jet α (state c.f) c.target)
    (jet α (planeState c.w ∘ planeProj) c.p)).trans (h.packed α hα)
  change ‖(jet α (state c.f) c.target).2.2 -
    (jet α (planeState c.w ∘ planeProj) c.p).2.2‖ ≤ c.ε^60 at hd
  have href := reference_residual_word₂ c α C hv
  have hs := pow_le_pow_of_le_one c.pos.le c.small (by decide : 2 ≤ 60)
  rw [add_mul,one_mul]
  exact (sub_le_iff_le_add.mp ((norm_sub_norm_le _ _).trans hd)).trans
    (by linarith only [href,hs])

theorem scaled_plane_residual_bounds₂ (i : Family) (ρ L B : ℝ) (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∃ W ∈ 𝓝[>] (0:ℝ),
      ∀ c : Sample i ρ L B, c.ε ∈ W → ∀ α : Word, α.length ≤ n →
        ‖jet α (fun z => (c.ε^2)⁻¹ • c.w.V (planeProj z)) c.p‖ ≤ C := by
  let I := StripNorm.words Index n
  let u (c : Sample i ρ L B) (α : I) := jet α.val (fun z => (c.ε^2)⁻¹ • c.w.V (planeProj z)) c.p
  have hu : Uniform (Sample.incoming i ρ L B) u :=
    Uniform.pi (fun α => scaledPlaneResidual₂ α.val)
  obtain ⟨C,_,W,hW,hw⟩ := hu
  refine ⟨max 1 C,le_max_left _ _,W,hW,?_⟩
  intro c hc α hα
  exact (norm_le_pi_norm (u c) ⟨α,StripNorm.mem_words.mpr hα⟩).trans
    ((hw hc).trans (le_max_right _ _))


/-- Fixed compactness bound on the plane residuals, before choosing
the actual amplitude. -/
def ResidualTest₂ (i : Family) (ρ L B ε C : ℝ) (n : ℕ) : Prop :=
  ∀ c : Sample i ρ L B, c.ε = ε → ∀ α : Word, α.length ≤ n →
    ‖jet α (fun z => (c.ε^2)⁻¹ • c.w.V (planeProj z)) c.p‖ ≤ C

theorem residual_test₂ (i : Family) (ρ L B : ℝ) (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ResidualTest₂ i ρ L B ε C n := by
  obtain ⟨C,hC,W,hW,h⟩ := scaled_plane_residual_bounds₂ i ρ L B n
  have hw : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ W := hW
  exact ⟨C,hC,hw.mono fun _ hε c he α ha => h c (by simpa only [he] using hε) α ha⟩

end MHDFourCusp.Terminal.EntranceCell.Dilation
end


namespace MHDFourCusp.Terminal.EntranceCell.Dilation
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (perturbedProblem)
open ClockVariation
open MHD.PressureEnergy (Box)
open MHD.PressureWord
variable {ε D r R ρ L F ζ s b l δ κ M K : ℝ} {N q p₀ P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}

theorem Test.applyResidual₂_le {A V C₀ : ℝ} {n m : ℕ} {B : Box}
    (p : Test i ρ L V r ε A n) (pV : ResidualTest₂ i ρ L V ε C₀ m)
    (hm : m ≤ n)
    (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
    (g : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
    (hN : n+4 ≤ N) (hq : 320+206*n ≤ q) (hV : ∃ Z, Regional.Control ε Z V)
    (hf : L*ε < (fixedSelection i).r) (hw : δ ≤ ρ/4) (fit : Fits ε (τ i) δ B)
    (c : Cell q ρ L κ M K B u w) :
    B.On (fun z => ∀ α : Word, α.length ≤ m →
      ‖(jet α (state (chart u w ρ)) z).2.2‖ ≤ (C₀+1)*ε^2) := by
  have test (s : ℝ) (hs : s ∈ interior (Times ε τ i)) (l : ℝ) (hl : |l| < ρ/2) (y : Y 2)
      (hp : AtPoint q ρ L κ M u w (event s l y)) :
      ∀ α : Word, α.length ≤ m →
        ‖(jet α (state (chart u w ρ)) (event s l y)).2.2‖ ≤ (C₀+1)*ε^2 := by
    let e : Sample i ρ L V :=
      ⟨ε,D,r,R,F,ζ,N,q,p₀,P,C,τ,a,x,T,U,d,ξ,u,w,t,s,l,y,h,g,hg,by omega,hV,hs,hl,
        hp.smooth,hp.gap,hf⟩
    have ht := p.bound e rfl rfl hN hq
    intro α ha
    exact ht.1.actual_residual₂ α (ha.trans hm) C₀ (pV e rfl α ha)
  intro s hs z hz
  have ht : s ∈ interior (Times ε τ i) := by
    rw [Times,interior_Icc]
    exact ⟨by linarith only [fit.start,hs.1,h.time.short],hs.2.trans_lt fit.stop⟩
  have hp := c.points s hs z hz
  rw [ClockVariation.space_event] at hp ⊢
  exact test s ht _ (inner_label g.size.1 (abs_le.mp ((fit.labels hz).trans hw))) _ hp

end MHDFourCusp.Terminal.EntranceCell.Dilation

#print axioms MHDFourCusp.Terminal.EntranceCell.Dilation.Test.applyResidual₂_le
