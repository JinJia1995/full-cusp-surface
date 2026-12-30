import MHDFourCusp.GradientMatrix

/-!
# Formation and the physical gradient from the same plane datum

The time of the first incomplete slice and the full incoming
differential at the later three times refer to the same development.
The position of a pressure minimum may vary with the time slice.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Linearized MHD.Pressure Regional Set Filter Topology
open scoped ContDiff

structure Dynamics (ε D r R ρ L H : ℝ) (C : Family → ℝ) (T : ℝ → ℝ)
    (U : Field) (τ a x : Family → ℝ) (d : Development (planeProblem ε))
    (i : Family) (w : Reference ε 1 R U τ a x i) : Prop where
  reference : Realized ε 1 D r R C T U τ a x d i w
  tube : PhysicalTube ε 1 R ρ L H U τ a x d i w
  radius : 0 < Tube.radius (lower i) ρ
  last : ∀ y ∈ Tube.Labels ρ, w.J (τ i,y) = 0 ↔ y = 0
  eigenline : w.N (τ i,0) = normalized i (w.ch.state (τ i,a i)) (row (denom i ε))
  genuine : w.N (τ i,0) ≠ 0
  center : ∃ m, Center w ρ m
  rank : matrix i (w.ch.state (τ i,a i)) ≠ 0
  limit : ∀ m, Center w ρ m →
    m (τ i) = 0 ∧ Tendsto m (𝓝[<] (τ i)) (𝓝 0) ∧
    Tendsto (fun s => w.Φ (s,m s)) (𝓝[<] (τ i)) (𝓝 (x i)) ∧
    Tendsto (fun s => w.Z (s,m s)) (𝓝[<] (τ i)) (𝓝 (w.ch.state (τ i,a i))) ∧
    ∀ y, Tendsto (fun s => (τ i-s) • fderiv ℝ d.sol (event s (w.Φ (s,m s)) y)) (𝓝[<] (τ i))
      (𝓝 (matrix i (w.ch.state (τ i,a i))))

theorem dynamics {ε D r R ρ L H : ℝ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
    {U : Field} {i : Family} {d : Development (planeProblem ε)} {w : Reference ε 1 R U τ a x i}
    (h : Realized ε 1 D r R C T U τ a x d i w) (hd : Greatest d)
    (g : PhysicalTube ε 1 R ρ L H U τ a x d i w) :
    Dynamics ε D r R ρ L H C T U τ a x d i w := by
  have hz := w.domain (show (τ i,a i) ∈ closed _ _ _ from ⟨right_mem_Ioc.mpr w.ch.start,middle _⟩)
  refine ⟨h,g,Tube.radius_pos (lower_pos i) g.size.1,fun _ hy => g.last_unique hy,
    ?_,?_,g.center_exists,matrix_nonzero i hz,fun m hm =>
      ⟨g.center_last hm,g.center_limit hm,g.center_position hm,g.center_state hm,full_matrix h hd g hm⟩⟩
  · rw [w.N_eq w.center,w.critical.1,zero_smul,add_zero,w.at_contact.2]
  · intro he
    exact w.ne ((w.N_pressure w.center).symm.trans (congrArg (coord p) he))

/-- All constants in the two-sided gradient estimate precede the
amplitude. The two periodic directions are retained throughout. -/
theorem plane_dynamics :
    ∃ (D r R ρ : ℝ) (C L H : Family → ℝ), 0 < D ∧ 0 < r ∧ r ≤ 1 ∧ R ∈ Ioo (0:ℝ) (1/2) ∧
      ρ ∈ Ioo (0:ℝ) (R/4) ∧ (∀ i, 0 < C i ∧ 0 < L i ∧ 0 < H i) ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ T U τ a x d,
        PlaneConclusion ε 1 D r C T U τ a x d ∧
        ∀ i, ∃ w : Reference ε 1 R U τ a x i, Dynamics ε D r R ρ (L i) (H i) C T U τ a x d i w := by
  obtain ⟨D,r,R,C,hD,hr,hr',hR,hC,h⟩ := plane_reference
  obtain ⟨ρ,L,H,hρ,hb,hu⟩ := uniform_tube 1 C hr hR.1
  refine ⟨D,r,R,ρ,C,L,H,hD,hr,hr',hR,hρ,fun i => ⟨hC i,hb i⟩,?_⟩
  filter_upwards [h,hu] with ε he ht
  obtain ⟨T,U,τ,a,x,d,hd,hf⟩ := he
  refine ⟨T,U,τ,a,x,d,hd,fun i => ?_⟩
  obtain ⟨w,hw⟩ := hf i
  exact ⟨w,dynamics hw hd.greatest (ht hw.ready hd i w)⟩

end MHDFourCusp.Terminal
end
