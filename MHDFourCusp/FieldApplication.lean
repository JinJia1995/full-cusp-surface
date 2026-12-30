import MHDFourCusp.FieldUniformOrders

/-!
# The single-profile theorem and the explicit compactly supported pressure data
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1200
variable {V : ℝ → ℝ} {q b : ℝ}

theorem formation_field (m : ℕ) (h : Shape V q) (hv : ∀ x, 0 ≤ V x) :
    (0 < deriv (fun b => difference b (strength V q)) b₀ ∧
      ν V q = -sigma V q b₀ / deriv (fun b => difference b (strength V q)) b₀) ∧
    ∃ H > (0:ℝ), (tail V q ≤ 396/100 * V q →
      0 < ν V q ∧ 2*H ≤ -sigma V q b₀) ∧
    ∃ C > (0:ℝ),
    ∃ d : PlaneBounds, ∃ K > (0:ℝ), ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
    ∀ N ≥ N₀, ∃ P : ℕ, 0 < P ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
    ∀ δ > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀, ∀ b : ↥fields, ∃ t y x l R G U,
      PlaneResult b (pulse V) ε ρ d (prediction h b.property) t y x l R G U ∧
      BallWith (Orders V q b ε K C δ H) b q ε ρ A K (max m 16) N P V d
        (prediction h b.property) t x l := by
  obtain ⟨D,_,hs⟩ := support_radius h.plane
  have jets : ∀ n, Continuous (jet (φ := fun _ : Unit => pulse V) (fun _ => h.plane) n) :=
    fun n => continuous_const (y := jet (φ := fun _ : Unit => pulse V) (fun _ => h.plane) n ())
  obtain ⟨g,H,hH,bound,C,hC,d,K,hK,ρ₀,hρ₀,N₀,hN₀,go⟩ :=
    formation_field_uniform m (I := Unit) (V := fun _ => V) (q := fun _ => q)
      (fun _ => h) (fun _ => hv) jets (fun _ => hs)
  refine ⟨g (),H,hH,bound (),C,hC,d,K,hK,ρ₀,hρ₀,N₀,hN₀,?_⟩
  intro N hN
  obtain ⟨P,hP,all⟩ := go N hN
  refine ⟨P,hP,?_⟩
  intro ρ hρ
  obtain ⟨A,hA,get⟩ := all ρ hρ
  refine ⟨A,hA,?_⟩
  intro δ hδ
  obtain ⟨ε₀,hε₀,run⟩ := get δ hδ
  exact ⟨ε₀,hε₀,fun ε hε => run ε hε ()⟩

theorem formation_field_bump (m : ℕ) :
    (∀ d : ℝ, polynomial d = 0 ↔ d = b₀^2) ∧
    102451/100000 < b₀ ∧ b₀ < 102453/100000 ∧
    tail Bump.ψ Bump.q = Bump.ψ Bump.q ∧ 0 < ν Bump.ψ Bump.q ∧
    (0 < deriv (fun b => difference b (strength Bump.ψ Bump.q)) b₀ ∧
      ν Bump.ψ Bump.q = -sigma Bump.ψ Bump.q b₀ / deriv (fun b => difference b (strength Bump.ψ Bump.q)) b₀) ∧
    ∃ H > (0:ℝ), 2*H ≤ -sigma Bump.ψ Bump.q b₀ ∧
    ∃ C > (0:ℝ),
    ∃ d : PlaneBounds, ∃ K > (0:ℝ), ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
    ∀ N ≥ N₀, ∃ P : ℕ, 0 < P ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
    ∀ δ > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀, ∀ b : ↥fields, ∃ t y x l R G U,
      PlaneResult b (pulse Bump.ψ) ε ρ d (prediction bump b.property) t y x l R G U ∧
      BallWith (Orders Bump.ψ Bump.q b ε K C δ H)
        b Bump.q ε ρ A K (max m 16) N P Bump.ψ d
        (prediction bump b.property) t x l := by
  obtain ⟨der,H,hH,test,rest⟩ := formation_field m bump bump_nonnegative
  exact ⟨fun d => by rw [critical_sq,root_iff],critical_bounds.1,critical_bounds.2,
    bump_tail,(test bump_test).1,der,H,hH,(test bump_test).2,rest⟩

theorem bump_earlier {ε K C δ H t : ℝ} {T : Cauchy.SurfaceData}
    (o : Orders Bump.ψ Bump.q b₀ ε K C δ H T t) : Earlier T 1 (-1) H :=
  (o.2 rfl bump_test).2

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.formation_field
#print axioms MHDFourCusp.MHD.General.SingleBump.formation_field_bump
#print axioms MHDFourCusp.MHD.General.SingleBump.bump_earlier
