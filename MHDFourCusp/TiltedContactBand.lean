import MHDFourCusp.TiltedContactAdmissible
import MHDFourCusp.TiltedContactMatch
import MHDFourCusp.TiltedContactProfile
import MHDFourCusp.TiltedMovingPositionBound
import MHDFourCusp.TiltedMovingRates

/-!
# One physical band up to a moving graph

We retain the actual contact pencil in all the estimates. In particular
the displacement, top time and width of the vertical columns use the
same terminal label. The smallness threshold is uniform over all
angles, perturbations, and developments.
-/
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 180000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open FullAtlas (event)
open PressureRows (Chart label)
open Collar (fixedEigen)
open CartesianEnergy (perturbedProblem)
open Cauchy.CuspRoof (lift)
open scoped ContDiff

theorem Budget.column_graph (v : Budget) (i : Family) {k P : ℝ} (hk : 0 < k)
    (hP : 0 < P) (M : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ r c A lo hi : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε (ε*P) v a b T Y),
      0 < t₀ → 0 < r → a 0 = -r → b 0 = r →
      (∀ j : Fin 2, a j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
      Source u q₀ t₀ ε c k A a b → q₀.e = (fixedEigen i).scaled ε →
      (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε) →
      0 < lo → hi ≤ 2*ε^50 → ContactGraph u q₀ t₀ (ε*P) lo hi T Y →
      let X := fun y => label (Y y)
      let w := columnWidth k v.Δ*ε^6
      ContDiff ℝ 10 h.label ∧ ContDiff ℝ 11 T ∧ ContDiff ℝ 10 X ∧
      (∀ j y, X (Terminal.turn j y) = X y) ∧
      (∀ p q, Cauchy.top (lift (ε^50) w T X) p - Cauchy.top (lift (ε^50) w T X) q ≤ 1/64*dist p q) ∧
      (∀ x y, |x-X y| < w → ∀ t ∈ Ico 0 (t₀+T y), event t x y ∈ u.dom) := by
  obtain ⟨C,hC,price⟩ := v.position_small i hk M
  obtain ⟨K,H,_,_,profile⟩ := v.columns i hk M
  filter_upwards [v.time_regular i hk,price,v.periodic_coordinates i hk,
    Cauchy.CuspRoof.one hP (columnWidth_pos hk v.hΔ) hC,profile] with ε reg pos per slope cols
  intro ξ u q₀ a b t₀ r c A lo hi T Y h start hr left right down up src row init min max g X w
  obtain ⟨sl,st,_⟩ := reg h hr left right down up src
  obtain ⟨sx,px⟩ := pos h start hr left right down up src row init
  refine ⟨sl,st,sx,fun j y =>
    (per h hr left right src (fun j y => g.periodic j y) j y).2,?_,?_⟩
  · exact slope max (fun y => ⟨min.trans_le (g.bounds y).1,(g.bounds y).2⟩) g.slope sx px
  · intro x y hx
    obtain ⟨_,_,_,_,_,_,physical⟩ := cols h (fun _ => rfl) hr left right src row init y
    exact (physical x hx).1

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.column_graph
