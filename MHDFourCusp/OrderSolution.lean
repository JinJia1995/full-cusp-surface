import MHDFourCusp.OrderFirst

/-!
# Reading the predicted order on the greatest development of each perturbed datum
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.General.Prescribed
open Cusp Filter Set Topology
open scoped ContDiff

open Comparison
open FullBoundary (Development)
open FullAtlas (event)
open FullCover (Angles)
open MHDFourCusp.Cauchy (SurfaceData)
open CartesianEnergy.Sobolev (H embed representative surface)
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 1150
variable {I : Family → Set ℝ} {a α σ : Family → ℝ} {s : Schedule}
    {l : Layout I a} {A C ε ρ t : ℝ} {d : PlaneBounds}
    {r : Rank} {T X : SurfaceData} {m N P : ℕ}

/-- The strict order, extreme values and missing set refer to one and the
same solution, including for nonplanar perturbations. -/
def Layout.Solution (l : Layout I a) (s : Schedule) (r : Rank) (m : ℕ)
    (d : PlaneBounds) (A ρ ε : ℝ) (ξ : PressureEnergy.Space → State) : Prop :=
  ∃ τ y x t₀ G H₀ U, PlaneResult 1 (l.datumFamily s) ε ρ d (l.predict s) τ y x t₀ G H₀ U ∧
  ∃ u : Development (Cauchy.problem (Metric.ball (background 1) ρ)
      (cauchyDatum 1 (l.datumFamily s) ε ξ)),
    (∀ w z, u.sol (event 0 w z) =
        background 1 + ε • l.datumFamily s w + ξ (Cartesian.joinSpace 2 (w,z))) ∧
    (∀ z ∈ u.dom, 0 < u.sol z p) ∧
  ∃ T X R t, RoofResult u 1 ε ρ d (l.predict s) τ x T X R ∧
    CompleteSlice u T X t (regularSlice u 1 ρ) ∧ t₀-ε^50/2 ≤ t ∧ t ≤ t₀+ε^50 ∧
    Pairwise (fun i j => Disjoint (surface T X i) (surface T X j)) ∧
    Location (2*d.C+3) ε a (targets s) (l.shift s) T X ∧
    (∀ i j, i.index < j.index → ∀ w z, 4/(5*ε) < X j z-X i w) ∧
    (∀ i j, r i < r j ↔ ∀ w z, T i w < T j z) ∧
    (∀ i j, r i < r j → ∃ w z, (∀ q, T i q ≤ T i w) ∧ (∀ q, T j z ≤ T j q) ∧
      delta r (targets s)/(2*ε) ≤ T j z-T i w ∧
      |(T j z-T i w) - ((targets s j-targets s i)/ε+l.shift s j-l.shift s i)| ≤
        2*(2*d.C+3)*ε) ∧
    (∃ z, t = T (r.symm 0) z) ∧ (∀ i z, t = T i z → r i = 0) ∧
    (∀ w z, event t w z ∉ u.dom ↔ t = T (r.symm 0) z ∧ w = X (r.symm 0) z) ∧
    ContDiff ℝ (m+1 : ℕ) (fun z : ℝ × Angles => R z.1 z.2) ∧
    ∀ i, ∃ b c e, IncomingSurface m u i b c e 1 ε (τ i-ε^50) (T i) (X i) ∧
      Comparison.PhysicalChart m u i e A 1 ε (τ i-ε^50) (T i) (X i)

theorem Layout.Realizes.solution
    (h : l.Realizes s m N P d A ρ (delta r (targets s)) ε)
    (ho : Strict r (targets s)) (he : 0 < ε) {Q : ℕ} (hq : P ≤ Q)
    {Z : H N} (hZ : Z ∈ Metric.ball (0 : H N) (ε^Q)) :
    l.Solution s r m d A ρ ε (representative (embed N Z)) := by
  obtain ⟨τ,y,x,t₀,G,H₀,U,plane,b,c,e,solve⟩ := h
  obtain ⟨_,_,_,_,_,u,trace,T,X,R,t,roof,sl,lo,hi,disj,order,reg,hits⟩ :=
    (solve Q hq).2.2 Z hZ
  obtain ⟨hit,only,miss⟩ := order.first_slice ho sl
  exact ⟨τ,y,x,t₀,G,H₀,U,plane,u,trace,pressure_positive plane.neighborhood,
    T,X,R,t,roof,sl,lo,hi,disj,order.location,order.space,
    fun _ _ => order.ranked_iff ho he,fun _ _ => order.ranked ho,hit,only,miss,reg,
    fun i => ⟨b i,c i,e i,hits i⟩⟩

end MHDFourCusp.MHD.General.Prescribed
end

#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.Realizes.solution
