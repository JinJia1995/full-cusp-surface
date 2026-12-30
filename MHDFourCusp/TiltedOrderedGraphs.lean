import MHDFourCusp.TiltedOrderedPencil
import MHDFourCusp.TiltedMovingSupport
import MHDFourCusp.TiltedRestart27Four

/-!
# Simultaneous contact with the prescribed number of derivatives

A single slope radius is selected before the four pressure orders.
The witnesses at the end are the actual periodic histories picked by
angular maximization inside the prescribed Cauchy development.
-/
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 9600
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology MHD MHD.PressureWord ClockVariation
open FullBoundary (Development)
open Regional (planeProblem)
open MHD.Linearized (timingData)
open CartesianEnergy (perturbedProblem)
open OrderChoice (Setup)
open MHD.PressureWord.Top.Joint.Fiber (OrderedPencil FourGraphs Budget CenteredPencil
  low_order_threshold lowOrderSetup entrance_order)

theorem OrderChoice.Setup.graphs_from_ordered (p : Setup) (L B₀ : Family → ℝ)
    (hL : ∀ i, 1 ≤ L i) :
    ∃ P₀ > (0:ℝ), ∀ P ≥ P₀, ∀ base tilted : Family → Budget,
    (∀ i, (base i).B₀ = B₀ i ∧ (base i).J₀ = p.K i) →
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {N q : ℕ} {F : ℝ} {p₀ P' : ℕ} {T : ℝ → ℝ} {U : PlaneRays.Profile}
      {τ a x : Family → ℝ} {d : Development (planeProblem ε)}
      {ξ : PressureEnergy.Space → State} (u : Development (perturbedProblem ε ξ))
      (w : ∀ i, Reference ε 1 p.R U τ a x i) (m : ℕ),
      p.cell N q ε F p₀ P' T U τ a x d →
      let B := fun i => box ε (τ i) p.label
      let f := fun i => chart u (w i) p.ρ
      (∀ i, ∃ n Y Z A W X,
        HighCell n q p.ρ p.δ p.L (p.κ i) (p.M i) (p.K i) (p.H i) (p.V i) (p.G i)
          Y Z p.J (p.O i) p.n₀ A W X (B i) u (w i)) →
      (∀ i, Dilation.Measured (B i) (f i) (w i) 13 (L i)) →
      (∀ i, OrderedPencil u (f i) (B i).start i ε P (base i) (tilted i) (B i).lo (B i).hi m) →
      ∃ S X, FourGraphs u f (fun i => (B i).start) ε P S X ∧
        ∀ i, ∃ lo hi : Strip.Point 2, ∃ r > (0:ℝ), Icc lo hi ⊆ Icc (B i).lo (B i).hi ∧
          lo 0 = -r ∧ hi 0 = r ∧ (∀ j : Fin 2, lo j.succ = 0) ∧
          (∀ j : Fin 2, hi j.succ = 2*Real.pi) ∧
          ∃ c : CenteredPencil u (f i) (B i).start i ε (ε*P) (tilted i) lo hi (S i) (X i),
            ∀ z, (c.trial z).N = m := by
  have hK (i : Family) := (p.constants i).2.2.2.1
  obtain ⟨P₀,hP₀,bound⟩ := low_order_threshold L B₀ p.K hL hK
  refine ⟨P₀,hP₀,?_⟩
  intro P hP base tilted same
  let cfg := lowOrderSetup L base hL (fun i => (hK i).trans_eq (same i).2.symm)
  have fee (i : Family) : (cfg i).prices.threshold i ≤ P := bound P hP base same i
  filter_upwards [entrance_order (fun i => |(timingData i).σ|+1),p.measured_entrance L,
    eventually_all.mpr (fun i => (cfg i).cover_periodic i (fee i) (tilted i))]
      with ε order read cover
  intro N q F p₀ P' T U τ a x d ξ u w m h B f high low trials
  obtain ⟨near,started,periodic,source⟩ := read u w h high low
  choose data sub _flat per every using fun i =>
    (trials i).select (w := cfg i) (started i) (fun _ => rfl) (periodic i) (source i)
  choose hi S X cap graph c actual using fun i =>
    cover i (data i) (per i) (fun z p hp => (every i z p hp).2)
  refine ⟨S,X,⟨fun i => ⟨_,_,(data i).flat.pos,cap i,graph i⟩,?_⟩,?_⟩
  · intro i j hij y z
    exact order i j hij _ _ _ _ (near i) (near j)
      ((data i).flat.pos.trans_le ((graph i).bounds y).1)
      (((graph j).bounds z).2.trans (cap j))
  · intro i
    refine ⟨_,_,_,(data i).positive,sub i,(data i).left,(data i).right,(data i).lo,(data i).up,
      c i,?_⟩
    intro z
    rw [actual i z]
    exact (every i z _ _).1

end MHDFourCusp.Terminal.EntranceCell
end

#print axioms MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup.graphs_from_ordered
