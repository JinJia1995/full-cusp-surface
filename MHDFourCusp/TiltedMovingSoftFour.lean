import MHDFourCusp.TiltedMovingSoftHistories
import MHDFourCusp.TiltedMovingSoftGraphs
import MHDFourCusp.TiltedUnboundedFour

/-!
# Simultaneous high jet bounds on the four centered families
-/
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology MHD MHD.Pressure Regional ClockVariation
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (Arrival Localized SmallData perturbedProblem)
open FullBoundary (Development)
open MHD.PressureWord
open MHD.PressureWord.Top.Joint.Fiber
  (Budget FourGraphs CenteredPencil HighPencil entranceBudget)
open MHD.PressureWord.Top.Joint.EntryEnergy (budget budget_nonneg)
open Dilation (Measured)
open scoped ContDiff

namespace OrderChoice.Setup

/-- In particular u is selected before the family and the angle.
The comparison constants and the energy budgets do not see ξ or ε. -/
abbrev controlled (dataSet : (PressureEnergy.Space → State) → Prop) : Prop :=
    ∃ p : Setup, ∃ P > (0:ℝ), ∃ L R : Family → ℝ, (∀ i, 1 ≤ L i ∧ 1 ≤ R i) ∧
    ∀ k : ℕ, ∃ m n : ℕ, k ≤ m ∧ 32 ≤ m ∧ 2*m+7 ≤ n ∧ p.n₀ ≤ n ∧
    ∃ A W X : Family → ℝ, (∀ i, 1 ≤ A i ∧ 0 < W i ∧ 0 < X i) ∧
    ∃ base tilted : Family → Budget,
    (∀ i, (base i).B₀ = MHD.PressureWord.Top.Joint.EntryEnergy.budget (L i) (R i) ∧ (base i).J₀ = p.K i ∧
      (tilted i).B₀ = (base i).B₀ ∧ (tilted i).Δ = (base i).Δ ∧ (tilted i).d = lower i) ∧
    ∀ N ≥ n+4, ∀ q ≥ 320+206*n, ∃ (F : ℝ) (p₀ P' : ℕ), 0 < F ∧ 0 < P' ∧
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ T U τ a x d, ∃ I Z H : Family → ℝ, (∀ i, 0 ≤ H i) ∧
      p.cell N q ε F p₀ P' T U τ a x d ∧
      ∀ ξ, dataSet ξ → SmallData N P' ε ξ → (∀ z, Divergence.datumDiv ξ z = 0) →
      ∃ u : Development (perturbedProblem ε ξ), Arrival N q F p₀ T U u ∧
      ∃ w : ∀ i, Reference ε 1 p.R U τ a x i,
        let B := fun i => box ε (τ i) p.label
        let f := fun i => chart u (w i) p.ρ
        (∀ i, PlaneGap ε 1 p.R p.ρ p.L U τ a x i (w i) ∧
          (∃ t : Selection i ((w i).ch.state (τ i,a i)) (denom i ε),
            EntranceStrip N q p.ρ u d (w i) t ∧ t.δ = (fixedSelection i).δ ∧
            Rates ε p.ρ (p.K i) τ i (actualChart u (w i) p.ρ t)) ∧
          HighCell n q p.ρ p.δ p.L (p.κ i) (p.M i) (p.K i) (p.H i) (p.V i) (p.G i)
            (I i) (Z i) p.J (p.O i) p.n₀ (A i) (W i) (X i) (B i) u (w i) ∧
          Measured (B i) (f i) (w i) 13 (L i) ∧
          HighPencil u (f i) (B i).start i ε P (base i) (tilted i) (B i).lo (B i).hi m (max 23 k) (H i)) ∧
        ∃ S Y, FourGraphs u f (fun i => (B i).start) ε P S Y ∧
          ∀ i, ∃ lo hi : Strip.Point 2, ∃ r > (0:ℝ), Icc lo hi ⊆ Icc (B i).lo (B i).hi ∧
            lo 0 = -r ∧ hi 0 = r ∧ (∀ j : Fin 2, lo j.succ = 0) ∧
            (∀ j : Fin 2, hi j.succ = 2*Real.pi) ∧
            ∃ c : CenteredPencil u (f i) (B i).start i ε (ε*P) (tilted i) lo hi (S i) (Y i),
              ∀ z, (c.trial z).N = m ∧ Top.Joint.Cut.HighField lo hi (c.trial z).q
                (c.trial z).F ε (c.trial z).T (max 23 k) (H i)

theorem controlled_of_orders (dataSet : (PressureEnergy.Space → State) → Prop)
    (data : ∃ p : Setup, p.all_orders_for dataSet) : controlled dataSet := by
  obtain ⟨p,orders⟩ := data
  have sides := p.sides_for dataSet orders
  obtain ⟨ξ₀,ball,high⟩ := sides
  obtain ⟨L,R,cost,low⟩ := p.fixed_source_orders
  let B₀ := fun i => MHD.PressureWord.Top.Joint.EntryEnergy.budget (L i) (R i)
  obtain ⟨P,hP,assemble⟩ := p.graphs_from_high L B₀ (fun i => (cost i).1)
  obtain ⟨ρₐ,hρₐ,available⟩ := p.high_histories hP.le
  choose m₀ hm₀ prepare using fun i => available i (L i) (R i) (cost i).1
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image m₀ ⟨Family.leftFast,Finset.mem_univ _⟩
  refine ⟨p,P,hP,L,R,cost,?_⟩
  intro k
  have hk : 23 ≤ max 23 k := le_max_left _ _
  obtain ⟨m,large,len,price⟩ := Top.Joint.Higher.level_choice
    (n := max 23 k) (by omega) (m₀ j)
  have hm (i) : m₀ i ≤ m := (hj i (Finset.mem_univ _)).trans large
  have hm32 : 32 ≤ m := (hm₀ j).trans (hm j)
  let n := max p.n₀ (2*m+7)
  have hn : 2*m+7 ≤ n := le_max_right _ _
  have hn₀ : p.n₀ ≤ n := le_max_left _ _
  obtain ⟨A,W,X,fees,disks⟩ := high n hn₀
  choose Δ hΔ windows using fun i => prepare i m (hm i) (max 23 k) hk len price
  let η := min ξ₀ ρₐ
  have hη : η ∈ Ioc (0:ℝ) ξ₀ := ⟨lt_min ball.pos hρₐ,min_le_left _ _⟩
  obtain ⟨D,C,prices,solve⟩ := disks m (by omega) hn η hη Δ hΔ
  choose E₀ J run using fun i => windows i n (by omega) (A i) (D i) (C i)
    (fees i).1 (prices i).1 (prices i).2
  let base := fun i => entranceBudget i p.δ (Δ i) (E₀ i) (B₀ i) (p.K i) (hΔ i)
    (MHD.PressureWord.Top.Joint.EntryEnergy.budget_nonneg (cost i).1 (R i))
  let tilted := fun i => entranceBudget i p.δ (Δ i) (E₀ i) (B₀ i) (J i) (hΔ i)
    (MHD.PressureWord.Top.Joint.EntryEnergy.budget_nonneg (cost i).1 (R i))
  have graphs := assemble P le_rfl base tilted (fun _ => ⟨rfl,rfl⟩)
  refine ⟨m,n,(le_max_right _ _).trans len,hm32,hn,hn₀,A,W,X,fees,base,tilted,
    fun _ => ⟨rfl,rfl,rfl,rfl,rfl⟩,?_⟩
  intro N hN q hq
  obtain ⟨F,p₀,P',hF,hP',actual⟩ := solve N hN q hq
  refine ⟨F,p₀,P',hF,hP',?_⟩
  filter_upwards [actual,low,eventually_all.mpr run,graphs] with ε result source pencil cover
  obtain ⟨T,U,τ,a,x,d,I,Z,h,fromData⟩ := result
  choose H hH family using pencil
  refine ⟨T,U,τ,a,x,d,I,Z,H,hH,h,?_⟩
  intro ξ loc small div
  obtain ⟨u,arr,each⟩ := fromData ξ loc small div
  choose w ref using each
  choose t data using fun i => (ref i).2
  let B := fun i => box ε (τ i) p.label
  let f := fun i => chart u (w i) p.ρ
  have cell (i) := (data i).2.2.2.2.1
  have basic (i) := (source (show 13+4 ≤ N by omega) (show 320+206*13 ≤ q by omega)
    h (data i).1 (ref i).1 (box_fits h.time.pos _ p.label) (cell i)).2
  have all (i) : HighPencil u (f i) (B i).start i ε P (base i) (tilted i)
      (B i).lo (B i).hi m (max 23 k) (H i) :=
    family i h arr.greatest (min_le_right ξ₀ ρₐ) (data i).1 (ref i).1
      (data i).2.2.2.1 (cell i) (data i).2.2.2.2.2 (basic i).1 (basic i).2
  refine ⟨u,arr,w,?_,?_⟩
  · intro i
    exact ⟨(ref i).1,⟨t i,(data i).1,(data i).2.1,(data i).2.2.2.1⟩,
      cell i,(basic i).1,all i⟩
  exact cover u w m (max 23 k) H h (fun i => ⟨n,I i,Z i,A i,W i,X i,cell i⟩)
    (fun i => (basic i).1) all

theorem controlled_from_data : controlled Localized :=
  controlled_of_orders Localized high_from_data

theorem controlled_unbounded :
    controlled (fun ξ => ContDiff ℝ ∞ ξ ∧ GraphStep.Periods ξ) :=
  controlled_of_orders _ unbounded_from_data

end OrderChoice.Setup
end MHDFourCusp.Terminal.EntranceCell
end

#print axioms MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup.controlled_from_data

#print axioms MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup.controlled_of_orders
#print axioms MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup.controlled_unbounded
