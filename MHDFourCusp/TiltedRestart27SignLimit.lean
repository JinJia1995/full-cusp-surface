import MHDFourCusp.TiltedRestart27LiveTrace
import MHDFourCusp.TiltedRestart27Vertical

/-!
# Two-sided physical cusp and vertical compression for finite data

This limit is taken at a fixed physical abscissa, even when the
contact abscissas of the smooth solutions vary. The modulus on the
whole open column identifies the signed terminal trace. The actual
vertical pressure projection diverges on the limiting center and
excludes that very point from the greatest development.
-/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 10500
set_option synthInstance.maxHeartbeats 170000
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology Regional RegularCost FullBoundary
open FullAtlas (event)
open FullCover (Angles)
open PressureEnergy (Point Space)
open PressureRows (Chart label D db)
open PressureWord (jet Q)
open PressureWord.Top.Joint.Fiber (Budget ContactGraph CenteredPencil Source atLabel
  coreWidth coreWidth_pos pressureArgs physicalTrace tubeLow tubeLow_pos tubeHigh tubeHigh_pos poleCost)
open PressureWord.Top.Joint.Collar (fixedEigen)
open CubeTrace (signedRealCubeRoot)
open scoped ContDiff

theorem signed_limit (b : Budget) (i : Family) {k c : ℝ} (hk : 0 < k) (M : ℝ)
    (ball : Ball c) :
    ∃ A H K L' : ℝ, 0 < A ∧ 0 < H ∧ 0 < K ∧ 0 < L' ∧
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {T : ℝ → ℝ} {D₀ r B m L F t₀ X : ℝ} {n N p q : ℕ}
      {C τ a x : Family → ℝ} {U : PlaneRays.Profile}
      {η : Space → State} {ξ : ℕ → Space → State}
      {d : ∀ j : ℕ, Development (perturbedProblem ε (ξ j))}
      {v : Development (perturbedProblem ε η)}
      {S : ℕ → Angles → ℝ} {Y : ℕ → Angles → Point},
      Ready ε 1 D₀ r C T U τ a x → ε ≤ 1 → ε^q/2+L*ε ≤ c → 0 ≤ L →
      Reference N ε B m L n T U τ x → 15 ≤ N →
      (∀ j, Arrival N q F p T U (d j)) →
      (∀ z, Divergence.datumDiv η z = 0) → Greatest v →
      (∀ z ∈ lowerDomain T ε, v.sol z ∈ Metric.closedBall rest c ∧
        Tendsto (fun j => (d j).sol z) along (𝓝 (v.sol z))) →
      0 < t₀ →
      (∀ y, |y-X| ≤ coreWidth i k b.Δ*ε^6 → T y = t₀+ε^50) →
      (∀ j z, |label (Y j z)-X| ≤ ε^24) →
      (∀ j, ∃ (q₀ : Chart) (l u : Strip.Point 2) (ρ κ c' A low hi : ℝ),
        0 < ρ ∧ l 0 = -ρ ∧ u 0 = ρ ∧
        (∀ a : Fin 2, l a.succ = 0) ∧ (∀ a : Fin 2, u a.succ = 2*Real.pi) ∧
        Source (d j) q₀ t₀ ε c' k A l u ∧ q₀.e = (fixedEigen i).scaled ε ∧
        (∀ y : Icc l u, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε) ∧
        0 < low ∧ hi ≤ 2*ε^50 ∧ ContactGraph (d j) q₀ t₀ κ low hi (S j) (Y j) ∧
        Nonempty (CenteredPencil (d j) q₀ t₀ i ε κ b l u (S j) (Y j))) →
      let time := value (fun j z => t₀+S j z)
      let position := value (fun j z => label (Y j z))
      let w := coreWidth i k b.Δ*ε^6/32
      let e := (fixedEigen i).scaled ε
      (∀ a : Fin 2, Function.Periodic time (Pi.single a (2*Real.pi))) ∧
      (∀ y z, time y-time z ≤ 9/16*dist y z) ∧ 0 < w ∧
      ∀ z, time z ∈ Icc (t₀+ε^50/2) (t₀+2*ε^50) ∧
        Tendsto (fun j => t₀+S j z) along (𝓝 (time z)) ∧
        |position z-X| ≤ ε^24 ∧ Tendsto (fun j => label (Y j z)) along (𝓝 (position z)) ∧
        event (time z) (position z) z ∈ frontier v.dom ∧
        event (time z) (position z) z ∉ v.dom ∧
        Tendsto (fun t => e.ℓ (D db v.sol (event t (position z) z))) (𝓝[<] (time z)) atTop ∧
        Tendsto (fun t => ‖D db v.sol (event t (position z) z)‖) (𝓝[<] (time z)) atTop ∧
        (∀ t ∈ Ioo t₀ (time z), 1 ≤ poleCost (tubeLow i k) (tubeHigh i b) L' ε (time z-t) 0 *
          e.ℓ (D db v.sol (event t (position z) z))) ∧
        ∃ β : ℝ, ∃ Z : Q, β ∈ Icc (k/6) ((b.B₀+2)/6) ∧
          ‖Z‖ ≤ b.B₀+2 ∧ Z.2.1.1 = 0 ∧
          dist (pressureArgs Z) (MHD.rest,0) ≤ ε^5+M*ε ∧ ‖Z.2.2.1‖ ≤ (b.B₀+1)*ε ∧
          let R := ε • (fixedEigen i).vector (pressureArgs Z)
          (e.ℓ R = 1 ∧ ε ≤ ‖(fixedEigen i).ℓ‖*‖R‖ ∧ ‖R‖ ≤ H*ε) ∧
          ∀ y, |y-position z| ≤ w/2 →
            (∀ t ∈ Ico 0 (time z), let p := event t y z
             p ∈ v.dom ∧ MaterialPath.physicalDiv v p = 0 ∧
             v.sol p ∈ Metric.closedBall rest c ∧
             Tendsto (fun j => (d j).sol p) along (𝓝 (v.sol p)) ∧
             (0 < t → ContDiffAt ℝ 11 v.sol p ∧
               Tendsto (fun j => fderiv ℝ (d j).sol p) along (𝓝 (fderiv ℝ v.sol p)) ∧
               ∀ α : PressureWord.Word, α.length ≤ 11 →
                 Tendsto (fun j => jet α (d j).sol p) along (𝓝 (jet α v.sol p)))) ∧
            Tendsto (fun t => v.sol (event t y z)) (𝓝[<] (time z))
              (𝓝 (physicalTrace v (time z) z y)) ∧
            (∀ t ∈ Ioo t₀ (time z),
              ‖v.sol (event t y z)-physicalTrace v (time z) z y‖^3 ≤ K*|t-time z|) ∧
            ‖physicalTrace v (time z) z y - Z.1 -
              ((β^((1:ℝ)/3))⁻¹ * signedRealCubeRoot (y-position z)) • R‖ ≤
              A*ε*|y-position z|^(2/3:ℝ) := by
  obtain ⟨A,H,K,L',hA,hH,hK,hL',live⟩ := b.signed_columns i hk M
  refine ⟨A,H,K,L',hA,hH,hK,hL',?_⟩
  filter_upwards [columns_limit b i hk M ball,live,branch_near i M,self_mem_nhdsWithin]
    with ε region data branch hε
  intro T D₀ r B m L F t₀ X n N p q C τ a x U η ξ d v S Y h he hc hL ref hN arr
    zero vg old start flat place test time position w e
  change 0 < ε at hε
  obtain ⟨periodic,lipschitz,hw,facts⟩ := region h he hc hL ref hN arr zero vg old start flat place test
  refine ⟨periodic,lipschitz,hw,?_⟩
  intro z
  obtain ⟨ht,timeLim,hx,posLim,columns⟩ := facts z
  let G := fun j => t₀+S j z
  let X' := fun j => label (Y j z)
  have price (j : ℕ) :
      ∃ β : ℝ, ∃ Z : Q, β ∈ Icc (k/6) ((b.B₀+2)/6) ∧
        (‖Z‖ ≤ b.B₀+2 ∧ Z.2.1.1 = 0 ∧
          dist (pressureArgs Z) (MHD.rest,0) ≤ ε^5+M*ε ∧ ‖Z.2.2.1‖ ≤ (b.B₀+1)*ε ∧
          let R := ε • (fixedEigen i).vector (pressureArgs Z)
          e.ℓ R = 1 ∧ ε ≤ ‖(fixedEigen i).ℓ‖*‖R‖ ∧ ‖R‖ ≤ H*ε) ∧
        ∀ y, |y-X' j| < coreWidth i k b.Δ*ε^6 →
          (∀ t ∈ Ico t₀ (G j), 1 ≤ poleCost (tubeLow i k) (tubeHigh i b) L' ε (G j-t) (y-X' j) *
            e.ℓ (D db (d j).sol (event t y z))) ∧
          (∀ s ∈ Ico t₀ (G j), ∀ t ∈ Ico t₀ (G j),
            ‖(d j).sol (event s y z)-(d j).sol (event t y z)‖^3 ≤ K*|s-t|) ∧
          Tendsto (fun t => (d j).sol (event t y z)) (𝓝[<] (G j))
            (𝓝 (physicalTrace (d j) (G j) z y)) ∧
          ‖physicalTrace (d j) (G j) z y - Z.1 -
            ((β^((1:ℝ)/3))⁻¹ * signedRealCubeRoot (y-X' j)) •
              (ε • (fixedEigen i).vector (pressureArgs Z))‖ ≤ A*ε*|y-X' j|^(2/3:ℝ) := by
    obtain ⟨q₀,l,u,ρ,κ,c',A',a',b',hr,left,right,_,_,src,row,init,_,_,_,⟨pencil⟩⟩ := test j
    obtain ⟨bounds,Z,size,spacing,close,res,ray,field⟩ :=
      data pencil start hr left right src row init z
    exact ⟨_,Z,bounds,⟨size,spacing,close,res,ray⟩,field⟩
  choose β Z op cost field using price
  obtain ⟨β',Z',hβ,size,space,close,res,opening,packed,column,projection,low,high⟩ :=
    packed_limit branch op cost
  have near (y : ℝ) (hy : |y-position z| ≤ w/2) :
      ∀ᶠ j in along, |y-X' j| < coreWidth i k b.Δ*ε^6 := by
    have wide : |y-position z| < coreWidth i k b.Δ*ε^6 := by
      have eq : coreWidth i k b.Δ*ε^6=32*w := by unfold w; ring
      linarith only [hy,hw,eq]
    exact (posLim.const_sub y).abs.eventually (gt_mem_nhds wide)
  have start' : t₀ < time z := (lt_add_of_pos_right _ (by positivity : 0 < ε^50/2)).trans_le ht.1
  have center : |position z-position z| ≤ w/2 := by rw [sub_self,abs_zero]; positivity
  have inCut (t) (ht : t ∈ Ioo t₀ (time z)) : t ∈ Ico 0 (time z) :=
    ⟨(start.trans ht.1).le,ht.2⟩
  obtain ⟨rise,blow⟩ := vertical_pole (v := v) (d := d) (y := z) (ℓ := e.ℓ)
    (tubeLow_pos i hk) (tubeHigh_pos i b) hL' hε start' timeLim posLim
    (fun t h => ((columns _ center t (inCut t h)).2.2.2.2 (start.trans h.1)).2.1) (by
      intro t ht
      filter_upwards [near _ center,timeLim.eventually (lt_mem_nhds ht.2)] with j live late
      exact (field j _ live).1 t ⟨ht.1.le,late⟩)
  obtain ⟨boundary,no,norm⟩ := vertical_exclusion (start.trans start')
    (fun t h => (columns _ center t h).1) blow
  refine ⟨ht,timeLim,hx,posLim,boundary,no,blow,norm,rise,
    β',Z',hβ,size,space,close,res,⟨projection,low,high⟩,?_⟩
  intro y hy
  have current := near y hy
  obtain ⟨limit,trace,rate⟩ := trace_inequality
    (U := fun j => physicalTrace (d j) (G j) z y) (K := K)
    (u := fun t => v.sol (event t y z)) (f := fun j t => (d j).sol (event t y z))
    start' timeLim (current.mono fun j hj =>
      ⟨(field j y hj).2.1,(field j y hj).2.2.1⟩)
    (fun t h => (columns y hy t (inCut t h)).2.2.2.1)
  exact ⟨columns y hy,trace,rate,profile_limit ((div_pos hk (by norm_num)).trans_le hβ.1)
    limit packed.fst_nhds column posLim opening
    (current.mono fun j hj => (field j y hj).2.2.2)⟩

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.signed_limit
