import MHDFourCusp.TiltedRestart27CapGeometry

/-!
# The actual greatest development reaches every incoming limit column

Each supporting pencil can vary with the approximation. Its root is
taken in the physical column about the actual terminal position. The
ambient development, its divergence constraint, and all derivatives
are transported to one and the same greatest development of the
limiting datum. The fixed longitudinal box contains the limiting cusp
point strictly in its interior.
-/
set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxRecDepth 9200
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp PressureEnergy Set Filter Topology Regional RegularCost FullBoundary
open FullAtlas (event)
open FullCover (Angles)
open PressureRows (Chart label)
open PressureWord (jet)
open PressureWord.Top.Joint.Fiber (Budget ContactGraph CenteredPencil Source atLabel
  coreWidth coreWidth_pos)
open PressureWord.Top.Joint.Collar (fixedEigen)
open scoped ContDiff

theorem columns_with_cover (b : Budget) (i : Family) {k c : ℝ} (hk : 0 < k) (M : ℝ)
    (ball : Ball c) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {T : ℝ → ℝ} {D r B m L F t₀ X : ℝ} {n N p q : ℕ}
      {C τ a x : Family → ℝ} {U : PlaneRays.Profile}
      {η : Space → State} {ξ : ℕ → Space → State}
      {d : ∀ j : ℕ, Development (perturbedProblem ε (ξ j))}
      {v : Development (perturbedProblem ε η)}
      {S : ℕ → Angles → ℝ} {Y : ℕ → Angles → Point},
      Ready ε 1 D r C T U τ a x → ε ≤ 1 → ε^q/2+L*ε ≤ c → 0 ≤ L →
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
      (∀ a : Fin 2, Function.Periodic time (Pi.single a (2*Real.pi))) ∧
      (∀ y z, time y-time z ≤ 9/16*dist y z) ∧ 0 < w ∧
      ∀ z, time z ∈ Icc (t₀+ε^50/2) (t₀+2*ε^50) ∧
        Tendsto (fun j => t₀+S j z) along (𝓝 (time z)) ∧
        |position z-X| ≤ ε^24 ∧ Tendsto (fun j => label (Y j z)) along (𝓝 (position z)) ∧
        ∀ y, |y-position z| ≤ w/2 → ∀ t ∈ Ico 0 (time z),
          let p := event t y z
          (∃ H : Cauchy.Height, Cauchy.Admissible H ∧ p ∈ Cauchy.under H ∧
            Cauchy.under H ⊆ v.dom ∧ MapsTo v.sol (Cauchy.under H) (Metric.closedBall rest c)) ∧
          p ∈ v.dom ∧ MaterialPath.physicalDiv v p = 0 ∧
          v.sol p ∈ Metric.closedBall rest c ∧
          Tendsto (fun j => (d j).sol p) along (𝓝 (v.sol p)) ∧
          (0 < t → ContDiffAt ℝ 11 v.sol p ∧
            Tendsto (fun j => fderiv ℝ (d j).sol p) along (𝓝 (fderiv ℝ v.sol p)) ∧
            ∀ α : PressureWord.Word, α.length ≤ 11 →
              Tendsto (fun j => jet α (d j).sol p) along (𝓝 (jet α v.sol p))) := by
  let W := coreWidth i k b.Δ
  have hW := coreWidth_pos i hk b.hΔ
  filter_upwards [cap_small hW,b.core_words i hk M ball] with ε small core
  intro T D r B m L F t₀ X n N p q C τ a x U η ξ d v S Y h he hc hL ref hN arr
    zero vg old start flat place test time position w
  obtain ⟨pos,short,large,tiny,inside⟩ := small
  have hw : 0 < w := by unfold w; positivity
  have sure : ε^24 ≤ W*ε^6 := by
    change 16*w+ε^24 < W*ε^6 at inside
    linarith only [inside,hw]
  let A := fun j z => t₀+S j z
  have geom (j) :
      (∀ z, A j z ∈ Icc (t₀+ε^50/2) (t₀+2*ε^50)) ∧
      (∀ a : Fin 2, Function.Periodic (A j) (Pi.single a (2*Real.pi))) ∧
      ∀ y z, A j y-A j z ≤ 9/16*dist y z := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,lo,hi,g,⟨pencil⟩⟩ := test j
    exact impact_geometry (arr j) start sure flat (place j) pencil.positive pencil.small
      short lo hi g
  have bounds := fun j => (geom j).1
  have slope := fun j => (geom j).2.2
  obtain ⟨limits,periodic,lipschitz⟩ := clock_limit bounds (fun j => (geom j).2.1) slope
  obtain ⟨base,adm⟩ := lower_base h ref
  let R := lowered T (ε^50/2)
  have plateau (u : ℝ) (near : |u-X| ≤ 16*w) : R u = t₀+ε^50/2 := by
    have live := flat u (near.trans (by
      change 16*w+ε^24 < W*ε^6 at inside
      change 16*w ≤ W*ε^6
      linarith only [inside,show 0 ≤ ε^24 from by positivity]))
    change T u - ε^50/2 = _
    rw [live]
    ring
  obtain ⟨incl,sol⟩ := cap_include h he ball hc hL ref hN arr zero vg old
    (cap_admissible adm periodic lipschitz t₀ (ε^50) X w) (by
      intro z hz late
      obtain ⟨δ,hδ,ready⟩ := cap_room base plateau (pow_pos pos 50) large bounds slope late hz
      obtain ⟨H,hH,words⟩ := core δ hδ
      refine ⟨δ,hδ,H,hH,?_⟩
      filter_upwards [ready] with j hj y hy
      obtain ⟨q₀,l,u,ρ,κ,c',A',a',b',hr,left,right,lo,up,src,row,init,_,_,_,⟨pencil⟩⟩ := test j
      obtain ⟨close,above,below⟩ := hj y hy
      let θ := FullAtlas.transverse y
      have near : |axis y-label (Y j θ)| < W*ε^6 := by
        apply (abs_sub_le _ X _).trans_lt
        rw [abs_sub_comm X]
        exact (add_le_add close.le (place j θ)).trans_lt inside
      have e := words pencil start hr left right lo up src row init θ (clock y) (axis y)
        above below near
      have idx : event (clock y) (axis y) θ = y := FullAtlas.event_coordinates y
      dsimp only at e
      rwa [idx] at e)
  refine ⟨periodic,lipschitz,hw,?_⟩
  intro z
  have ylimit := chosen (fun j z => label (Y j z)) z (isCompact_closedBall X (ε^24))
    (Eventually.of_forall fun j => Metric.mem_closedBall.mpr
      (by rw [Real.dist_eq]; exact place j z))
  have fixed : |position z-X| ≤ ε^24 := by
    rw [← Real.dist_eq]
    exact Metric.mem_closedBall.mp ylimit.1
  refine ⟨(limits z).1,(limits z).2,fixed,ylimit.2,?_⟩
  intro y near t ht u
  have xy : |y-X| ≤ w := by
    apply (abs_sub_le _ (position z) _).trans
    change 4*ε^24 ≤ w at tiny
    linarith only [fixed,near,tiny,hw]
  have ceiling := cap_center plateau hw (fun θ => (limits θ).1.1) (fun θ => (limits θ).1.2) xy z
  have stamp : clock u = t := FullAtlas.time_event t y z
  have mem : u ∈ Cauchy.under (cap R time t₀ (ε^50) X w) := by
    simp only [u,Cauchy.under,mem_setOf_eq,Cauchy.top,FullAtlas.time_event,
      FullAtlas.long_event,FullAtlas.transverse_event]
    rw [ceiling]
    exact ht
  obtain ⟨magnetic,range,conv,der⟩ := sol u mem
  exact ⟨⟨_,cap_admissible adm periodic lipschitz t₀ (ε^50) X w,mem,incl,
    fun p hp => (sol p hp).2.1⟩,incl mem,magnetic,range,conv,fun ht => der (ht.trans_eq stamp.symm)⟩

theorem columns_limit (b : Budget) (i : Family) {k c : ℝ} (hk : 0 < k) (M : ℝ)
    (ball : Ball c) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {T : ℝ → ℝ} {D r B m L F t₀ X : ℝ} {n N p q : ℕ}
      {C τ a x : Family → ℝ} {U : PlaneRays.Profile}
      {η : Space → State} {ξ : ℕ → Space → State}
      {d : ∀ j : ℕ, Development (perturbedProblem ε (ξ j))}
      {v : Development (perturbedProblem ε η)}
      {S : ℕ → Angles → ℝ} {Y : ℕ → Angles → Point},
      Ready ε 1 D r C T U τ a x → ε ≤ 1 → ε^q/2+L*ε ≤ c → 0 ≤ L →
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
      (∀ a : Fin 2, Function.Periodic time (Pi.single a (2*Real.pi))) ∧
      (∀ y z, time y-time z ≤ 9/16*dist y z) ∧ 0 < w ∧
      ∀ z, time z ∈ Icc (t₀+ε^50/2) (t₀+2*ε^50) ∧
        Tendsto (fun j => t₀+S j z) along (𝓝 (time z)) ∧
        |position z-X| ≤ ε^24 ∧ Tendsto (fun j => label (Y j z)) along (𝓝 (position z)) ∧
        ∀ y, |y-position z| ≤ w/2 → ∀ t ∈ Ico 0 (time z),
          let p := event t y z
          p ∈ v.dom ∧ MaterialPath.physicalDiv v p = 0 ∧
          v.sol p ∈ Metric.closedBall rest c ∧
          Tendsto (fun j => (d j).sol p) along (𝓝 (v.sol p)) ∧
          (0 < t → ContDiffAt ℝ 11 v.sol p ∧
            Tendsto (fun j => fderiv ℝ (d j).sol p) along (𝓝 (fderiv ℝ v.sol p)) ∧
            ∀ α : PressureWord.Word, α.length ≤ 11 →
              Tendsto (fun j => jet α (d j).sol p) along (𝓝 (jet α v.sol p))) := by
  filter_upwards [columns_with_cover b i hk M ball] with ε all
  intro T D r B m L F t₀ X n N p q C τ a x U η ξ d v S Y h he hc hL ref hN arr
    zero vg old start flat place test time position w
  obtain ⟨per,slope,pos,cols⟩ := all (S := S) (Y := Y) h he hc hL ref hN arr zero vg old
    start flat place test
  refine ⟨per,slope,pos,?_⟩
  intro z
  obtain ⟨bound,tm,loc,lim,column⟩ := cols z
  exact ⟨bound,tm,loc,lim,fun y h t ht => (column y h t ht).2⟩

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.columns_limit
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.columns_with_cover
