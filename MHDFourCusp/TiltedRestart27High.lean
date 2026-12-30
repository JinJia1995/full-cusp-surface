import MHDFourCusp.TiltedRestart27UniformArrival
import MHDFourCusp.HighCauchy

/-!
# Every comparison order for smooth periodic data of finite Sobolev size

The one plane family is used at all orders. On each perturbed datum
the four real charts start from the single nonlocalized development.
The regular comparison, pressure order, width and precision retain
their original quantifier order.
-/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6500
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.Linearized MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (weighted jetAt Selection db)
open MHD.CartesianEnergy (Arrival perturbedProblem spaceJet SmallData)
open ClockVariation
open MHD.PressureEnergy (Box)
open MHD.PressureWord.Top (μ dJ)
open MHD.PressureWord
open MHD.PressureWord.SmallCoefficient (Low)
open scoped ContDiff

namespace OrderChoice

theorem unbounded_setup :
    ∃ p : Setup, p.realized_for (fun ξ => ContDiff ℝ ∞ ξ ∧ GraphStep.Periods ξ) := by
  obtain ⟨D,r,R,ρ,L,ζ,F₀,k₀,P₀,C,hD,hr,hR,hρ,hL,hζ,_,_,hC,base⟩ :=
    four_entrances (N := 6) (q := 260) (by decide) (by decide)
  obtain ⟨A,B,K,hK,compr⟩ := compression hρ.1 hL
  obtain ⟨δ,hd,hw,hconditions⟩ := choose_radius hρ.1 hL K
  choose κ H hκ using low_radius
  choose η M ha using reading
  obtain ⟨S,T₀,hctrl⟩ := Regional.controlled
  choose V G hv hg hs using fun i => sizes i ρ L T₀
  obtain ⟨J,hJ,hjets⟩ := small_jet_cells ρ L
  obtain ⟨O,n₀,ho⟩ := four_orders hκ (fun i => stateBound i ρ L (κ i) (M i) + 1) hJ
  let p : Setup := ⟨D,r,R,ρ,δ,L,ζ,C,A,B,K,κ,H,M,V,G,O,J,n₀,hD,hr,hR,hρ,hd,hw,hL,hζ,hJ,
    fun i => ⟨hC i,(hK i).1,(hK i).2.1,(hK i).2.2,(ha i).cost,hv i,hg i⟩,hκ,ho⟩
  refine ⟨p,fun N hN q hq => ?_⟩
  obtain ⟨F,k,P,hF,hP,hstable⟩ := CartesianEnergy.Solenoidal.uniform_unbounded hN (q := q) (by omega) hr
  refine ⟨F,k,P,hF,hP,?_⟩
  filter_upwards [base,hstable,compr,hconditions,hctrl,hjets,eventually_all.mpr hs,
    eventually_all.mpr (fun i => eventually_small ρ L (hκ i).pos (ha i)),
    eventually_all.mpr (fun i => thin i ρ L hd)] with ε old stable hc hcell hreg hj hsize hsmall hthin
  obtain ⟨T,U,τ,a,x,d,h₀⟩ := old
  have h : FourEntrances N q ε D r R ρ L ζ F k P C T U τ a x d :=
    ⟨⟨h₀.ready,h₀.plane,h₀.flat,
      fun ξ loc => stable h₀.ready ξ ⟨loc.smooth,loc.periods⟩,h₀.charts⟩,hN,by omega,h₀.time,h₀.threshold,hζ⟩
  choose Y Z cmp using fun i =>
    ((hκ i).toRadius.region h.time.pos (stateBound i ρ L (κ i) (M i))).2.2
  refine ⟨T,U,τ,a,x,d,Y,Z,h,?_,fun ξ loc sz div => ?_⟩
  · intro i n hn W hW
    have hn' : n₀ ≤ n := hn
    exact local_plans (hκ i) h.time.pos hd (hv i) (cmp i) (G i)
      (mul_pos (ho i).pos h.time.pos).le ((ho i).scaled h.time.pos hn')
      ((ho i).low n hn') (le_trans (by decide : 16 ≤ 32) ((ho i).size.trans hn')) hW
  obtain ⟨u,arr⟩ := stable h.ready ξ loc sz div
  refine ⟨u,arr,fun i => ?_⟩
  obtain ⟨w,hw',t,branch,enter⟩ := h.family i
  have g := enter arr
  have ht := branch.gap
  obtain ⟨hv',hk⟩ := hc h g hw'
  refine ⟨w,hw',t,g,ht,hv',hk,fun b fit => ?_⟩
  have m := make_cell h g hw' (ha i) (hκ i).toRadius (hsmall i) hw fit
    (tube_bounds (hcell i) fit hv' hk)
  have e := (hsize i).energy h g hw' hq ⟨S,hreg⟩ (hsmall i).flat (hκ i) hd hw fit m
  obtain ⟨he,hb⟩ := ends h g hw' (hthin i) hd hw hv' fit
  have jet := hj.on_cell h g hw' hq hw fit m
  have cc := (ho i).restrict.reached h.time.pos h.time.small rfl e.top jet
  exact (ho i).cell (hκ i) h g hw' hw fit hd (cmp i)
    ⟨m,e,he,hb,(ho i).restrict.estimates (hκ i).toRadius h.time.pos (cmp i) e cc⟩ jet

theorem Setup.unbounded_from_data :
    ∃ p : Setup, p.all_orders_for (fun ξ => ContDiff ℝ ∞ ξ ∧ GraphStep.Periods ξ) := by
  obtain ⟨p,h⟩ := unbounded_setup
  exact ⟨p,p.higher_for _ h⟩

end OrderChoice
end MHDFourCusp.Terminal.EntranceCell
end
#print axioms MHDFourCusp.Terminal.EntranceCell.OrderChoice.unbounded_setup
#print axioms MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup.unbounded_from_data
