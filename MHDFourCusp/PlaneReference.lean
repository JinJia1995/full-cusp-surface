import MHDFourCusp.PressureFlow

/-!
# Four plane reference charts in a single classical development

All choices of the Cauchy data, including the relative size of the
pressure and velocity perturbations, have already been made. The
radius in pressure coordinates is the same for the four families
and is independent of the amplitude. The physical solution is chosen
before the charts.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Linearized MHD.Pressure Regional Set Filter Topology
open PlaneRays (X)
open scoped ContDiff

variable {ε η D r R : ℝ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {q : Point}
  {d : Development (planeProblem ε)}

abbrev Reference (ε η R : ℝ) (U : PlaneRays.Profile) (τ a x : Family → ℝ) (i : Family) :=
  Window i U ((timingData i).time ε-η) (τ i) (a i) (x i) (denom i ε) R

theorem incoming_physical (h : Ready ε η D r C T U τ a x)
    (hd : PlaneConclusion ε η D r C T U τ a x d)
    (w : Reference ε η R U τ a x i)
    (hq : q ∈ outgoing (Ioc ((timingData i).time ε-η) (τ i)) R) (ht : q.1 < τ i) (y : Y 2) :
    event q.1 (w.Φ q) y ∈ d.dom ∧ d.sol (event q.1 (w.Φ q) y) = w.Z q := by
  have att := h.attained_in (half_sub (w.earlier hq ht))
  have live : embed y (q.1,w.Φ q) ∈ Cauchy.under (fun x _ => T x) := by
    rw [embed_under,(w.physical hq ht).1]
    exact att.below
  exact ⟨hd.covered live,(hd.agree live).trans
    ((planeLift_embed _ _).trans (w.physical hq ht).2.symm)⟩

theorem vector_trace (h : Ready ε η D r C T U τ a x) (hd : Greatest d)
    (w : Reference ε η R U τ a x i) :
    PhysicalLaw d (τ i) (x i) (w.ch.position 3 0 (τ i,a i)/6)
      (w.ch.state (τ i,a i)) (w.ch.main (τ i,a i) • column i (w.ch.state (τ i,a i))) := by
  have he := w.hit.trace_law h hd
  rw [(w.ch.terminal_label w.domain w.hit).deriv] at he
  exact he

structure Realized (ε η D r R : ℝ) (C : Family → ℝ) (T : ℝ → ℝ)
    (U : PlaneRays.Profile) (τ a x : Family → ℝ) (d : Development (planeProblem ε))
    (i : Family) (w : Reference ε η R U τ a x i) : Prop where
  ready : Ready ε η D r C T U τ a x
  physical : ∀ q ∈ outgoing (Ioc ((timingData i).time ε-η) (τ i)) R, q.1 < τ i →
    ∀ y, event q.1 (w.Φ q) y ∈ d.dom ∧ d.sol (event q.1 (w.Φ q) y) = w.Z q
  trace : PhysicalLaw d (τ i) (x i) (w.ch.position 3 0 (τ i,a i)/6)
    (w.ch.state (τ i,a i)) (w.ch.main (τ i,a i) • column i (w.ch.state (τ i,a i)))
  main : |w.ch.main (τ i,a i)-ε*Pressure.slope i| ≤ C i*ε^2
  nonzero : w.ch.main (τ i,a i) ≠ 0
  cubic : |w.ch.position 3 0 (τ i,a i) - (timingData i).curvature| ≤ C i*ε
  rate : w.ch.position 1 1 (τ i,a i) = genuine i (w.ch.state (τ i,a i)) * w.ch.main (τ i,a i)
  compression : |w.ch.position 1 1 (τ i,a i) + ε*(timingData i).k| ≤ C i*ε^2

/-- The amplitude is chosen after the constants. All four charts belong
to the same solution, with the same two periodic transverse directions. -/
theorem plane_reference :
    ∃ (D r R : ℝ) (C : Family → ℝ), 0 < D ∧ 0 < r ∧ r ≤ 1 ∧ R ∈ Ioo (0:ℝ) (1/2) ∧
      (∀ i, 0 < C i) ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ T U τ a x d,
        PlaneConclusion ε 1 D r C T U τ a x d ∧
        ∀ i, ∃ w : Reference ε 1 R U τ a x i, Realized ε 1 D r R C T U τ a x d i w := by
  obtain ⟨D,r,C,hD,hr,hr',hC,h⟩ := ready zero_lt_one
  obtain ⟨R,hR,hp⟩ := uniform_pressure 1 C
  refine ⟨D,r,R,C,hD,hr,hr',hR,hC,?_⟩
  filter_upwards [h,hp,self_mem_nhdsWithin] with ε he hu hε
  obtain ⟨T,U,τ,a,x,hf⟩ := he
  obtain ⟨d,hd⟩ := hf.conclusion
  refine ⟨T,U,τ,a,x,d,hd,fun i => ?_⟩
  obtain ⟨ch⟩ := incoming_chart hf i
  obtain ⟨_,hK⟩ := hf.band i
  obtain ⟨P⟩ := hK.pressure_jets (hf.edges i)
  obtain ⟨hg,hb⟩ := contact_estimate hf i ch
  obtain ⟨hs,hm⟩ := hu hf i ch
  let w : Reference ε 1 R U τ a x i :=
    ⟨ch,P,on_band hf i ch,hg,hR,denom_ne _ hε,hs,hm⟩
  obtain ⟨_,_,_,hn,hg',_,hv⟩ := ch.hit_data (hf.formation.hit i)
  exact ⟨w,hf,fun _ hq => incoming_physical hf hd w hq,vector_trace hf hd.greatest w,
    main_estimate hf ch,hn,hb,hg',hv⟩

end MHDFourCusp.Terminal
end
