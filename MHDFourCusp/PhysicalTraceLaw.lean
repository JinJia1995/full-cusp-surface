import MHDFourCusp.CubeTrace
import MHDFourCusp.IncomingChart
import MHDFourCusp.ChartContact

/-!
# The physical solution on the two sides of each plane cusp

The incoming chart is a smooth trace in label space. At a nearby label
the limiting point is regular on the flat face of the graph. Continuity
there identifies the trace with the actual solution in the greatest
development. We invert the chart once on the slice and use the same
label and remainder bound for every transverse point.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.Linearized PlaneRays Regional Set Filter Topology
open CubeTrace (signedRealCubeRoot)
open scoped ContDiff

variable {ε η D r : ℝ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {b z : ℝ}
  {d : Development (planeProblem ε)}

theorem Extension.on_top {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f F : PlaneFlow.Point → E} {l t u : ℝ}
    (h : Extension l t u f F) (ht : l < t) :
    ContDiffAt ℝ ∞ (fun b => F (t,b)) u := by
  have hh : ContDiffOn ℝ ∞ (fun b => (t,b)) (inner u) :=
    (contDiff_const.prodMk contDiff_id).contDiffOn
  exact (h.smooth.comp hh (fun _ hy => ⟨right_mem_Ioc.mpr ht,hy⟩)).contDiffAt
    (isOpen_Ioo.mem_nhds (middle u))

/-- At time τᵢ no other endpoint can lie on the same flat face. -/
theorem on_flat_face (h : Ready ε η D r C T U τ a x) (hd : Greatest d)
    (ht : T z = τ i) (hne : z ≠ x i) (y : Y 2) :
    SmoothAt d (event (τ i) z y) := by
  have hf (j : Family) : z ≠ x j := by
    intro he
    have hj : j = i := h.formation.endpoints.separation.time.injective
      ((h.tops.contact j).symm.trans (he ▸ ht))
    exact hne (hj ▸ he)
  rw [←ht]
  exact h.face_other hd hf y

/-- Passing to the time limit at a noncentral label is legitimate
because the limit point belongs to the physical development. -/
theorem state_on_face (h : Ready ε η D r C T U τ a x) (hd : Greatest d)
    (ch : Chart i U ((timingData i).time ε-η) (τ i) (a i))
    (hb : b ∈ inner (a i)) (ht : T (ch.position 0 0 (τ i,b)) = τ i)
    (hne : ch.position 0 0 (τ i,b) ≠ x i) (y : Y 2) :
    d.sol (event (τ i) (ch.position 0 0 (τ i,b)) y) = ch.state (τ i,b) := by
  let z := ch.position 0 0 (τ i,b)
  have live := on_flat_face h hd ht hne y
  have hp : 0 < τ i := (h.tops.positive _).trans_eq ht
  have hs : ContinuousAt d.sol (embed y (τ i,z)) :=
    (live.2 (by rwa [time_event])).continuousAt
  have path : Tendsto (fun s => (s,X U i (s,b))) (𝓝[<] (τ i)) (𝓝 (τ i,z)) :=
    (show Tendsto id (𝓝[<] (τ i)) (𝓝 (τ i)) from nhdsWithin_le_nhds).prodMk_nhds
      (ch.trajectory.limit ch.start hb 0 0)
  have lim := hs.tendsto.comp (((embed_smooth y).continuous.tendsto _).comp path)
  have hv := ch.value.limit ch.start hb
  refine tendsto_nhds_unique_of_eventuallyEq lim hv ?_
  let f := h.formation.regular.development h.formation.safe
  filter_upwards [Ioo_mem_nhdsLT ch.start] with s hss
  have att := h.attained_in (i := i) (q := (s,b))
    ⟨Ioo_subset_Ico_self hss,interval_mono (by norm_num : (1:ℝ)/2 ≤ 1) (Ioo_subset_Icc_self hb)⟩
  have mem : embed y (s,X U i (s,b)) ∈ f.dom := (embed_under _ _).mpr att.below
  exact ((hd f).2 mem).trans (planeLift_embed _ _)

/-- Both the constant and the punctured neighborhood are chosen
before the transverse coordinate. -/
def PhysicalLaw (d : Development (planeProblem ε)) (t x c : ℝ) (u v : State) : Prop :=
  ∃ K > (0:ℝ), ∀ᶠ z in 𝓝[≠] x, ∀ y : Y 2,
    SmoothAt d (event t z y) ∧
    ‖d.sol (event t z y) - u - signedRealCubeRoot ((z-x)/c) • v‖ ≤ K*|z-x|^(2/3:ℝ)

/-- The top trace is identified in the greatest development at every
noncentral label under consideration. For the inversion it suffices
to use transverse coordinate zero. -/
theorem trace_of_cubic (h : Ready ε η D r C T U τ a x) (hd : Greatest d)
    (ch : Chart i U ((timingData i).time ε-η) (τ i) (a i))
    (hp : ch.position 0 0 (τ i,a i) = x i)
    {I : Set ℝ} (hi : I ∈ 𝓝 (a i))
    (hm : StrictMonoOn (fun b => ch.position 0 0 (τ i,b)) I)
    {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (he : ∀ᶠ b in 𝓝 (a i),
      |ch.position 0 0 (τ i,b) - x i - c*(b-a i)^3| ≤ M*|b-a i|^4) :
    PhysicalLaw d (τ i) (x i) c (ch.state (τ i,a i))
      (deriv (fun b => ch.state (τ i,b)) (a i)) := by
  let P := fun b => ch.position 0 0 (τ i,b)
  let Z := fun b => ch.state (τ i,b)
  let V := fun z => d.sol (event (τ i) z 0)
  let B := I ∩ inner (a i) ∩ {b | T (P b) = τ i}
  have p₀ : P (a i) = x i := hp
  have pc : Continuous P :=
    (ch.trajectory.continuous 0 0).comp (continuous_const.prodMk continuous_id)
  have hflat : ∀ᶠ b in 𝓝 (a i), T (P b) = τ i := by
    have ht : Tendsto P (𝓝 (a i)) (𝓝 (x i)) := p₀ ▸ pc.tendsto (a i)
    exact (ht.eventually (h.tops.flat i)).mono fun _ hf => hf.trans (h.tops.contact i)
  have hb : B ∈ 𝓝 (a i) :=
    inter_mem (inter_mem hi (isOpen_Ioo.mem_nhds (middle _))) hflat
  have mono : StrictMonoOn P B := hm.mono fun _ hq => hq.1.1
  have ne (b) (h₁ : b ∈ B) (h₂ : b ≠ a i) : P b ≠ x i := by
    rw [← p₀]
    exact fun heq => h₂ (mono.injOn h₁ (mem_of_mem_nhds hb) heq)
  have val (b) (h₁ : b ∈ B) (h₂ : b ≠ a i) (y : Y 2) :
      d.sol (event (τ i) (P b) y) = Z b :=
    state_on_face h hd ch h₁.1.2 h₁.2 (ne _ h₁ h₂) y
  have hV : ∀ᶠ b in 𝓝[≠] (a i), V (P b) = Z b := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hb,self_mem_nhdsWithin] with b h₁ h₂
    exact val b h₁ h₂ 0
  have hZ : ContDiffAt ℝ 2 Z (a i) :=
    (ch.value.on_top ch.start).of_le (by decide)
  have hP : ∀ᶠ b in 𝓝 (a i), |P b - P (a i) - c*(b-a i)^3| ≤ M*|b-a i|^4 := by
    rwa [p₀]
  obtain ⟨K,hK,h₀⟩ := CubeTrace.estimate hb pc.continuousOn mono hc hM hP hZ hV
  rw [p₀] at h₀
  refine ⟨K,hK,?_⟩
  filter_upwards [h₀,self_mem_nhdsWithin] with z hz hn y
  obtain ⟨b,⟨h₁,h₂⟩,_⟩ := hz.1
  have hne : b ≠ a i := fun heq => hn (h₂.symm.trans ((congrArg P heq).trans p₀))
  have ht : T z = τ i := h₂ ▸ (show T (P b) = τ i from h₁.2)
  have eq : d.sol (event (τ i) z y) = V z := by
    rw [←h₂]
    exact (val b h₁ hne y).trans (val b h₁ hne 0).symm
  refine ⟨on_flat_face h hd ht hn y,?_⟩
  rw [eq]
  exact hz.2

theorem Contact.trace_law
    {ch : Chart i U ((timingData i).time ε-η) (τ i) (a i)}
    (hc : Contact i U ((timingData i).time ε-η) (τ i) (a i) (x i) ch)
    (h : Ready ε η D r C T U τ a x) (hd : Greatest d) :
    PhysicalLaw d (τ i) (x i) (ch.position 3 0 (τ i,a i)/6)
      (ch.state (τ i,a i)) (deriv (fun b => ch.state (τ i,b)) (a i)) := by
  obtain ⟨I,hi,_,hm⟩ := hc.monotone
  obtain ⟨M,hM,he⟩ := hc.cubic
  exact trace_of_cubic h hd ch hc.point hi hm (div_pos hc.curvature (by norm_num)) hM he

/-- The two-term spatial trace at the actual time of formation of
family i in the greatest development. The center itself is omitted. -/
theorem physical_trace_law (h : Ready ε η D r C T U τ a x) (hd : Greatest d)
    (i : Family) (ch : Chart i U ((timingData i).time ε-η) (τ i) (a i)) :
    ∃ K > (0:ℝ), ∀ᶠ z in 𝓝[≠] (x i), ∀ y : Y 2,
      SmoothAt d (event (τ i) z y) ∧
      ‖d.sol (event (τ i) z y) - ch.state (τ i,a i) -
        signedRealCubeRoot ((z-x i)/(ch.position 3 0 (τ i,a i)/6)) •
          deriv (fun b => ch.state (τ i,b)) (a i)‖ ≤ K*|z-x i|^(2/3:ℝ) :=
  (contact h i ch).trace_law h hd

end MHDFourCusp.Terminal
end
