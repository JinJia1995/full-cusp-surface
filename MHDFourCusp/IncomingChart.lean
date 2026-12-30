import MHDFourCusp.ActualBand

/-!
# Smooth incoming charts at the four terminal times

All derivatives use a common time and label domain at the same Cauchy
amplitude. We do not claim that the physical field is differentiable
at an endpoint in Cartesian coordinates.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal
open MHD MHD.PlaneEquations PlaneRays Regional Set Filter Topology
open scoped ContDiff

def inner (b : ℝ) := Ioo (b-1/2) (b+1/2)
def past (l t b : ℝ) := Ioo l t ×ˢ inner b
def closed (l t b : ℝ) := Ioc l t ×ˢ inner b

theorem middle (b : ℝ) : b ∈ inner b :=
  ⟨sub_lt_self _ (by norm_num),lt_add_of_pos_right _ (by norm_num)⟩

structure Extension {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l t b : ℝ) (f F : Point → E) : Prop where
  eq : EqOn F f (past l t b)
  smooth : ContDiffOn ℝ ∞ F (closed l t b)

variable {i : Family} {U : Field} {K : Set State} {l t b : ℝ} {q : Point}

theorem Extension.limit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f F : Point → E} {a : ℝ} (h : Extension l t b f F) (hl : l < t) (ha : a ∈ inner b) :
    Tendsto (fun s => f (s,a)) (𝓝[<] t) (𝓝 (F (t,a))) := by
  have hv : Tendsto (fun s => (s,a)) (𝓝[<] t) (𝓝[closed l t b] (t,a)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(show Tendsto id (𝓝[<] t) (𝓝 t) from nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds,
        (eventually_mem_set.mpr (Ioo_mem_nhdsLT hl)).mono fun s hs => ⟨Ioo_subset_Ioc_self hs,ha⟩⟩
  refine ((h.smooth.continuousOn (t,a) ⟨right_mem_Ioc.mpr hl,ha⟩).tendsto.comp hv).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hl] with s hs
  exact h.eq (show (s,a) ∈ past l t b from ⟨hs,ha⟩)

structure Chart (i : Family) (U : Field) (l t b : ℝ) where
  position : ℕ → ℕ → Scalar
  state : Field
  weakWave : Point → Family → ℝ
  main : Scalar
  start : l < t
  pos : ∀ q ∈ past l t b, 0 < Interaction.spacing (X U i) q
  ray : ∀ q ∈ past l t b, CharacteristicAt i U (X U i) q
  live : ∀ q ∈ past l t b, SolutionAt 1 U (Interaction.graph (X U i) q)
  trajectory : Mixed.SmoothTrace l t (b-1/2) (b+1/2) (X U i) position
  value : Extension l t b (pulled U (X U i)) state
  other : Extension l t b (fun q j => weak i U (X U i) j q) weakWave
  strong : Extension l t b (amplitude i U (X U i)) main

theorem Band.extend (h : Band i U K l t b 1) (e : Edges i U l t b 1)
    (hb : ∃ B, ∀ q ∈ region l t b (1/2), |X U i q| ≤ B) :
    Nonempty (Chart i U l t b) := by
  have hd : (1:ℝ)/2 < 1 := by norm_num
  have sub : past l t b ⊆ region l t b (1/2) :=
    fun _ hq => ⟨Ioo_subset_Ico_self hq.1,Ioo_subset_Icc_self hq.2⟩
  have inc : past l t b ⊆ region l t b 1 :=
    fun _ hq => ⟨(sub hq).1,interval_mono hd.le (sub hq).2⟩
  obtain ⟨P,hP⟩ := Mixed.exists_smooth_trace (f := X U i) (a := b-1/2) (b := b+1/2) h.start
    (fun q hq => (h.chart q (inc hq)).here) (fun k m => by
      obtain ⟨C,hC⟩ := h.chart_jet e hd hb k m
      exact ⟨C,fun q hq => hC q (sub hq)⟩)
  obtain ⟨Z,hZ,hZ'⟩ := Mixed.smooth_trace_vector (u := pulled U (X U i))
    (a := b-1/2) (b := b+1/2) h.start (fun q hq =>
      (h.smooth _ (inc hq)).self_of_nhds.comp q (contDiffAt_fst.prodMk (h.chart _ (inc hq)).here))
    (fun j k m => by
      obtain ⟨C,hC⟩ := h.state_jet e hd j k m
      exact ⟨C,fun q hq => hC q (sub hq)⟩)
  obtain ⟨W,hW,hW'⟩ := Mixed.smooth_trace_pi (u := fun q j => weak i U (X U i) j q)
    (a := b-1/2) (b := b+1/2) h.start (fun j q hq => h.smooth_wave (inc hq) j 0)
    (fun j k m => by
      obtain ⟨C,hC⟩ := h.row e hd (.weak j) k m
      exact ⟨C,fun q hq => hC q (sub hq)⟩)
  obtain ⟨v,hv,hv'⟩ := Mixed.smooth_trace (f := amplitude i U (X U i))
    (a := b-1/2) (b := b+1/2) h.start (fun q hq => (h.smooth_v (inc hq)).here)
    (fun k m => by
      obtain ⟨C,hC⟩ := h.row e hd .amplitude k m
      exact ⟨C,fun q hq => hC q (sub hq)⟩)
  exact ⟨P,Z,W,v,h.start,fun q hq => h.positive _ (inc hq),fun q hq => h.ray _ (inc hq),
    fun q hq => h.live _ (inc hq),hP,⟨hZ,hZ'⟩,⟨hW,hW'⟩,⟨hv,hv'⟩⟩

theorem incoming_chart {ε η D r : ℝ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
    (h : Ready ε η D r C T U τ a x) (i : Family) :
    Nonempty (Chart i U ((MHD.Linearized.timingData i).time ε-η) (τ i) (a i)) := by
  obtain ⟨K,hK⟩ := h.band i
  exact hK.extend (h.edges i) (h.position_bound i)

end MHDFourCusp.Terminal
end
