import MHDFourCusp.GeneralPlaneReach
import MHDFourCusp.GeneralPlaneGap
import MHDFourCusp.GeneralPlaneMargin
import MHDFourCusp.PlaneDevelopment

/-!
# The full open roof and the regular part of its last face

Choose the minimum over all four families. The roof attains that
height on the tail. Its graph passes through the actual endpoints.
The open side is covered by downward translations, and every other
point on the face by a graph lowered except at that longitude.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 9100
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneFlow (Below Point)
open PlaneRays (Profile X)
open scoped ContDiff

variable {b ε A s W L E δ r C l : ℝ} {φ : ℝ → State} {K : Set State}
    {R G : ℝ → ℝ} {U : Profile} {t a x : Family → ℝ} {d : Family → Localization.Profile}

structure Envelope (t x : Family → ℝ) (l W B : ℝ) (G : ℝ → ℝ) : Prop where
  positive : 0 < l
  minimum : (∀ i, l ≤ t i) ∧ ∃ i, l = t i
  graph : PlaneRoof.Graph t x l B W G
  margin : Margin G

theorem FourPlane.envelope (h : FourPlane b φ d A s W L E δ r C ε K R U t a x)
    (hs : 0 ≤ s) (hw : 0 < W) (gap : Gap W t x) :
    ∃ l G, Envelope t x l W (L/ε) G := by
  obtain ⟨j,_,minim⟩ := Finset.univ.exists_min_image t ⟨Family.leftFast,Finset.mem_univ _⟩
  have low (i) := minim i (Finset.mem_univ _)
  have pos := (hs.trans (h.face j).late).trans_lt (h.face j).interval.1
  obtain ⟨G,hG,margin⟩ := margin_graph hw gap.pair low
    (fun i => (h.face i).top.symm.trans_le (h.cap _))
  exact ⟨t j,G,pos,⟨low,j,rfl⟩,hG,margin⟩

theorem Envelope.exactly {B : ℝ} (h : Envelope t x l W B G) (hw : 0 ≤ W) (i) :
    G (x i) = t i := h.graph.plateau i _ (by simpa using hw)

theorem ReachBelow.interior (h : ReachBelow b φ ε W L t x)
    (env : Envelope t x l W (L/ε) G) (hw : 0 ≤ W) :
    ∀ z, Below G z → covered b φ ε z := by
  intro z hz
  obtain ⟨d,hd,less⟩ := exists_between (lt_min env.positive (sub_pos.mpr hz.2))
  obtain ⟨hl,lt⟩ := lt_min_iff.mp less
  let H := fun x => G x-d
  have slope : PlaneFlow.Slope H := by
    intro y w
    unfold H
    rw [sub_sub_sub_cancel_right]
    exact env.graph.slope _ _
  obtain ⟨D,tail⟩ := env.graph.tail
  have reached := h H (env.graph.smooth.sub contDiff_const) slope
    (fun w => sub_pos.mpr (hl.trans_le (env.graph.bounds w).1))
    ⟨D,l-d,fun w hw => by simp only [H,tail w hw]⟩
    (fun w => (sub_le_self _ hd.le).trans (env.graph.bounds w).2)
    (fun i w hwall => (sub_le_self _ hd.le).trans_eq (env.graph.plateau i w hwall))
    (fun i => (sub_lt_self _ hd).trans_eq (env.exactly hw i))
  obtain ⟨P,V,v,more⟩ := reached
  exact ⟨P,V,v,hz.1,(show z.1 < H z.2 by unfold H; linarith only [lt]).trans (more _)⟩

theorem ReachBelow.face (h : ReachBelow b φ ε W L t x)
    (env : Envelope t x l W (L/ε) G) (hw : 0 ≤ W) {y : ℝ} (miss : ∀ i, y ≠ x i) :
    covered b φ ε (G y,y) := by
  obtain ⟨H,sm,slope,pos,tail,le,eq,lt⟩ := env.margin.lower_at env.graph env.positive y
  obtain ⟨P,V,v,more⟩ := h H sm slope pos tail (fun w => (le w).trans (env.graph.bounds w).2)
    (fun i w hwall => (le w).trans_eq (env.graph.plateau i w hwall))
    (fun i => (lt _ (miss i).symm).trans_eq (env.exactly hw i))
  exact ⟨P,V,v,(env.positive.le.trans (env.graph.bounds y).1),eq.symm.trans_lt (more y)⟩

theorem FourPlane.incoming (h : FourPlane b φ d A s W L E δ r C ε K R U t a x)
    (hs : 0 ≤ s) (i : Family) : Regional.Incoming R (X U i) (a i) (t i) := by
  have hit := h.face i
  obtain ⟨_,_,_,_,_,_,_,_,_,reg,cusp,_⟩ := hit.cusp
  have ha : |a i| ≤ A := abs_le.mpr (reg.base.labels ((d i).time ε-δ,a i)
    (reg.base.common ⟨⟨le_rfl,hit.interval.1⟩,Ioo_subset_Icc_self cusp.interior⟩))
  filter_upwards [Ioo_mem_nhdsLT ((hs.trans hit.late).trans_lt hit.interval.1)] with u hu
  exact (hit.attained u (a i) (Ioo_subset_Ico_self hu) ha).below

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.FourPlane.envelope
#print axioms MHDFourCusp.MHD.General.ReachBelow.interior
#print axioms MHDFourCusp.MHD.General.ReachBelow.face
#print axioms MHDFourCusp.MHD.General.FourPlane.incoming
