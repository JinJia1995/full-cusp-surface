import MHDFourCusp.TerminalInput
import MHDFourCusp.JoinFormation

/-!
# Four magnetosonic cusps from one plane Cauchy datum

First solve the four continuation problems with the same earlier graph.
Then identify the solutions and their characteristic charts on overlaps.
Only after this identification do we extract the four physical locations.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Regional
open MHD MHD.Linearized PlaneRays PlaneFlow Set Filter Topology Family

variable {R S T : ℝ → ℝ} {K : Set State} {U : PlaneRays.Profile} {i : Family}
  {ε η w D C m r u : ℝ}

structure LocalCusp (ε η w D r c : ℝ) (i : Family) (K : Set State)
    (R : ℝ → ℝ) (u : ℝ) (T : ℝ → ℝ) (U : PlaneRays.Profile) : Prop where
  parameter : 0 < u
  late : 73 ≤ (timingData i).time ε - η
  rays : RaisedRays ε η w 18 i R u T U
  bg : Background T U 1 K
  formation : PlaneEndpoint.Formation i 1 D η r ε (finalTime i ε η u) c
    (Icc (-18) 18) (box i ε η u) U (X U i)

theorem LocalCusp.reaches (h : LocalCusp ε η w D r C i K R u T U)
    (q : Point) (hq : q ∈ box i ε η u) :
    0 < q.1 ∧ Attained T U i q.1 q.2 :=
  ⟨(show (0:ℝ) < 73 by norm_num).trans_le (h.late.trans hq.1.1),h.rays.attained hq⟩

theorem LocalCusp.interior (h : LocalCusp ε η w D r C i K R u T U) : u < 1 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hc,_⟩ := h.formation
  have hp := hc.early
  unfold finalTime at hp
  apply lt_of_mul_lt_mul_left _ h.rays.roof.delay.le
  linarith

structure PlaneFormation (ε η D r : ℝ) (C : Family → ℝ) (T : ℝ → ℝ)
    (U : PlaneRays.Profile) (t a x : Family → ℝ) : Prop where
  regular : Regular T U ε
  safe : ∀ z, Below T z → U z ∈ GraphRestart.safe
  late : ∀ i, 73 ≤ (timingData i).time ε - η
  attained : ∀ i s b, s ∈ Ico 0 (t i) → |b| ≤ 18 → Attained T U i s b
  formation : ∀ i, PlaneEndpoint.Formation i 1 D η r ε (t i) (C i) (Icc (-18) 18)
    (Ico ((timingData i).time ε-η) (t i) ×ˢ Icc (-18) 18) U (X U i)
  endpoints : PlaneEndpoint.Four ε C t a x
  hit : ∀ i, PlaneEndpoint.Hit i 1 η r ε (t i) (C i) U (X U i) (a i) (x i)
  geometry : ∃ (w : ℝ) (R : ℝ → ℝ) (θ : Family → ℝ) (T' : Family → ℝ → ℝ), 0 < w ∧ EarlierGraph ε η w R ∧
    Reach ε R ∧ T = unionTop T' ∧ ∀ i, θ i ∈ Ioo (0:ℝ) 1 ∧ t i = finalTime i ε η (θ i) ∧
      RaisedStage ε η w i R (θ i) (T' i)

theorem local_cusps (hη : 0 < η) :
    ∃ (K : Set State) (D r w : ℝ) (cost : Family → ℝ), K ⊆ GraphRestart.safe ∧
      0 < D ∧ 0 < r ∧ r ≤ 1 ∧ 0 < w ∧ (∀ i, 0 < cost i) ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ R, EarlierGraph ε η w R ∧ Reach ε R ∧
        ∀ i, ∃ u T U, LocalCusp ε η w D r (cost i) i K R u T U := by
  obtain ⟨K,C,hc⟩ := controlled
  obtain ⟨D,hD,ha⟩ := accuracy
  obtain ⟨w,γ,hw,hγ,h₀⟩ := precontact hη
  have hm (i : Family) : firstLabel i ∈ Icc (-18:ℝ) 18 :=
    abs_le.mp ((first_label_bound i).trans (by norm_num))
  obtain ⟨r₀,hr₀,hend⟩ := PlaneEndpoint.four_endpoints isCompact_Icc
    (convex_Icc _ _) hm hD.le hη
  let r := min r₀ 1
  have hr : 0 < r := lt_min hr₀ zero_lt_one
  have hr' : r ≤ 1 := min_le_right _ _
  obtain ⟨cost,hcost,he⟩ := hend r hr (min_le_left _ _)
  obtain ⟨_,hctrl⟩ := hc.exists
  refine ⟨K,D,r,w,cost,hctrl.safe,hD,hr,hr',hw,hcost,?_⟩
  filter_upwards [hc,ha,h₀,he,raise_graph hη hw,raised_rays hη hw 18,delay_large η w]
    with ε c acc hfirst endp lift rays late
  obtain ⟨R,hR,low,reach⟩ := hfirst
  refine ⟨R,hR,reach,?_⟩
  intro i
  obtain ⟨S,g⟩ := lift R hR i
  obtain ⟨u,U,hu,f,hU⟩ := c.last_graph g (mul_pos hγ c.pos) low reach
  have q := rays _ _ _ _ _ (g.stage f.member) hU
  have ht := late R hR hw i
  have reg := c.terminal g (mul_pos hγ c.pos) low hu f q acc ht hr'
  exact ⟨u,_,U,hu,ht,q,(c.estimate _ _ hU (fun x => (q.roof.lt_horizon x).le)).bg,
    endp i _ _ _ _ _ _ reg⟩

/-- Formation and quantitative separation for the fixed profile. In
particular, the single field U and its four charts belong to the output. -/
theorem plane_formation (hη : 0 < η) :
    ∃ (D r : ℝ) (C : Family → ℝ), 0 < D ∧ 0 < r ∧ r ≤ 1 ∧ (∀ i, 0 < C i) ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ T U t a x, PlaneFormation ε η D r C T U t a x := by
  obtain ⟨K,D,r,w,C,hK,hD,hr,hr',hw,hC,h⟩ := local_cusps hη
  refine ⟨D,r,C,hD,hr,hr',hC,?_⟩
  filter_upwards [h,PlaneEndpoint.four_formations C] with ε hl order
  obtain ⟨R,hR,reach,loc⟩ := hl
  choose θ T U h using loc
  obtain ⟨W,j⟩ := join_plane (fun i => (h i).rays.regular) (fun i => (h i).bg)
  have hf (i) := j.formation (h i).reaches (h i).formation
  obtain ⟨a,x,hord,hit⟩ := order _ _ _ _ _ _ _ _ _ hf
  refine ⟨_,W,_,a,x,j.regular,fun z hz => hK (j.bg.states _ hz),fun i => (h i).late,
    ?_,hf,hord,hit,w,R,θ,T,hw,hR,reach,rfl,?_⟩
  · intro i s b hs hb
    exact j.attained ((h i).rays.forward hs hb)
  · exact fun i => ⟨⟨(h i).parameter,(h i).interior⟩,rfl,(h i).rays.roof⟩

end MHDFourCusp.Regional
end
