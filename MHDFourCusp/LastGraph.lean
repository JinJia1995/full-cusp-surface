import MHDFourCusp.EarlierSolution
import MHDFourCusp.RaisedRays

/-!
# Continuation on a raised plateau

At the last parameter a lower bound on one rectangle of labels suffices.
Where the graph has not moved we use the earlier spacing bound because
the union solution is only known strictly below its top.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Regional
open MHD MHD.Linearized PlaneRays PlaneFlow Set Filter Topology

variable {R S T : ℝ → ℝ} {K : Set State} {U V : PlaneRays.Profile} {i : Family}
  {ε η w D L M C m s u d : ℝ}

theorem RaisedStage.lt_horizon (h : RaisedStage ε η w i R u T) (x : ℝ) :
    T x < horizon/ε :=
  (h.top x).trans_lt (div_lt_div_of_pos_right (lt_add_one _) h.pos)

theorem RaisedStage.paths (h : RaisedGraph ε η w i R S) :
    ∃ D L M, 0 < L ∧ 0 < M ∧ Paths (Regional.stage R S) D L M := by
  obtain ⟨d,hd⟩ := h.base.1.tail
  obtain ⟨e,he⟩ := h.tail
  refine ⟨max d e + 1,?_⟩
  exact paths_interpolate h.base.1.smooth h.smooth h.base.1.slope h.slope
    (deriv_flat_of_tail (fun x hx => hd x ((le_max_left d e).trans hx)))
    (deriv_flat_of_tail (fun x hx => he x ((le_max_right d e).trans hx)))
    (h.base.positive h.pos) h.positive

def finalTime (i : Family) (ε η u : ℝ) := (timingData i).time ε - η + 2*η*u

def box (i : Family) (ε η u : ℝ) : Set Point :=
  Ico ((timingData i).time ε - η) (finalTime i ε η u) ×ˢ Icc (-18:ℝ) 18

theorem Control.last_graph (c : Control ε K C) (g : RaisedGraph ε η w i R S)
    (hm : 0 < m) (low : Shield ε m R) (h₀ : Reach ε R) :
    ∃ u U, 0 < u ∧ Front ε (stage R S) u ∧ Regular (stage R S u) U ε := by
  obtain ⟨D,L,M,hl,hM,p⟩ := g.paths
  have hstart : Reach ε (stage R S 0) := by simpa using h₀
  obtain ⟨u,f⟩ := front hstart (fun _ _ => stage_mono g.lower)
  obtain ⟨r,hr,gain⟩ := c.gain p hl.le hm
  have hzero : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  obtain ⟨T,V,h₁,h₂,h₃⟩ := hstart.cap (div_pos horizon_pos c.pos)
    (g.stage hzero).lt_horizon
  have step : Reach ε (fun x => stage R S 0 x + r) := by
    apply gain _ hzero _ _ h₁ h₂ h₃
    intro x _ j _
    exact low T V h₁ (stage R S 0 x,x) ⟨(p.positive 0 hzero x).le,h₃ x⟩ (by simp) j
  have hu := f.positive p hM hr step
  obtain ⟨U,hU⟩ := f.solution p hu hM (div_pos horizon_pos c.pos)
    (fun _ h => (g.stage h).lt_horizon)
    (fun _ _ h hb => (c.estimate _ _ h hb).bg)
  exact ⟨u,U,hu,f,hU⟩

theorem Control.shared_spacing (c : Control ε K C) (v : Regular T V ε)
    (u' : Regular S U ε) (ht : ∀ x, T x ≤ horizon/ε) (hs : ∀ x, S x ≤ horizon/ε)
    {z : Point} (hz : Below T z) (hz' : Below S z) (hpos : 0 < z.1) (j : Family) :
    α V j z = α U j z ∧ Bootstrap.J (X V) (α V) j z = Bootstrap.J (X U) (α U) j z := by
  have bg := (c.estimate T V v ht).bg
  have bg' := (c.estimate S U u' hs).bg
  have he (x) := (v.datum.initial x).trans (u'.datum.initial x).symm
  have ha := bg.label_eq bg' hz hz' he j
  have hx := bg.chart_germ bg' hz hz' hpos he j
  refine ⟨ha,?_⟩
  unfold Bootstrap.J Interaction.spacing Bootstrap.q
  rw [hx.fderiv_eq,ha]

theorem Control.check_at (c : Control ε K C) (g : RaisedGraph ε η w i R S)
    (low : Shield ε m R) (rays : RaisedRays ε η w 18 i R u (stage R S u) U)
    (hd : ∀ q ∈ box i ε η u, d ≤ Interaction.spacing (X U i) q)
    (hs : s ∈ Ico (0:ℝ) u) (v : Regular T V ε) (ht : ∀ x, T x ≤ horizon/ε)
    (hi : ∀ x, stage R S s x < T x) (x : ℝ) :
    Enough V (min m d) (stage R S s x,x) := by
  let z := (stage R S s x,x)
  have h₁ : s ∈ Icc (0:ℝ) 1 := ⟨hs.1,hs.2.le.trans rays.roof.fraction.2⟩
  have hp : 0 < z.1 := (g.stage h₁).positive x
  have hz : Below T z := ⟨hp.le,hi x⟩
  intro _ j hj
  rcases le_or_gt z.1 (R z.2) with hR|hR
  · exact (min_le_left _ _).trans (low T V v z hz hR j)
  have hlt : z.1 < stage R S u z.2 := by
    have hpos : 0 < S x - R x :=
      (sub_nonneg.mpr (g.lower x)).lt_of_ne fun he => by
        change R x < R x + s*(S x - R x) at hR
        simp [← he] at hR
    exact add_lt_add_left (mul_lt_mul_of_pos_right hs.2 hpos) _
  have hb : Below (stage R S u) z := ⟨hp.le,hlt⟩
  have he := c.shared_spacing v rays.regular ht
    (fun x => (rays.roof.lt_horizon x).le) hz hb hp j
  change |α V j z| ≤ 18 at hj
  rw [he.1] at hj
  have hji : j = i := Classical.byContradiction fun hn =>
    not_lt.mpr hj (rays.foreign hb hR.le hn)
  subst j
  have hx := (rays.roof.window (hR.trans hlt) hR.le hlt.le).2.1
  have hq : (z.1,α U i z) ∈ box i ε η u :=
    ⟨⟨hx ▸ hR.le,hlt.trans_le ((rays.roof.upper _).trans_eq
      (congrArg (fun y => y + 2*η*u) hx))⟩,abs_le.mp hj⟩
  exact (min_le_right _ _).trans ((hd _ hq).trans_eq he.2.symm)

theorem Control.continuation (c : Control ε K C) (g : RaisedGraph ε η w i R S)
    (hm : 0 < m) (low : Shield ε m R) (hu : 0 < u) (f : Front ε (stage R S) u)
    (rays : RaisedRays ε η w 18 i R u (stage R S u) U) (hd : 0 < d)
    (bound : ∀ q ∈ box i ε η u, d ≤ Interaction.spacing (X U i) q) :
    (timingData i).time ε + η ≤ finalTime i ε η u := by
  obtain ⟨D,L,M,hl,hM,p⟩ := g.paths
  obtain ⟨r,hr,gain⟩ := c.gain p hl.le (lt_min hm hd)
  have step (s : ℝ) (hs : s ∈ Ico (0:ℝ) u) : Reach ε (fun x => stage R S s x + r) := by
    have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs.1,hs.2.le.trans f.member.2⟩
    obtain ⟨T,V,v,ht,hi⟩ := (f.before _ hs).cap (div_pos horizon_pos c.pos)
      (g.stage hs').lt_horizon
    exact gain _ hs' T V v ht hi (c.check_at g low rays bound hs v ht hi)
  rw [finalTime,(f.close p hu hM hr step).1]
  linarith

end MHDFourCusp.Regional
end
