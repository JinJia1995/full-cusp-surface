import MHDFourCusp.GraphAdvance

/-!
# One solution through the four earlier plateaus

The profile, the four locations and interaction corrections are fixed.
No solution on a time interval of order 1/ε is assumed.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Regional
open MHD PlaneRays PlaneFlow Set Filter Topology Family
open scoped ContDiff

variable {P : ℝ → ℝ → ℝ} {K : Set State} {ε C D L M m η w : ℝ}
  {T R : ℝ → ℝ}

def Shield (ε m : ℝ) (R : ℝ → ℝ) :=
  ∀ T U, Regular T U ε → ∀ z, Below T z → z.1 ≤ R z.2 →
    ∀ i, m ≤ Bootstrap.J (X U) (α U) i z

theorem Control.traverse (c : Control ε K C) (p : Paths P D L M)
    (hl : 0 ≤ L) (hm : 0 < M) (h₀ : Reach ε (P 0))
    (mono : ∀ s t : ℝ, s ≤ t → ∀ x, P s x ≤ P t x)
    (hb : ∀ x, P 1 x < horizon/ε) (hd : 0 < m) (low : Shield ε m (P 1)) :
    Reach ε (P 1) := by
  obtain ⟨r,hr,gain⟩ := c.gain p hl hd
  have step (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (h : Reach ε (P s)) :
      Reach ε (fun x => P s x + r) := by
    have hu (x : ℝ) := (mono _ _ hs.2 x).trans_lt (hb x)
    obtain ⟨T,U,h₁,h₂,h₃⟩ := h.cap (div_pos horizon_pos c.pos) hu
    apply gain s hs T U h₁ h₂ h₃
    intro x _ i _
    exact low T U h₁ (P s x,x) ⟨(p.positive s hs x).le,h₃ x⟩ (mono _ _ hs.2 x) i
  obtain ⟨u,f⟩ := front h₀ mono
  have hp := f.positive p hm hr (step 0 (left_mem_Icc.mpr zero_le_one) h₀)
  exact (f.close p hp hm hr fun s hs =>
    step s ⟨hs.1,hs.2.le.trans f.member.2⟩ (f.before s hs)).2

theorem EarlierGraph.lt_horizon (h : EarlierGraph ε η w R) (he : 0 < ε) (x : ℝ) :
    R x < horizon/ε :=
  (h.1.bounds x).2.trans_lt (div_lt_div_of_pos_right (lt_add_one _) he)

theorem EarlierGraph.positive (h : EarlierGraph ε η w R) (he : 0 < ε) (x : ℝ) : 0 < R x :=
  (div_pos (half_pos rightFast.τ_pos) he).trans_le (h.1.bounds x).1

theorem Control.first_graph (c : Control ε K C) (h : EarlierGraph ε η w R)
    (hd : 0 < m) (low : Shield ε m R) (h₀ : Reach ε (fun _ => 1)) : Reach ε R := by
  obtain ⟨_,htail⟩ := h.1.tail
  obtain ⟨a,ha,hmin,L,M,hl,hm,p⟩ := paths_small_constant h.1.smooth h.1.slope
    (deriv_flat_of_tail htail) (h.positive c.pos) zero_lt_one
  have hstart : Reach ε (interpolate (fun _ => a) R 0) := by
    rw [interpolate_zero]
    exact h₀.down fun _ => ha.2.le
  have hstop := c.traverse p hl.le hm hstart (fun _ _ => interpolate_mono hmin)
    (by rw [interpolate_one]; exact h.lt_horizon c.pos) hd (by rw [interpolate_one]; exact low)
  simpa using hstop

theorem precontact (hη : 0 < η) :
    ∃ w γ : ℝ, 0 < w ∧ 0 < γ ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∃ R, EarlierGraph ε η w R ∧ Shield ε (γ*ε) R ∧ Reach ε R := by
  obtain ⟨K,C,hc⟩ := controlled
  obtain ⟨w,γ,hw,hg,hs⟩ := spacing hη
  refine ⟨w,γ,hw,hg,?_⟩
  filter_upwards [hc,hs,start] with ε c h h₀
  obtain ⟨R,hR,low⟩ := h
  exact ⟨R,hR,low,c.first_graph hR (mul_pos hg c.pos) low h₀⟩

end MHDFourCusp.Regional
end
