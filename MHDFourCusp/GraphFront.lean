import MHDFourCusp.GraphUnion
import MHDFourCusp.GraphHomotopy

/-!
# The last reachable parameter

The open region below the limiting graph is obtained by uniqueness.
A single uniform gain on the earlier graphs would move the parameter
independently of the chosen truncation.
-/

set_option autoImplicit false
namespace MHDFourCusp.Regional
open Set Filter Topology PlaneFlow PlaneRays MHD

variable {P : ℝ → ℝ → ℝ} {D L M ε u r B : ℝ} {K : Set State}

structure Front (ε : ℝ) (P : ℝ → ℝ → ℝ) (u : ℝ) : Prop where
  member : u ∈ Icc (0:ℝ) 1
  before : ∀ s ∈ Ico (0:ℝ) u, Reach ε (P s)
  bound : ∀ s ∈ Icc (0:ℝ) 1, Reach ε (P s) → s ≤ u

theorem front (h₀ : Reach ε (P 0))
    (hm : ∀ s t : ℝ, s ≤ t → ∀ x, P s x ≤ P t x) : ∃ u, Front ε P u := by
  let E := {s : ℝ | s ∈ Icc (0:ℝ) 1 ∧ Reach ε (P s)}
  have bz : (0:ℝ) ∈ E := ⟨⟨le_rfl,zero_le_one⟩,h₀⟩
  have ne : E.Nonempty := ⟨_,bz⟩
  have up : ∀ s ∈ E, s ≤ 1 := fun _ hs => hs.1.2
  have bd : BddAbove E := ⟨1,up⟩
  refine ⟨sSup E,⟨le_csSup bd bz,csSup_le ne up⟩,?_,fun s hs h => le_csSup bd ⟨hs,h⟩⟩
  intro s hs
  obtain ⟨t,ht,hst⟩ := exists_lt_of_lt_csSup ne hs.2
  exact ht.2.down (hm s t hst.le)

theorem Front.positive (h : Front ε P u) (p : Paths P D L M) (hm : 0 < M)
    (hr : 0 < r) (h₀ : Reach ε (fun x => P 0 x + r)) : 0 < u := by
  let t := min (r/M) 1
  have ht : t ∈ Ioc (0:ℝ) 1 := ⟨lt_min (div_pos hr hm) zero_lt_one,min_le_right _ _⟩
  have htg : t*M ≤ r := (le_div_iff₀ hm).mp (min_le_left _ _)
  have hs := Ioc_subset_Icc_self ht
  apply ht.1.trans_le (h.bound _ hs (h₀.down ?_))
  intro x
  linarith only [p.growth 0 (left_mem_Icc.mpr zero_le_one) t hs ht.1.le x,htg]

theorem Front.near (h : Front ε P u) (hp : 0 < u) (hm : 0 < M) (hr : 0 < r) :
    ∃ s ∈ Ico (0:ℝ) u, M*(u-s) < r := by
  let s := max 0 (u - r/(2*M))
  have hs : s ∈ Ico (0:ℝ) u :=
    ⟨le_max_left _ _,max_lt hp (sub_lt_self _ (div_pos hr (by positivity)))⟩
  have h₁ : u - s ≤ r/(2*M) := by linarith only [show u - r/(2*M) ≤ s from le_max_right _ _]
  have h₂ := (le_div_iff₀ (show 0 < 2*M by positivity)).mp h₁
  have := h.member
  exact ⟨s,hs,by linarith⟩

theorem Front.close (h : Front ε P u) (p : Paths P D L M) (hp : 0 < u)
    (hm : 0 < M) (hr : 0 < r)
    (step : ∀ s ∈ Ico (0:ℝ) u, Reach ε (fun x => P s x + r)) :
    u = 1 ∧ Reach ε (P 1) := by
  obtain ⟨s,hs,hs'⟩ := h.near hp hm (half_pos hr)
  let t := min (u + r/(2*M)) 1
  have ht₁ : u ≤ t := le_min (le_add_of_nonneg_right (by positivity)) h.member.2
  have ht₂ : t ∈ Icc (0:ℝ) 1 := ⟨hp.le.trans ht₁,min_le_right _ _⟩
  have ht₃ : (t-u)*(2*M) ≤ r := by
    rw [← le_div_iff₀ (by positivity),sub_le_iff_le_add']
    exact min_le_left _ _
  have hrt : Reach ε (P t) := by
    apply (step s hs).down
    intro x
    have g := p.growth s ⟨hs.1,hs.2.le.trans h.member.2⟩ t ht₂ (hs.2.le.trans ht₁) x
    linarith only [g,ht₃,hs']
  have ht₄ := h.bound t ht₂ hrt
  have hu : u = 1 := h.member.2.eq_or_lt.resolve_right fun hl =>
    not_le.mpr (lt_min (lt_add_of_pos_right u (div_pos hr (by positivity : 0 < 2*M))) hl) ht₄
  exact ⟨hu,ht₄.antisymm ht₁ |>.trans hu ▸ hrt⟩

theorem Front.solution (h : Front ε P u) (p : Paths P D L M) (hp : 0 < u)
    (hm : 0 < M) (hb : 0 < B) (hi : ∀ s ∈ Icc (0:ℝ) 1, ∀ x, P s x < B)
    (bg : ∀ T U, Regular T U ε → (∀ x, T x ≤ B) → Background T U 1 K) :
    ∃ W, Regular (P u) W ε := by
  apply regular_union (K := K) (p.slope u h.member) (p.positive u h.member)
  intro z hz
  obtain ⟨s,hs,hs'⟩ := h.near hp hm (sub_pos.mpr hz.2)
  have hs'' : s ∈ Icc (0:ℝ) 1 := ⟨hs.1,hs.2.le.trans h.member.2⟩
  obtain ⟨T,U,h₁,h₂,h₃⟩ := (h.before s hs).cap hb (hi s hs'')
  have g := p.growth s hs'' u h.member hs.2.le z.2
  exact ⟨_,_,_,h₁,bg T U h₁ h₂,⟨hz.1,by linarith only [g,hs',h₃ z.2]⟩,rfl⟩

end MHDFourCusp.Regional
