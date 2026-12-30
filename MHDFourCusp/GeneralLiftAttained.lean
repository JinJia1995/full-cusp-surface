import MHDFourCusp.GeneralLiftBands
import MHDFourCusp.RaisedRays

/-!
# Attainment of the physical labels under a moving plateau

Both ends of the fixed horizontal band are in the development. The
actual inverse label is continuous there and brackets the entire
principal interval. Restriction then gives each earlier regular ray.
-/

set_option autoImplicit false
set_option maxHeartbeats 430000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneRays (Profile Background X α event)
open PlaneFlow (Below Travel)
open Regional (Attained)
open scoped ContDiff

variable {T : ℝ → ℝ} {U : Profile} {b : ℝ} {K : Set State}
    {i : Family} {s t a A w c C : ℝ}

theorem attained_restrict (h : Attained T U i t a)
    (bg : Background T U b K) (hs : s ∈ Icc 0 t) : Attained T U i s a := by
  have h₁ : Below T (s,X U i (s,α U i (t,X U i (t,a)))) ∧
      Travel (PlaneRays.speed U i) s (α U i (t,X U i (t,a)))
        (X U i (s,α U i (t,X U i (t,a)))) :=
    (bg.velocity i).on_ray h.below hs
  rw [h.inverse] at h₁
  have he : α U i (s,X U i (s,a)) = a := h₁.2.label_eq
  have ch : PlaneEquations.CharacteristicAt i U (X U i) (s,α U i (s,X U i (s,a))) :=
    bg.characteristic i h₁.1
  rw [he] at ch
  exact ⟨h₁.1,he,h₁.2,ch⟩

theorem attained_band (bg : Background T U b K)
    (hw : 0 < w) (ht : 0 ≤ t) (ha : |a| ≤ A) (hc : C + A ≤ w)
    (hT : ∀ x, |x-c| ≤ w → t < T x)
    (hb : ∀ x, Below T (t,x) → |x-c-α U i (t,x)| ≤ C) :
    Attained T U i t a := by
  have below (x : ℝ) (hx : x ∈ Icc (c-w) (c+w)) : Below T (t,x) :=
    ⟨ht,hT x (abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩)⟩
  have cont : ContinuousOn (fun x => α U i (t,x)) (Icc (c-w) (c+w)) := by
    intro x hx
    exact ((bg.inverse i (below x hx)).1.continuousAt.comp (f := fun y => (t,y))
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hl : c-w ≤ c+w := by linarith only [hw]
  have lower : α U i (t,c-w) ≤ a := by
    have h₁ := abs_le.mp (hb _ (below _ (left_mem_Icc.mpr hl)))
    linarith only [h₁.1,hc,(abs_le.mp ha).1]
  have upper : a ≤ α U i (t,c+w) := by
    have h₁ := abs_le.mp (hb _ (below _ (right_mem_Icc.mpr hl)))
    linarith only [h₁.2,hc,(abs_le.mp ha).2]
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hl cont (show a ∈
    Icc (α U i (t,c-w)) (α U i (t,c+w)) from ⟨lower,upper⟩)
  change α U i (t,x) = a at he
  have tr : Travel (PlaneRays.speed U i) t (α U i (t,x)) x :=
    (bg.velocity i).travel (below x hx)
  have ch : PlaneEquations.CharacteristicAt i U (X U i) (t,α U i (t,x)) :=
    bg.characteristic i (below x hx)
  rw [he] at tr ch
  have ex : X U i (t,a) = x := tr.position_eq
  exact ⟨by rw [ex]; exact below x hx,by rw [ex,he],by rw [ex]; exact tr,ch⟩

variable {δ T₀ θ : ℝ} {R g : ℝ → ℝ}

def liftedTime (T₀ δ θ : ℝ) := T₀ - 2*δ + 3*δ*θ

theorem raised_plateau (hR : ∀ x, |x-c| ≤ w → R x = T₀ - δ)
    (hg : ∀ x, |x| ≤ w → g x = 2*δ) (θ x : ℝ) (hx : |x-c| ≤ w) :
    raised R g c δ θ x = liftedTime T₀ δ θ := by
  rw [raised,hR x hx,hg _ hx,liftedTime]
  ring

theorem lifted_range (hd : 0 < δ) (hθ : θ ∈ Ioc (1/3:ℝ) 1) :
    liftedTime T₀ δ θ ∈ Ioc (T₀-δ) (T₀+δ) := by
  unfold liftedTime
  exact ⟨by nlinarith only [hd,hθ.1],by nlinarith only [hd,hθ.2]⟩

theorem attained_plateau (bg : Background T U b K)
    (hw : 0 < w) (hT : ∀ x, |x-c| ≤ w → liftedTime T₀ δ θ ≤ T x)
    (hd : 0 < δ) (hθ : θ ∈ Ioc (1/3:ℝ) 1)
    (ht : t ∈ Ico 0 (liftedTime T₀ δ θ)) (ha : |a| ≤ A) (hc : C+A ≤ w)
    (hb : ∀ z, Below T z → |z.1-T₀| ≤ δ → |z.2-c-α U i z| ≤ C) :
    Attained T U i t a := by
  let s := max t (T₀-δ)
  have endp := lifted_range (T₀ := T₀) hd hθ
  have hs : s < liftedTime T₀ δ θ := max_lt ht.2 endp.1
  have ht' : t ≤ s := le_max_left _ _
  have hs' : |s-T₀| ≤ δ := abs_le.mpr ⟨by linarith only [show T₀-δ ≤ s from le_max_right _ _],
    by linarith only [hs,endp.2]⟩
  refine attained_restrict (attained_band (c := c) bg hw (ht.1.trans ht') ha hc ?_ ?_) bg ⟨ht.1,ht'⟩
  · exact fun x hx => hs.trans_le (hT x hx)
  · exact fun x hx => hb _ hx hs'

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.attained_plateau
