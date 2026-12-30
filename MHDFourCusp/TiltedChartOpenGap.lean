import FullCuspLeaves

/-!
# A two-endpoint angular gap on any regular clock slice

The spacing can be strictly positive everywhere. Test both directions
from the midpoint of a chord: the linear terms cancel, and the midpoint
value is retained until the last step. No minimizing label or terminal
jet occurs in this estimate.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.History
open Cusp FullCover FullLeaves Set

private theorem midpoint_gap {F D G : ℝ → ℝ} {k : ℝ}
    (jets : ∀ u ∈ Icc (0:ℝ) 1, HasDerivAt F (D u) u ∧ HasDerivAt D (G u) u)
    (lower : ∀ u ∈ Icc (0:ℝ) 1, k ≤ G u) :
    k/4 + 2*F (1/2) ≤ F 1 + F 0 := by
  let P := fun t : ℝ => 1/2 + t
  let N := fun t : ℝ => 1/2 - t
  have plus (t : ℝ) (ht : t ∈ Icc (0:ℝ) (1/2)) : P t ∈ Icc (0:ℝ) 1 := by
    unfold P
    constructor <;> linarith only [ht.1,ht.2]
  have minus (t : ℝ) (ht : t ∈ Icc (0:ℝ) (1/2)) : N t ∈ Icc (0:ℝ) 1 := by
    unfold N
    constructor <;> linarith only [ht.1,ht.2]
  have dp (t : ℝ) : HasDerivAt P 1 t := (hasDerivAt_id' t).const_add _
  have dn (t : ℝ) : HasDerivAt N (-1) t := (hasDerivAt_id' t).const_sub _
  have step := SquareRoot.taylor_upper
    (f := fun t => -(F (P t) + F (N t)))
    (g := fun t => -(D (P t) - D (N t)))
    (k := fun t => -(G (P t) + G (N t)))
    (M := -(k+k)) (by norm_num : (0:ℝ) < 1/2)
    (fun t ht => by
      have a := (jets _ (plus t ht)).1.comp t (dp t)
      have b := (jets _ (minus t ht)).1.comp t (dn t)
      simpa only [Function.comp_def,mul_one,mul_neg_one,sub_eq_add_neg] using (a.add b).neg)
    (fun t ht => by
      have a := (jets _ (plus t ht)).2.comp t (dp t)
      have b := (jets _ (minus t ht)).2.comp t (dn t)
      simpa only [Function.comp_def,mul_one,mul_neg_one,sub_neg_eq_add] using (a.sub b).neg)
    (fun t ht => neg_le_neg (add_le_add (lower _ (plus t (Ioo_subset_Icc_self ht)))
      (lower _ (minus t (Ioo_subset_Icc_self ht)))))
  norm_num [P,N] at step
  linarith only [step]

theorem pair_gap {κ σ μ η s : ℝ} {M : Well.Space → ℝ} {p : Slope} {x z : Well.Z}
    (hκ : 0 < κ) (hσ : 0 < σ) (hs : σ ≤ s) (hμ : 0 < μ)
    (hx : Well.inWell x) (hz : Well.inWell z)
    (pos : ∀ w, Well.inWell w → 0 ≤ M (Well.point κ s p w))
    (regular : ∀ w, Well.inWell w → Well.Jet M κ s μ η p w) :
    (μ*σ*κ-η)/4 * ((z.1-x.1)^2+(z.2-x.2)^2) ≤
      M (Well.point κ s p z) + M (Well.point κ s p x) := by
  have inside (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) := Well.seg_inside hx hz hu
  have gap := midpoint_gap (F := Well.value M κ s p x (z-x))
    (D := Well.slope M κ s p x (z-x)) (G := Well.curvature M κ s p x (z-x))
    (fun u hu => Well.derivatives (inside u hu) (regular _ (inside u hu)))
    (fun u hu => Well.lower_curvature (inside u hu) hκ hσ hs hμ (regular _ (inside u hu)))
  have center := pos _ (inside (1/2) (by constructor <;> norm_num))
  simp only [Well.value,Well.one_seg,Well.zero_seg,Prod.fst_sub,Prod.snd_sub] at gap
  linarith only [gap,center]

end MHDFourCusp.MHD.PressureWord.Top.Joint.History
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.History.pair_gap
