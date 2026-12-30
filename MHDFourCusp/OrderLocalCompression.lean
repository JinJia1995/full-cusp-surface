import MHDFourCusp.OrderPair

/-!
# The four projected slopes on and off the support neighborhoods
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.General.Prescribed
open Cusp Filter Set Topology
open scoped ContDiff

variable {I : Family → Set ℝ} {a : Family → ℝ} {i j : Family} {x : ℝ}
variable (l : Layout I a)
variable (b : Fixed) (α : Family → ℝ)

def Layout.wave (j : Family) (x : ℝ) :=
  genuine j (background 1) * projection 1 (l.profile b α) j x

theorem Layout.wave_deriv (j : Family) :
    compression (background 1) (l.profile b α) j = deriv (l.wave b α j) := by
  ext x
  have h := (projection_smooth (l.plane b α) 1 j).differentiable (by simp) x
  exact (h.hasDerivAt.const_mul (genuine j (background 1))).deriv.symm

theorem Layout.wave_here (j : Family) (h : x ∈ I i) :
    l.wave b α j =ᶠ[𝓝 x] fun t => response b i j (α i) * l.piece i t := by
  filter_upwards [l.mix_here (fun k => pressure b k (α k)) h,
    l.mix_here (fun k => velocity b k (α k)) h] with t hp hv
  rw [wave,projection,profile,P,V,hp,hv,actual_row,response]
  unfold row
  ring

theorem Layout.compression_here (j : Family) (h : x ∈ I i) :
    compression (background 1) (l.profile b α) j =ᶠ[𝓝 x]
      fun t => response b i j (α i) * slope (l.chart i t) := by
  rw [l.wave_deriv]
  filter_upwards [(l.wave_here b α j h).deriv] with t ht
  exact ht.trans ((l.piece_deriv i t).const_mul (response b i j (α i))).deriv

theorem Layout.compression_off (j : Family) (h : x ∉ ⋃ i, I i) :
    compression (background 1) (l.profile b α) j x = 0 := by
  have hz : l.wave b α j =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [l.mix_off (fun k => pressure b k (α k)) h,
      l.mix_off (fun k => velocity b k (α k)) h] with t hp hv
    rw [wave,projection,profile,P,V,hp,hv,acoustic_zero,map_zero,mul_zero]
  rw [l.wave_deriv,hz.deriv.eq_of_nhds,deriv_const]

theorem Layout.compression_center (i : Family) :
    compression (background 1) (l.profile b α) i (a i) = -(1 / α i) := by
  rw [(l.compression_here b α i (l.center i)).eq_of_nhds,response_self]
  simp [chart,slope_zero]

theorem Layout.second_center (i : Family) :
    deriv (deriv (compression (background 1) (l.profile b α) i)) (a i) =
      (1 / α i) * (l.radius i)⁻¹ ^ 2 * 20000 := by
  rw [(l.compression_here b α i (l.center i)).deriv.deriv.eq_of_nhds,response_self]
  unfold chart
  rw [affine_second slope_smooth,slope_curvature]

end MHDFourCusp.MHD.General.Prescribed
end

#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.wave_deriv
#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.wave_here
#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.compression_here
#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.compression_off
#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.compression_center
#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.second_center
