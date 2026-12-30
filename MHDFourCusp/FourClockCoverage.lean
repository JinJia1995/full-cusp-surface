import FullCuspRaw
import FullCuspReduction

/-! Reduce coverage of every transverse label to the raw top tests.
The physical clock construction and the flat angular bounds are
separate inputs. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Cauchy
open Cusp Cusp.FullAtlas.Cuts Cusp.FullCover Cusp.FullSchur

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : FullAtlas.Cuts ι 2 E} {G : Geometry g}
  {h : PlaneControl G} {K C : ℝ}

/-- The exact numerical budget passed from the angular estimates to
the upstream covering theorem. -/
theorem covered_of_clock_tests
    {F : ι → ℝ × Angles × ℝ → ℝ}
    (test : FullSine.Tests h F K C)
    {κ η : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1/12)
    (hnarrow : h.width*h.ε < h.Tf*κ/20)
    (hδ : 0 ≤ (584*(C+K*h.width))*h.ε)
    (hmixed : (584*(C+K*h.width))*h.ε ≤ K)
    (hbud : 2 * ((K*loss G.k K)*(9*h.finish*κ)^2 +
      2*(((584*(C+K*h.width))*h.ε)*loss G.k K)*(9*h.finish*κ) +
      ((584*(C+K*h.width))*h.ε)*loss G.k K) ≤ η)
    (herror : η < G.a*(h.Tf/2)*κ)
    (cut : Angles → Slope → ι) (s : Angles → Slope → ℝ)
    (hclock : ∀ y p, ‖p‖ ≤ κ → ∀ z,
      g.H (cut y p) (y+z) = height (qCos κ) vSin (s y) p z)
    (htouch : ∀ y p, ‖p‖ ≤ κ → ∃ z, (∀ j, |z j| ≤ Real.pi) ∧
      ∃ x ∈ Set.Ioo (-g.R) g.R,
        g.P (cut y p) 1 (g.H (cut y p) (y+z)) (y+z) x = 0)
    (hper : ∀ i t x j, Function.Periodic (fun a => F i (t,a,x))
      ((2*Real.pi) • (Pi.single j 1 : Angles))) :
    g.Covered := by
  let clocks : RawClocks h :=
    { κ := κ
      μ := G.a
      K := K
      δ := (584*(C+K*h.width))*h.ε
      η := η
      radius := hκ
      small := hκ'
      narrow := hnarrow
      rate := G.slow
      nonnegative := hδ
      mixed := hmixed
      budget := hbud
      error := herror
      cut := cut
      move := (· + ·)
      origin := add_zero
      s := s
      clock := hclock
      touch := htouch
      raw := fun y p hp => test.raw (cut y p) y κ (s y) p
        (hclock y p hp) (hper (cut y p)) }
  exact clocks.covered

end MHDFourCusp.Cauchy

#print axioms MHDFourCusp.Cauchy.covered_of_clock_tests

