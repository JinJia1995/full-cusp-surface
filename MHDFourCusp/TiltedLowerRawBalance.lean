import MHDFourCusp.TiltedLowerSignedCore

/-!
# The material balance before splitting the pressure rows

Keep the actual row error inside the normal matrix. This gives the
pointwise identity used by the signed sum at every word length.
The change of transverse variables modifies the time mass and the
background while preserving the normal square and the full row.
-/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureRows (Chart Axis D dy db)
open PressureEnergy (Graph totalDiv)
open Divergence (dt)
open scoped ContDiff

private theorem transfer_raw {d d₀ j T T₀ b b₀ g k Q w : ℝ}
    (hr : d - j*T - b = d₀ - j*T₀ - b₀)
    (he : d₀ + g*(k*Q) - j*T₀ = b₀ + w) :
    d + (g*k)*Q + (-j)*T = b + w := by
  linarith only [hr, he]

theorem entrance_raw_balance
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (α : Word)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : ContDiffAt ℝ 2 g x) (h0 : ∀ᶠ y in 𝓝 x, D dt g y = 0)
    (hgb : D db g x = 0) (hn : g x ≠ 0) (h : Smooth q (affineClock t d₀ g x)) :
    let F := affineClock t d₀ g
    let p := F x
    let G := PressureEnergy.Solution.graph q cut ν
    let f := G.fields
    let a := lowerClockSlope t g x
    let W := entranceWordColumn q t d₀ g α
    let Z := G.Z W p
    let L := Ring.inverse (f.lowerClockMatrix p a)
    let r := -D dt (q.J ∘ F) x
    G.FrameC1 p → Graph.ColumnC1 W p →
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a i| ≤ 1/4) →
    totalDiv (current G W t d₀ g) x + (g x * f.m' p) * f.A p (f.M p Z) (L (f.M p Z)) +
      r * mass G W t d₀ g x =
      background G W t d₀ g x + fullRow G W p a (g x) := by
  intro F p G f a W Z L r hG hW hs ha
  have hr := residual_eq q t d₀ g x W cut ν ht hb hy hg h0 hgb h hG hW hs ha
  have he := entrance_lower_corrected_signed_balance q t d₀ g cut ν x α
    ht hb hy hg h0 hgb h hG hW hs ha
  have hw := lower_remaining_work G W t d₀ g x ht hb hy (hg.differentiableAt (by decide))
    h0.self_of_nhds hgb hn (hG.smooth hW) hG.state hs ha h.valid.base.eigen
    (fun i => (h.valid.slope i).2)
  have collect (s w o d : ℝ) : s + (w + o) - d = s + o - d + w := by abel
  dsimp only at hr he hw
  rw [hw, collect] at he
  exact transfer_raw hr he

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
