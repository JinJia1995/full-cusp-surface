import MHDFourCusp.FieldMargin

/-!
# Quantified order on the common interval of amplitudes
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

open MHDFourCusp.Cauchy (SurfaceData TorusPeriodic)
variable {V : ℝ → ℝ} {q b ε K C t u v δ : ℝ} {T : SurfaceData}

def Orders (V : ℝ → ℝ) (q b ε K C δ H : ℝ) (T : SurfaceData) (t : ℝ) : Prop :=
  Regimes V q b ε K C δ T t ∧
  (b = b₀ → tail V q ≤ 396/100 * V q →
    Earlier T 1 (-1) (-sigma V q b₀ / 2) ∧ Earlier T 1 (-1) H)

theorem orders {H : ℝ} (h : Shape V q) (he : 0 < ε) (hd : 0 < δ) (hh : 0 < H)
    (fixed : 32*strength V q*K*ε < δ) (drift : C*ε < δ) (cut : 2*K*ε < δ)
    (small : 2*K*ε < 2*H) (bound : tail V q ≤ 396/100 * V q → 2*H ≤ -sigma V q b₀)
    (per : ∀ i, TorusPeriodic (T i)) (reg : ∀ i, Continuous (T i))
    (g : BranchGaps b q ε K V T) (tr : Transition V q b ε K C T t) :
    Orders V q b ε K C δ H T t := by
  refine ⟨regimes h.amplitude he hd fixed drift cut per reg g tr,?_⟩
  rintro rfl ht
  have e := bound ht
  have lt := (tr.at_critical per reg he small (by positivity)).1 e
  exact ⟨lt,lt.weaken (by linarith only [e])⟩

theorem BallWith.improve {A ρ l : ℝ} {d : PlaneBounds} {m N P : ℕ} {τ x : Family → ℝ}
    {p₀ : Family → Localization.Profile} {post next : SurfaceData → ℝ → Prop}
    (H : BallWith post b q ε ρ A K m N P V d p₀ τ x l)
    (step : ∀ (T : SurfaceData) t, (∀ i, TorusPeriodic (T i)) → (∀ i, Continuous (T i)) →
      BranchGaps b q ε K V T → post T t → next T t) :
    BallWith next b q ε ρ A K m N P V d p₀ τ x l := by
  obtain ⟨op,zero,run⟩ := H
  refine ⟨op,zero,?_⟩
  intro Z hZ
  obtain ⟨div,u,tr,safe,T,X,R,t,roof,sl,lo,hi,disj,loc,g,first,pr,rest⟩ := run Z hZ
  exact ⟨div,u,tr,safe,T,X,R,t,roof,sl,lo,hi,disj,loc,g,first,step T t roof.time
    (fun i => (roof.location i).smooth.continuous) g pr,rest⟩

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.orders
#print axioms MHDFourCusp.MHD.General.SingleBump.BallWith.improve
