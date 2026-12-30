import MHDFourCusp

/-!
# Direct checks for the single-pressure-profile conclusions of Section 8

The comparisons concern actual times at independent angles. Existence,
trace, the first missing set and the physical charts use the same
development. The first-order center has an O(ε²) exceptional interval.
-/
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 9800
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1200
noncomputable section
namespace MHDFourCusp.MHD.General.FieldAudit
open Cusp Set SingleBump Comparison
open FullBoundary (Development Greatest)
open FullAtlas (event)
open MHDFourCusp.Cauchy (SurfaceData Height Admissible under face contacts)
open CartesianEnergy.Sobolev (H representative embed)
open scoped ContDiff

variable {V : ℝ → ℝ} {q b ε K C A ρ l δ H₀ : ℝ} {T : SurfaceData}
    {d : PlaneBounds} {m N P : ℕ} {τ x : Family → ℝ}
    {p₀ : Family → Localization.Profile} {result : SurfaceData → Prop}

def Outcome (V : ℝ → ℝ) (q b ε ρ A B : ℝ) (m : ℕ) (ξ : PressureEnergy.Space → State)
    (result : SurfaceData → Prop) : Prop :=
  ∃ u : Development (Cauchy.problem (Metric.ball (background b) ρ)
      (cauchyDatum b (pulse V) ε ξ)),
    (∀ w z, u.sol (event 0 w z) = background b + ε • Prescribed.acoustic (V w) 0 +
      ξ (Cartesian.joinSpace 2 (w,z))) ∧
    Greatest u ∧ Slab.Physical u ∧ (∀ z ∈ u.dom, 0 < u.sol z p) ∧
    ∃ (T X : SurfaceData) (R : Height) (t : ℝ),
      Admissible R ∧ under R ⊆ u.dom ∧ face R ∩ frontier u.dom = contacts T X ∧
      CompleteSlice u T X t (regularSlice u b ρ) ∧
      (∀ w z, event t w z ∉ u.dom ↔ ∃ i, t = T i z ∧ w = X i z) ∧
      (∀ i z, |T i z - (1/((-deriv V q)*SingleBump.weight b i)/ε + shift b V q i)| ≤ B*ε ∧
        |X i z - (c b i*T i z + i.sign*(q+V q/(-deriv V q)))| ≤ B*ε) ∧
      result T ∧ ∀ i, Compression u b ε i (T i) (X i) ∧
        ∃ e t₀, Comparison.PhysicalChart m u i e A b ε t₀ (T i) (X i)

private theorem read_result {post : SurfaceData → ℝ → Prop}
    (g : BallWith post b q ε ρ A K m N P V d p₀ τ x l)
    (step : ∀ T t, post T t → result T) :
    ∀ Z ∈ Metric.ball (0 : H N) (ε^P),
      Outcome V q b ε ρ A (2*d.C+3) m (representative (embed N Z)) result := by
  intro Z hZ
  obtain ⟨_,u,tr,pos,T,X,R,t,roof,sl,_,_,_,loc,_,_,post,miss,_,incoming⟩ := g.2.2 Z hZ
  refine ⟨u,tr,roof.greatest,roof.physical,pos,T,X,R,t,roof.top,roof.below,
    roof.edge,sl,miss,loc,step T t post,?_⟩
  intro i
  obtain ⟨_,_,e,_,chart⟩ := incoming i
  exact ⟨roof.pole i,e,_,chart⟩

/-- Maximum of one whole branch strictly below the minimum of the other. -/
def Before (T : SurfaceData) (r s w : ℝ) : Prop :=
  ∃ a b, IsGreatest {t | ∃ i : Family, i.branch = r ∧ ∃ y, t = T i y} a ∧
    IsLeast {t | ∃ i : Family, i.branch = s ∧ ∃ y, t = T i y} b ∧ a < b ∧ w < b-a

def Tests (V : ℝ → ℝ) (q b ε K C δ H₀ : ℝ) (T : SurfaceData) : Prop :=
  let c₀ := b₀ + ν V q*ε
  let m := -deriv V q
  (∀ i j : Family, i.branch = 1 → j.branch = -1 → ∀ y z,
    |ε*(T i y-T j z) - (difference b m + ε*sigma V q b)| ≤ K*ε^2 ∧
    (T i y = T j z → |b-c₀| ≤ C*ε^2)) ∧
  (C*ε^2 < c₀-b → Before T 1 (-1) ((c₀-b)/(32*m*ε))) ∧
  (C*ε^2 < b-c₀ → Before T (-1) 1 ((b-c₀)/(32*m*ε))) ∧
  (δ ≤ b₀-b → Before T 1 (-1) (δ/(32*m*ε))) ∧
  (δ ≤ b-b₀ → Before T (-1) 1 (δ/(32*m*ε))) ∧
  (δ*ε ≤ c₀-b → Before T 1 (-1) (δ/(32*m))) ∧
  (δ*ε ≤ b-c₀ → Before T (-1) 1 (δ/(32*m))) ∧
  (b = b₀ → δ ≤ -sigma V q b₀ → Before T 1 (-1) (-sigma V q b₀ / 2)) ∧
  (b = b₀ → δ ≤ sigma V q b₀ → Before T (-1) 1 (sigma V q b₀ / 2)) ∧
  (b = b₀ → tail V q ≤ 396/100 * V q →
    Before T 1 (-1) (-sigma V q b₀ / 2) ∧ Before T 1 (-1) H₀)

private theorem read_tests {t : ℝ} (o : Orders V q b ε K C δ H₀ T t) :
    Tests V q b ε K C δ H₀ T :=
  ⟨fun i j hi hj y z => ⟨(o.1.pairs i j hi hj y z).gap,o.1.equality i j hi hj y z⟩,
    o.1.fast,o.1.slow,o.1.fixed_fast,o.1.fixed_slow,o.1.drift_fast,o.1.drift_slow,
    o.1.critical_fast,o.1.critical_slow,o.2⟩


private theorem positive (d : PlaneBounds) : 0 < 2*d.C+3 := by
  have h := d.positive.2.2.2.2.2.2
  positivity

/-- The constants are chosen before the individual profile, the field
and the compatible perturbation. The last threshold may depend on δ. -/
theorem compact_family {I : Type*} [TopologicalSpace I] [CompactSpace I]
    {W : I → ℝ → ℝ} {r : I → ℝ} {D : ℝ} (m : ℕ)
    (h : ∀ s, Shape (W s) (r s)) (hv : ∀ s x, 0 ≤ W s x)
    (hj : ∀ n, Continuous (jet (fun s => (h s).plane) n))
    (hs : ∀ s y, D < |y| → pulse (W s) y = 0) :
    (∀ s, 0 < deriv (fun b => difference b (-deriv (W s) (r s))) b₀ ∧
      ν (W s) (r s) = -sigma (W s) (r s) b₀ /
        deriv (fun b => difference b (-deriv (W s) (r s))) b₀) ∧
    ∃ H₀ > (0:ℝ), (∀ s, tail (W s) (r s) ≤ 396/100 * W s (r s) →
      0 < ν (W s) (r s) ∧ 2*H₀ ≤ -sigma (W s) (r s) b₀) ∧
    ∃ C > (0:ℝ), ∃ B > (0:ℝ), ∃ K > (0:ℝ), ∃ ρ₀ > (0:ℝ),
    ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧ ∀ N ≥ N₀, ∃ P : ℕ, 0 < P ∧
    ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ), ∀ δ > (0:ℝ),
    ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀, ∀ s, ∀ b ∈ Icc (1:ℝ) (Real.sqrt (21/20)),
    ∀ Z ∈ Metric.ball (0 : H N) (ε^P),
      Outcome (W s) (r s) b ε ρ A B (max m 16) (representative (embed N Z))
        (Tests (W s) (r s) b ε K C δ H₀) := by
  obtain ⟨der,H₀,hH,sgn,C,hC,d,K,hK,ρ₀,hρ,N₀,hN,go⟩ :=
    formation_field_uniform m h hv hj hs
  refine ⟨der,H₀,hH,sgn,C,hC,2*d.C+3,positive d,K,hK,ρ₀,hρ,N₀,hN,?_⟩
  intro N hn
  obtain ⟨P,hP,all⟩ := go N hn
  refine ⟨P,hP,?_⟩
  intro ρ hr
  obtain ⟨A,hA,get⟩ := all ρ hr
  refine ⟨A,hA,?_⟩
  intro δ hd
  obtain ⟨e,he,small⟩ := get δ hd
  refine ⟨e,he,?_⟩
  intro ε hε s b hb
  obtain ⟨_,_,_,_,_,_,_,_,ball⟩ := small ε hε s ⟨b,hb⟩
  exact read_result ball (fun _ _ => read_tests)

/-- A single pressure profile with the assumptions stated as scalar
tests, including the necessary rise for a nonnegative critical shift. -/
theorem single_profile (m : ℕ) (smooth : ContDiff ℝ ∞ V) (compact : HasCompactSupport V)
    (hv : ∀ x, 0 ≤ V x) (even : ∀ x, V (-x) = V x) (hq : 0 < q)
    (strict : ∀ x, x ≠ q → deriv V q < deriv V x)
    (third : 0 < deriv (deriv (deriv V)) q) :
    0 < -deriv V q ∧ 0 < V q ∧
    sigma V q b₀ / commonTime V q ≤ -1590/1000 * V q + 401/1000 * tail V q ∧
    (0 ≤ sigma V q b₀ → 148/100 * V q < rise V q) ∧
    (0 < deriv (fun b => difference b (-deriv V q)) b₀ ∧
      ν V q = -sigma V q b₀ / deriv (fun b => difference b (-deriv V q)) b₀) ∧
    ∃ H₀ > (0:ℝ), (tail V q ≤ 396/100 * V q →
      0 < ν V q ∧ 2*H₀ ≤ -sigma V q b₀) ∧
    ∃ C > (0:ℝ), ∃ B > (0:ℝ), ∃ K > (0:ℝ), ∃ ρ₀ > (0:ℝ),
    ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧ ∀ N ≥ N₀, ∃ P : ℕ, 0 < P ∧
    ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ), ∀ δ > (0:ℝ),
    ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀, ∀ b ∈ Icc (1:ℝ) (Real.sqrt (21/20)),
    ∀ Z ∈ Metric.ball (0 : H N) (ε^P),
      Outcome V q b ε ρ A B (max m 16) (representative (embed N Z))
        (Tests V q b ε K C δ H₀) := by
  have h : Shape V q := ⟨smooth,compact,even,hq,strict,third⟩
  obtain ⟨der,H₀,hH,sgn,C,hC,d,K,hK,ρ₀,hρ,N₀,hN,go⟩ := formation_field m h hv
  refine ⟨h.amplitude,h.height hv,h.obstruction (hv q),h.requires_rise hv,
    der,H₀,hH,sgn,C,hC,2*d.C+3,positive d,K,hK,ρ₀,hρ,N₀,hN,?_⟩
  intro N hn
  obtain ⟨P,hP,all⟩ := go N hn
  refine ⟨P,hP,?_⟩
  intro ρ hr
  obtain ⟨A,hA,get⟩ := all ρ hr
  refine ⟨A,hA,?_⟩
  intro δ hd
  obtain ⟨e,he,small⟩ := get δ hd
  refine ⟨e,he,?_⟩
  intro ε hε b hb
  obtain ⟨_,_,_,_,_,_,_,_,ball⟩ := small ε hε ⟨b,hb⟩
  exact read_result ball (fun _ _ => read_tests)

open Bump (ψ)

/-- Numerical tests at fields on the two sides, both included in the
allowed interval. The endpoints themselves give strict separation. -/
theorem explicit_bump (m : ℕ) :
    (∀ d : ℝ, 64*d^3-64*d^2+272*d-289 = 0 ↔ d = b₀^2) ∧
    102451/100000 < b₀ ∧ b₀ < 102453/100000 ∧
    530/10000 < ν ψ Bump.q ∧ ν ψ Bump.q < 534/10000 ∧
    ∃ H₀ > (0:ℝ), 2*H₀ ≤ -sigma ψ Bump.q b₀ ∧
    ∃ C > (0:ℝ), ∃ B > (0:ℝ), ∃ K > (0:ℝ), ∃ ρ₀ > (0:ℝ),
    ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧ ∀ N ≥ N₀, ∃ P : ℕ, 0 < P ∧
    ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
    ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀,
    b₀+530/10000*ε ∈ Icc 1 (Real.sqrt (21/20)) ∧
    b₀+534/10000*ε ∈ Icc 1 (Real.sqrt (21/20)) ∧
    ∀ b ∈ Icc (1:ℝ) (Real.sqrt (21/20)), ∀ Z ∈ Metric.ball (0 : H N) (ε^P),
      Outcome ψ Bump.q b ε ρ A B (max m 16) (representative (embed N Z)) (fun T =>
        Tests ψ Bump.q b ε K C (1/50000) H₀ T ∧
        (b = b₀ → Before T 1 (-1) H₀) ∧
        (b ≤ b₀+530/10000*ε → Before T 1 (-1) (1/50000/(32*Bump.m))) ∧
        (b₀+534/10000*ε ≤ b → Before T (-1) 1 (1/50000/(32*Bump.m)))) := by
  obtain ⟨pol,lo,hi,a,g,_,H₀,hH,sgn,C,hC,d,K,hK,ρ₀,hρ,N₀,hN,go⟩ := formation_explicit m
  refine ⟨pol,lo,hi,a,g,H₀,hH,sgn,C,hC,2*d.C+3,positive d,K,hK,ρ₀,hρ,N₀,hN,?_⟩
  intro N hn
  obtain ⟨P,hP,all⟩ := go N hn
  refine ⟨P,hP,?_⟩
  intro ρ hr
  obtain ⟨A,hA,e,he,small⟩ := all ρ hr
  refine ⟨A,hA,e,he,?_⟩
  intro ε hε
  obtain ⟨f,s,apply_all⟩ := small ε hε
  refine ⟨f,s,?_⟩
  intro b hb
  obtain ⟨_,_,_,_,_,_,_,_,ball⟩ := apply_all ⟨b,hb⟩
  exact read_result ball (fun _ _ o => ⟨read_tests o.1,o.2⟩)

/-- Keeping the full local data fixed, compare the two endpoint
profiles and all the intermediate ones with a common ε and ball. -/
theorem remote_profiles (m : ℕ) :
    (∀ θ ∈ Icc (0:ℝ) (1/2), ∀ x, |x| < 1/1000 → ∀ n,
        iteratedDeriv n (Remote.profile θ) x = iteratedDeriv n (Remote.profile 0) x) ∧
    sigma (Remote.profile 0) Remote.point b₀ < 0 ∧
    0 < sigma (Remote.profile (1/2)) Remote.point b₀ ∧
    ∃ a ∈ Ioo (0:ℝ) (1/2), ∃ r > (0:ℝ),
      (∀ θ ∈ Icc (0:ℝ) (1/2), sigma (Remote.profile θ) Remote.point b₀ = 0 ↔ θ = a) ∧
    ∃ B > (0:ℝ), ∃ K > (0:ℝ), ∃ ρ₀ > (0:ℝ),
    ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧ ∀ N ≥ N₀, ∃ P : ℕ, 0 < P ∧
    ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
    ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀, ∀ θ ∈ Icc (0:ℝ) (1/2),
    ∀ Z ∈ Metric.ball (0 : H N) (ε^P),
      Outcome (Remote.profile θ) Remote.point b₀ ε ρ A B (max m 16)
        (representative (embed N Z)) (fun T =>
        (∀ i j : Family, i.branch = 1 → j.branch = -1 → ∀ y z,
          |T i y - T j z - commonTime ψ Bump.q * (Remote.base + Remote.gain * θ^2)| ≤ K*ε ∧
          (T i y = T j z → |θ-a| ≤ 2*K/r*ε)) ∧
        (2*K/r*ε < a-θ → Before T 1 (-1) (r*(a-θ)/2)) ∧
        (2*K/r*ε < θ-a → Before T (-1) 1 (r*(θ-a)/2)) ∧
        (θ = 0 → Before T 1 (-1) (r*a/2)) ∧
        (θ = 1/2 → Before T (-1) 1 (r*(1/2-a)/2))) := by
  obtain ⟨data,neg,pos,a,ha,hr,zero,d,K,hK,ρ₀,hρ,N₀,hN,go⟩ := Remote.formation_remote m
  refine ⟨fun θ h => (data θ h).2.2.2.1,neg,pos,a,ha,Remote.rate a,hr,zero,
    2*d.C+3,positive d,K,hK,ρ₀,hρ,N₀,hN,?_⟩
  intro N hn
  obtain ⟨P,hP,all⟩ := go N hn
  refine ⟨P,hP,?_⟩
  intro ρ hp
  obtain ⟨A,hA,e,he,small⟩ := all ρ hp
  refine ⟨A,hA,e,he,?_⟩
  intro ε hε θ hθ
  obtain ⟨_,_,_,_,_,_,_,_,ball⟩ := small ε hε ⟨θ,hθ⟩
  exact read_result ball fun _ _ o =>
    ⟨fun i j hi hj y z => ⟨o.error i j hi hj y z,o.equal i j hi hj y z⟩,
      o.fast,o.slow,o.without,o.with_bumps⟩

#print axioms remote_profiles
#print axioms compact_family
#print axioms single_profile
#print axioms explicit_bump

end MHDFourCusp.MHD.General.FieldAudit
end
