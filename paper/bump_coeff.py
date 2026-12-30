#!/usr/bin/env python3
"""Reproduce the single-bump data in sections 1 and 3 of the formation paper.

Run 'python3 paper/bump_coeff.py --check' to compare two composite Simpson
grids with the tables and figures in the English manuscript. Only the
standard library is used. These floating-point calculations are separate from the Lean proofs.
"""

import argparse
import re
from itertools import combinations
from math import copysign, exp, fsum, sqrt
from pathlib import Path

GAMMA = 5.0 / 3.0
FAMILIES = (1, 3, 5, 7)
FAST, SLOW = (sqrt(5.0) + 1.0) / 2.0, (sqrt(5.0) - 1.0) / 2.0
C = dict(zip(FAMILIES, (-FAST, -SLOW, SLOW, FAST)))
Q = 3.0 ** (-0.25)
PULSE = (1.0, 0.1, 0.0, 0.0)  # pressure, longitudinal and transverse velocity, B2
COLUMNS = {i: (1.0, c, -(c*c - 1)/c, c*c - 1) for i, c in C.items()}


def dot(a, b):
    return fsum(x*y for x, y in zip(a, b))


# At rest the longitudinal matrix is symmetric on this four-dimensional block.
ROWS = {i: tuple(x/dot(r, r) for x in r) for i, r in COLUMNS.items()}
H = {i: dot(ROWS[i], PULSE) for i in FAMILIES}  # h_i = H_i times the bump


def matrix_derivative(w, v):
    """D C[w] v at rest, using D(1/rho)[w] = -w_p."""
    p, u, _, b = w
    x, y, z, h = v
    return (u*x + GAMMA*p*y, -p*x + u*y + (b-p)*h,
            u*z + p*h, b*y + u*h)


def matrix_second(w, v):
    """D^2 C[w,w] v at rest."""
    p, _, _, b = w
    t = (1 + GAMMA)*p*p
    return (0.0, t*v[0] + (t-2*b*p)*v[3], -t*v[3], 0.0)


def speed_derivative(i, w):
    return dot(ROWS[i], matrix_derivative(w, COLUMNS[i]))


def column_change(i, w):
    """Coordinates of D r_i[w] in the rest basis, normalized by r_i^p = gamma p."""
    v = matrix_derivative(w, COLUMNS[i])
    coeff = {j: dot(ROWS[j], v)/(C[i]-C[j]) for j in FAMILIES if j != i}
    coeff[i] = GAMMA*w[0] - fsum(coeff.values())
    return coeff


def row_derivative(i, w, v):
    # Differentiate ell_i r_j = delta_ij and expand v in the rest basis.
    return -fsum(dot(ROWS[j], v)*column_change(j, w)[i] for j in FAMILIES)


def genuine_derivative(i):
    """D g_i[r_i] = D^2 lambda_i[r_i,r_i] + D lambda_i[D r_i[r_i]]."""
    r = COLUMNS[i]
    coeff = column_change(i, r)
    # The diagonal change of normalization cancels in the eigenvalue Hessian.
    second = dot(ROWS[i], matrix_second(r, r)) + 2*fsum(
        coeff[j]*dot(ROWS[i], matrix_derivative(r, COLUMNS[j]))
        for j in FAMILIES if j != i)
    return second + fsum(coeff[j]*speed_derivative(i, COLUMNS[j]) for j in FAMILIES)


def bump(x):
    """The bump and its first two derivatives, extended by zero."""
    if abs(x) >= 1.0:
        return 0.0, 0.0, 0.0
    d = 1 - x*x
    value = exp(-1/d)
    return value, -2*x*value/d**2, 2*(3*x**4-1)*value/d**4


def overlap(i, j, k, a, panels):
    """Integrate h'_j h'_k and its label derivative on the common support."""
    u, v = C[i]-C[j], C[i]-C[k]
    # One of the two shifts can vanish. Both cannot vanish for a pair j < k.
    stop = min((copysign(1.0, w)-a)/w for w in (u, v) if w)
    step = stop/panels
    terms, changes = [], []
    for n in range(panels+1):
        weight = 1 if n in (0, panels) else 4 if n % 2 else 2
        _, f, df = bump(a + u*(n*step))
        _, g, dg = bump(a + v*(n*step))
        terms.append(weight*f*g)
        changes.append(weight*(df*g + f*dg))
    factor = step*H[j]*H[k]/3.0
    return factor*fsum(terms), factor*fsum(changes)


def coefficients(i, panels):
    """Return c_i, A_i, tau_i, c_i tau_i, sigma_i, xi_i, c_i sigma_i+xi_i, beta_i."""
    a = copysign(Q, C[i])
    y, dy, ddy = bump(a)
    third = 24*a**3*y/(1-a*a)**4  # 3a^4 = 1 at each minimizing label
    g = speed_derivative(i, COLUMNS[i])
    tau = -1/(g*H[i]*dy)
    b = -fsum(speed_derivative(i, COLUMNS[j])*H[j]/(C[i]-C[j])
              for j in FAMILIES if j != i)
    # The first term in V_2 and the local contribution to Q share psi psi'.
    local = g*row_derivative(i, PULSE, PULSE) + genuine_derivative(i)*H[i]**2
    q_terms = [local*y*dy]
    dq_terms = [local*(dy*dy + y*ddy)]
    for j, k in combinations(FAMILIES, 2):
        r, s = COLUMNS[j], COLUMNS[k]
        pair = (C[k]-C[j])*(row_derivative(i, r, s) - row_derivative(i, s, r))
        integral, derivative = overlap(i, j, k, a, panels)
        q_terms.append(g*pair*integral)
        dq_terms.append(g*pair*derivative)
    sigma = tau*b*y + tau**2*fsum(q_terms)
    shift = a + tau*g*H[i]*y
    beta = -(b*dy + tau*fsum(dq_terms))/(tau*g*H[i]*third)
    return C[i], abs(g)*H[i], tau, C[i]*tau, sigma, shift, C[i]*sigma+shift, beta


def table(text, marker):
    """Read the first tabular environment after a section marker."""
    rows = {}
    block = text.split(marker, 1)[1].split(r"\begin{tabular}", 1)[1].split(r"\end{tabular}", 1)[0]
    for line in block.splitlines():
        cells = [s.strip().strip("$") for s in line.rstrip("\\ ").split("&")]
        if cells[0] in ("1", "3", "5", "7"):
            i = int(cells[0])
            if i in rows:
                raise ValueError(f"Repeated family {i} after {marker}")
            rows[i] = cells[1:]
    if tuple(rows) != tuple(reversed(FAMILIES)):
        raise ValueError(f"Unexpected family order after {marker}")
    return rows


def check_figures(text, values):
    """Check the speed samples and both piecewise linear graphs in the scaled plane."""
    def points(line):
        return [(float(x), float(y)) for x, y in re.findall(r"\(([-.\d]+),([-.\d]+)\)", line)]

    lines = text.splitlines()
    speeds = [points(line) for line in lines if line.startswith(r"\draw[line width=1pt,")]
    speeds = [curve for curve in speeds if len(curve) > 100]
    if len(speeds) != 4:
        raise ValueError("Expected four central speed curves")
    for i, curve in zip(FAMILIES, speeds):
        a = copysign(Q, C[i])
        factors = {j: speed_derivative(i, COLUMNS[j])*H[j] for j in FAMILIES}
        if len(curve) != 402:
            raise ValueError(f"Wrong sample count for family {i}")
        for n, (t, v) in enumerate(curve):
            expected = fsum(factors[j]*bump(a+(C[i]-C[j])*t)[0] for j in FAMILIES)
            if t != n/200 or abs(expected-v) > 0.5e-6:
                raise ValueError(f"Speed sample {n} for family {i} disagrees with the linearization")

    sites = [(values[i][3], values[i][2]) for i in FAMILIES]
    markers = [point for s in lines if "fill=white,very thick]" in s for point in points(s)]
    if len(markers) != 4 or any(abs(a-b) > 0.5e-6 for p, q in zip(markers, sites) for a, b in zip(p, q)):
        raise ValueError("Wrong marked contact positions or times")
    roof, = [points(s) for s in lines if s.startswith(r"\draw[ink,line width=1.2pt,line join=round]")]
    cone, = [points(s) for s in lines if s.startswith(r"\draw[ink!61,densely dashed,line width=.8pt]")]
    fill, = [points(s) for s in lines if s.startswith(r"\fill[sea!8] (-10,0)")]
    if fill != [(-10, 0), *roof, (10, 0)]:
        raise ValueError("Shading does not follow the roof")
    for data, slope in ((roof, -.38), (cone, 1/FAST)):
        if not data or data[0][0] != -10 or data[-1][0] != 10:
            raise ValueError("The scaled graph must cover [-10,10]")
        # A change of the active affine piece can only occur at an intersection.
        pieces = [(m, t-m*z) for z, t in sites for m in (-slope, slope)]
        if data is roof:
            pieces.append((0, 2.35))
        corners = [(b2-b1)/(m1-m2) for (m1, b1), (m2, b2) in combinations(pieces, 2) if m1 != m2]
        for (u, p), (v, q) in zip(data, data[1:]):
            if not u < v:
                raise ValueError("Unordered graph vertices")
            for x in [u, v, *(r for r in corners if u < r < v)]:
                heights = [t+slope*abs(x-z) for z, t in sites]
                expected = max(2.35, *heights) if data is roof else min(heights)
                # Each endpoint coordinate is rounded to six decimal places.
                if abs(p+(q-p)*(x-u)/(v-u)-expected) > 1e-6:
                    raise ValueError(f"Scaled graph disagrees with the envelope at X = {x}")


def check_tables(values):
    directory = Path(__file__).resolve().parent
    english = (directory / "MHD_Four_Cusp_Formation.tex").read_text(encoding="utf-8")
    check_figures(english, values)
    leading = table(english, r"\subsection{Computing the four times directly from the datum}")
    shifts = table(english, r"\step{A numerical check on the original datum}")
    for i, data in values.items():
        _, factor, tau, location, sigma, shift, position, beta = data
        if leading[i][:2] != [("+" if i > 4 else "-") + ("f" if i in (1, 7) else "s"),
                             "q" if i > 4 else "-q"]:
            raise ValueError(f"Wrong branch or label in family {i}")
        for name, printed, calculated in (
            ("leading", leading[i][2:], (factor, tau, location)),
            ("shifts", shifts[i], (sigma, shift, position, beta)),
        ):
            actual = [float(s) for s in printed]
            expected = [float(f"{x:.6f}") for x in calculated]
            if actual != expected:
                raise ValueError(f"{name} family {i} has {actual}, expected {expected}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="also compare the tables and figures")
    args = parser.parse_args()
    coarse = {i: coefficients(i, 2048) for i in FAMILIES}
    fine = {i: coefficients(i, 4096) for i in FAMILIES}
    error = max(abs(x-y) for i in FAMILIES for x, y in zip(coarse[i], fine[i]))
    print(" i" + "".join(f"{k:>14}" for k in ("c", "A", "tau", "c*tau", "sigma", "xi", "c*sigma+xi", "beta")))
    for i in reversed(FAMILIES):
        print(f"{i:2}" + "".join(f"{x:14.9f}" for x in fine[i]))
    print(f"Maximum change from 2048 to 4096 panels = {error:.3g}")
    if error > 1e-9:
        raise ArithmeticError("Quadrature grids disagree by more than 1e-9")
    if args.check:
        check_tables(fine)
        print("All 28 numerical entries agree to six decimals.")
        print("The four speed curves, contact points, roof and cone envelope match the paper.")


if __name__ == "__main__":
    main()
