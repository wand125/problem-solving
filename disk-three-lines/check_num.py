"""Numerical checks (mpmath, 30 digits): wedge formula and derivatives, sign of f_a'', the crossing u = 2d, and A*."""
import mpmath as mp
mp.mp.dps = 30

def W(x, t):
    b = t - mp.asin(x * mp.sin(t))
    return b - x * mp.sin(b)

def W_green(x, t):
    """Independent formula: boundary integral over apex -> lower ray end -> arc -> upper ray end."""
    def hit(a):
        u = (mp.cos(a), mp.sin(a)); b = x * u[0]; L = -b + mp.sqrt(b * b + 1 - x * x)
        return (x + L * u[0], L * u[1])
    A, B = hit(t), hit(-t)
    ang = mp.atan2(A[1], A[0]) - mp.atan2(B[1], B[0])
    return (x * B[1] + ang - A[1] * x) / 2

err = 0
for x in [mp.mpf(v) for v in ("-0.8", "-0.3", "0", "0.25", "0.6", "0.9")]:
    for t in [mp.mpf(v) for v in ("0.1", "0.5", "1.0", "1.4")]:
        H = mp.sqrt(1 - x**2 * mp.sin(t)**2); L = H - x * mp.cos(t)
        err = max(err, abs(W(x, t) - W_green(x, t)),
                  abs(mp.diff(lambda y: W(y, t), x) + 2 * L * mp.sin(t)),
                  abs(mp.diff(lambda s: W(x, s), t) - L**2))
print("wedge formula / derivatives, max error:", mp.nstr(err, 3))

def xi(a, t):
    lo, hi = mp.mpf(-1), mp.mpf(1)
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if W(mid, t) > a else (lo, mid)
    y = (lo + hi) / 2
    for _ in range(8):
        H = mp.sqrt(1 - y**2 * mp.sin(t)**2); L = H - y * mp.cos(t)
        y -= (W(y, t) - a) / (-2 * L * mp.sin(t))
    return y

worst, n = -mp.inf, 0
for a in [mp.mpf(v) for v in ("0.01", "0.05", "0.2", "0.5", "1.0", "1.5", "2.5")]:
    for k in range(1, 40):
        t = mp.mpf(k) / 40 * mp.pi / 2
        if not a < 2 * t + mp.sin(2 * t):
            continue
        if abs(xi(a, t)) > mp.mpf("0.99999"):
            continue
        worst = max(worst, mp.diff(lambda s: xi(a, s) * mp.cos(s), t, 2)); n += 1
print(f"f_a'' on {n} grid points: max = {mp.nstr(worst, 6)} (negative = concave)")

d = mp.findroot(lambda d: 6 * mp.sqrt(3) * d**2 - (3 * (mp.acos(d) - d * mp.sqrt(1 - d**2)) - mp.pi), 0.196)
u = mp.findroot(lambda u: 3 * mp.sqrt(3) / 4 * u**2 - W(u, mp.pi / 6), 0.39)
print("d =", mp.nstr(d, 30))
print("crossing u/2 - d =", mp.nstr(u / 2 - d, 3))
print("A* = 3 sqrt3 d^2 =", mp.nstr(3 * mp.sqrt(3) * d**2, 25), "  A*/pi =", mp.nstr(3 * mp.sqrt(3) * d**2 / mp.pi, 25))
