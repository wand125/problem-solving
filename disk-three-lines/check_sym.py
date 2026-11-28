"""Symbolic checks for Steps 4 and 5 (SymPy).
W(x,t) = beta - x sin(beta), beta = t - asin(x sin t);  H = sqrt(1 - x^2 sin^2 t), L = H - x cos t.
Checks W_x = -2 L sin t, W_t = L^2, and f'' for f = x cos t along W(x(t),t) = const."""
import sympy as sp
x, t = sp.symbols('x t', real=True)
H = sp.sqrt(1 - x**2 * sp.sin(t)**2)
L = H - x * sp.cos(t)
beta = t - sp.asin(x * sp.sin(t))
W = beta - x * sp.sin(beta)
print("W_x + 2 L sin t =", sp.simplify(sp.diff(W, x) + 2 * L * sp.sin(t)))
print("W_t - L^2      =", sp.simplify(sp.diff(W, t) - L**2))
xp = L / (2 * sp.sin(t))                      # x'(t) = -W_t / W_x
xpp = sp.diff(xp, x) * xp + sp.diff(xp, t)    # x''(t)
f2 = (xpp - x) * sp.cos(t) - 2 * xp * sp.sin(t)
closed = -sp.Rational(15, 16) * H - (2 * L - H)**2 / (16 * H) - sp.Rational(3, 4) * L * sp.cot(t)**2
print("f'' - closed form =", sp.simplify(sp.expand(sp.simplify(f2 - closed))))
