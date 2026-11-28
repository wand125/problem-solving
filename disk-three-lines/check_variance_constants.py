"""Interval-arithmetic check (python-flint arb, 200 bits) of the 14 constant inequalities used in the proof of the variance theorem (Section 6)."""
from flint import arb, ctx
ctx.prec = 200
pi = arb.pi(); deg = pi/180; B = arb(73)/5
d = lambda x: pi - 2*x - 2*x.sin()
H = lambda x: B*(1 - x.cos()) + arb(5)/2*d(x) - arb(25)/16
g = lambda x: (6*x.cos() - 1)/x.sin()
f_half = pi/3 + arb(3).sqrt()/2
checks = {
 "f(1/2) > pi/sqrt3": f_half > pi/arb(3).sqrt(),
 "2 f(1/2) > sqrt B": 2*f_half > B.sqrt(),
 "sqrt B > 3.8": B.sqrt() > arb("3.8"),
 "B tan16deg < 5": B*(16*deg).tan() < 5,
 "H(26deg) > pi^2/3": H(26*deg) > pi**2/3,
 "H(32deg) + d(38deg)^2 > pi^2/3": H(32*deg) + d(38*deg)**2 > pi**2/3,
 "d(38deg) > 0": d(38*deg) > 0,
 "sin26deg > 2/5": (26*deg).sin() > arb(2)/5,
 "sin116deg > 2/5": (116*deg).sin() > arb(2)/5,
 "sqrtB/4 a > (a+2)/7 for a>=2/5 (at a=2/5)": B.sqrt()/4*arb(2)/5 > (arb(2)/5+2)/7,
 "sqrtB/4 > 1/7 (slope)": B.sqrt()/4 > arb(1)/7,
 "K(26,38,116) < 1.72": (g(26*deg)+g(38*deg)+g(116*deg))/7 < arb("1.72"),
 "(8pi/3)*1.72 < B": 8*pi/3*arb("1.72") < B,
 "sin13deg > 1/6": (13*deg).sin() > arb(1)/6,
}
for k,v in checks.items(): print(("OK  " if v else "FAIL"), k)
print("K(26,38,116) =", ((g(26*deg)+g(38*deg)+g(116*deg))/7).str(12))
# H is decreasing on (0, 32 deg]: H'(x) = (1 + cos x)(B tan(x/2) - 5) < 0 because tan(x/2) <= tan 16 deg.
