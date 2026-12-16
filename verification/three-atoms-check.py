"""Exact checks for the two three-site MMSE contacts. Python 3.9+, standard library."""
from fractions import Fraction as Q
from math import comb, factorial

# Monomials have variables a,b,c,d,e,u,v,x,y,z in this order.
zero = (0,) * 10


class P(dict):
    """Sparse polynomial with integer or rational coefficients."""
    def __add__(self, other):
        if not isinstance(other, P):
            other = P({zero: other})
        result = P(self)
        for alpha, v in other.items():
            result[alpha] = result.get(alpha, 0) + v
            if not result[alpha]:
                del result[alpha]
        return result

    def __mul__(self, other):
        if not isinstance(other, P):
            return P({k: v * other for k, v in self.items()}) if other else P()
        result = P()
        for i, v in self.items():
            for j, w in other.items():
                k = tuple(s + t for s, t in zip(i, j))
                result[k] = result.get(k, 0) + v * w
        return P({k: v for k, v in result.items() if v})

    __rmul__ = __mul__
    __radd__ = __add__

    def __sub__(self, other):
        return self + (-1) * other

    def value(self, point, derivative=None):
        total = Q(0)
        for alpha, v in self.items():
            if derivative is not None:
                if not alpha[derivative]:
                    continue
                v *= alpha[derivative]
            for i, n in enumerate(alpha):
                if n:
                    v *= point[i] ** (n - (i == derivative))
            total += v
        return total

    def bound(self, k):
        return sum(abs(v) * comb(sum(i), k) * factorial(k) * 3 ** (sum(i) - k)
                   for i, v in self.items() if sum(i) >= k)


a, b, c, d, e, u, v, x, y, z = (
    P({zero[:i] + (1,) + zero[i+1:]: 1}) for i in range(10))
one = P({zero: 1})


def gaussian(poly):
    # Integrate the final variable z, a standard normal.
    result = P()
    for alpha, v in poly.items():
        j, parity = divmod(alpha[-1], 2)
        if not parity:
            moment = factorial(2*j) // (2**j * factorial(j))
            result += P({alpha[:-1] + (0,): moment * v})
    return result


def coefficients():
    # The Jacobi moments and the probabilists' Hermite polynomials.
    m = [one]
    r, s, t = one, P(), P()
    for _ in range(17):
        r, s, t = s, r + a*s + b*t, s + c*t
        m.append(r)
    H = [one, z]
    for n in range(1, 16):
        H.append(z * H[n] - n * H[n-1])
    A = [m[i] * H[i] for i in range(17)]
    B = [m[i+1] * H[i] for i in range(17)]
    L = []
    for n in range(17):
        row = sum((comb(n, i)*B[i]*B[n-i] for i in range(n+1)), P())
        row -= sum((comb(n, i)*A[i]*L[n-i] for i in range(1, n+1)), P())
        L.append(row)
    return [one * (j == 0) - gaussian(L[2*j]) * Q(1, factorial(2*j))
            for j in range(9)]


def difference(f):
    return f - P({i[:1] + i[3:5] + i[1:3] + i[5:]: v for i, v in f.items()})


def G(t, b, c):
    return (t-c)*(t*t-a*t-1) - b*t


def W(t, b):
    h = t*t - a*t - 1
    return b*(one+t*t) + h*h


def inverse(M):
    # Exact Gauss-Jordan elimination with row exchanges.
    n = len(M)
    L = [row + [Q(i == j) for j in range(n)] for i, row in enumerate(M)]
    det = Q(1)
    for j in range(n):
        i = next(i for i in range(j, n) if L[i][j])
        if i != j:
            L[j], L[i] = L[i], L[j]
            det *= -1
        pivot = L[j][j]
        det *= pivot
        L[j] = [v / pivot for v in L[j]]
        for k in range(n):
            if k != j:
                L[k] = [v - L[k][j] * w for v, w in zip(L[k], L[j])]
    return det, [row[n:] for row in L]


def check(nums, F, det_lower, inv_bound, hessian_bound, terminal):
    # Each terminal entry consists of a polynomial and an open interval at q.
    n = len(nums)
    q = [Q(num, 10**12) for num in nums]
    radius = Q(1, 10**11)
    assert max(map(abs, q)) + radius < 3
    assert min(q[0], q[1], q[3]) > radius
    J = [[f.value(q, j) for j in range(n)] for f in F]
    det, C = inverse(J)
    assert det_lower < det < det_lower + 1
    norm = max(sum(map(abs, row)) for row in C)
    f0 = [f.value(q) for f in F]
    residual = max(abs(sum(t*w for t, w in zip(row, f0))) for row in C)
    H = max(f.bound(2) for f in F)
    assert norm < inv_bound and residual < Q(1, 10**12) and H < hessian_bound
    assert norm * H * radius < Q(1, 20)
    for g, lo, hi in terminal:
        assert lo < g.value(q) < hi
        assert g.bound(1) < 3 * 10**8
    print("Exact bounds verified in dimension", n)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    coeff = coefficients()
    assert coeff[:3] == [one, -1 * one, one - Q(1, 2)*a*a]
    D = list(map(difference, coeff))
    assert not any(D[:3])
    check([423012229028, 2053063769382, 2332527458924, 1589057538802,
           -528393903177], D[3:8], -23, 205, 17000000,
          [(D[8], Q(-13810, 100), Q(-13809, 100))])
    product = b*b*W(x, d)*W(y, d) - d*d*W(u, b)*W(v, b)
    check([147607693886, 2228823046395, 1542350509739, 1727600891016,
           -1269762968943, -1357577363962, 434840237540, -2188879379921,
           -396461778419],
          D[3:7] + [G(u,b,c), G(v,b,c), G(x,d,e), G(y,d,e), (v-u)-(y-x)],
          -91, 89, 520000, [
              (D[7], -5, -4), (product, 274, 275),
              (v-u, 1, 2), (y-x, 1, 2), (a+c-3*v, Q(3, 10), Q(4, 10)),
              (a+e-3*y, Q(6, 100), Q(7, 100))])
