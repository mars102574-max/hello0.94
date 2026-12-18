"""Propose Q20 brackets, including the two Turing buffers.

Guesses normally come from the grid alone. Every accepted bracket must pass
the Lean sign and geometry check. Every count must pass both Turing checks.
"""
import bisect
from collections import Counter
from decimal import Decimal
import math
import fast_math as fm


def word(x):
    return str(bool(x)).lower()


def cn(z):
    return f'⟨{z[0]}, {z[1]}⟩'


class FastWindows:
    def __init__(self, tight, grid, t0, step, shift, nu, eps, lo, hi, zeros, all_stencils=False,
                 poly16=False,first_order=False,sharp=False):
        self.grid = grid
        self.den = 1 << shift
        self.t0, self.step = t0, step
        self.lo, self.hi = lo, hi
        self.wa = fm.build_window_anchor(nu, t0, step, shift, self.den, eps,
                                          lo*self.den, hi*self.den)
        self.certs = {}
        self.tab_cache = {}
        self.zeros = zeros
        self.gg = [g for _, g in zeros]
        self.all_stencils = all_stencils
        self.poly16 = poly16
        self.first_order = first_order
        self.sharp = sharp
        if sharp and not first_order:raise ValueError('Sharper RS windows require first-order endpoints')
        if first_order and not (all_stencils and poly16):
            raise ValueError('First-order endpoints require a polynomial stencil')
        if not all(a < b and j+1 == k for (j,a),(k,b) in zip(zeros, zeros[1:])):
            raise ValueError('Zero guesses must be strictly ordered with consecutive indices')
        self.coarse = [(t0+a*step, t0+b*step, i, a, b) for i,(a,b) in enumerate(tight)]

    def tab(self, p):
        if p in self.tab_cache:
            return self.tab_cache[p]
        u = (p-self.t0)//self.step
        if not 12 <= u <= len(self.grid)-14:
            raise ValueError(f'Insufficient samples for endpoint {p}, increase --buffer-width')
        if self.poly16:
            sl = self.grid[u-7:u+9]
            err,z = fm.eval_poly16(self.wa,p,u-7,sl,first_order=self.first_order,sharp=self.sharp)
        else:
            sl = self.grid[u-12:u+14]
            err, z = fm.eval_tab_endpoint_budget(self.wa,p,u,sl)
        val = u, sl, err, z
        self.tab_cache[p] = val
        return val

    def pair(self, a, b):
        if (a,b) in self.certs:
            return self.certs[(a,b)]
        u, sl, el, zl = self.tab(a)
        v, sr, er, zr = self.tab(b)
        e = max(el,er)
        if zl*zr>=0 or min(abs(zl),abs(zr))*fm.Q48 <= e*Decimal('1.05'):
            return None
        c = dict(kind='sinc',pLo=a,pHi=b,u=u,v=v,sl=sl,sr=sr,err=e,neg=zl<0)
        self.certs[a,b] = c
        return c

    def touch(self, a, b, ml, mr):
        if (a,b) in self.certs:
            return self.certs[(a,b)]
        dl, dr = abs(a-self.t0-ml*self.step), abs(b-self.t0-mr*self.step)
        if max(dl,dr)>4:
            return None
        sl, sr = self.grid[ml], self.grid[mr]
        el, zl = fm.eval_touch_nudge_budget(self.wa,ml,a,dl,sl)
        er, zr = fm.eval_touch_nudge_budget(self.wa,mr,b,dr,sr)
        e = max(el,er)
        if zl*zr>=0 or min(abs(zl),abs(zr))*fm.Q48 <= e*Decimal('1.05'):
            return None
        c = dict(kind='touch',pLo=a,pHi=b,ml=ml,mr=mr,dl=dl,dr=dr,sl=sl,sr=sr,err=e,neg=zl<0)
        self.certs[a,b] = c
        return c

    def partition(self, wl, wh, max_width=None, relax_to=None):
        d = self.den
        l = bisect.bisect_right(self.gg,wl)
        r = bisect.bisect_right(self.gg,wh)
        gt = [g*d for g in self.gg[l:r]]
        if not gt:
            raise ValueError(f'No zero guesses inside ({wl},{wh}]')
        n_lo = self.zeros[l][0]-1
        # Only retain a coarse sign change if the candidate ordinates permit
        # disjoint boxes after processing both sides of every seam.
        opts = {}
        for a,b,k,ml,mr in self.coarse:
            if b<=wl*d or a>=wh*d:
                continue
            i = bisect.bisect_right(gt,a)
            if i == len(gt) or gt[i]>=b:
                continue
            if i+1<len(gt) and gt[i+1]<=b:
                continue
            opts[i]=(a,b,k,ml,mr)
        assigned={}
        ev,od,fb=[],[],[]
        for i,g in enumerate(gt):
            if i not in opts:
                continue
            a,b,k,ml,mr=opts[i]
            left = max(wl*d+1,assigned.get(i-1,(0,0))[1]+1)
            aa,bb=max(left,a),min(b,wh*d)
            if not aa<g<bb or (max_width and bb-aa>max_width):
                continue
            if (aa,bb)==(a,b) and not self.all_stencils:
                (ev if k%2==0 else od).append((ml,mr))
                assigned[i]=(a,b)
            elif self.touch(aa,bb,ml,mr):
                fb.append((aa,bb))
                assigned[i]=(aa,bb)
        for i,g in enumerate(gt):
            if i in assigned:
                continue
            left = assigned.get(i-1,(0,wl*d))[1] + 1
            right = assigned.get(i+1,(wh*d+1,0))[0] - 1
            if i+1<len(gt) and i+1 not in assigned:
                right=min(right,int((g+gt[i+1])/2)-1)
            # Try separated endpoints with a margin on each side.
            limit = max_width or self.step
            while True:
                if self.poly16:
                    a = max(left,int((g-Decimal(limit)/2).to_integral_value()))
                    b = min(right,a+limit)
                    if a<g<b and self.pair(a,b):
                        fb.append((a,b))
                        assigned[i]=(a,b)
                        break
                for frac in ('0.98','0.80','0.55','0.32','0.15'):
                    half = Decimal(limit)*Decimal(frac)/2
                    a=max(left, math.ceil(g-half))
                    b=min(right, math.floor(g+half))
                    if a<g<b and self.pair(a,b):
                        fb.append((a,b))
                        assigned[i]=(a,b)
                        break
                if i in assigned:
                    break
                if relax_to is None or limit>=relax_to:
                    raise ValueError(f'No safe sign bracket around {g/d} at width {limit}/{d}')
                limit=min(limit*2,relax_to)
        merged=[assigned[i] for i in range(len(gt))]
        assert all(a<g<b for (a,b),g in zip(merged,gt))
        assert all(b<c for (_,b),(c,_) in zip(merged,merged[1:]))
        assert wl*d<merged[0][0] and merged[-1][1]<=wh*d
        return dict(lo=wl,hi=wh,n_lo=n_lo,even_pairs=ev,odd_pairs=od,
                    fallback_pairs=sorted(fb),merged=merged,
                    n_cp=sum(i not in opts for i in range(len(gt))))

    def declarations(self):
        t, n = [], []
        for key in sorted(self.certs):
            b = self.certs[key]
            a,c=key
            end=f"{b['err']}, {word(b['neg'])}⟩"
            if b['kind']=='touch':
                n.append(f"⟨{b['ml']}, {b['mr']}, {a}, {c}, {b['dl']}, {b['dr']}, {cn(b['sl'])}, {cn(b['sr'])}, {end}")
            else:
                u,v=b['u'],b['v']
                sl,sr=(', '.join(map(cn,b[z])) for z in ('sl','sr'))
                k=7 if self.poly16 else 12
                t.append(f"⟨{a}, {c}, {u}, {v}, {u-k}, {v-k}, [{sl}], [{sr}], {end}")
        wa = '\n  '.join(f'{k} := {v}' for k,v in self.wa.items())
        lt,ln = (',\n  '.join(v) for v in (t,n))
        print('Fast certificates including guard regions',dict(Counter(b['kind'] for b in self.certs.values())))
        checker='_root_.Psi094.Interp.checkBracket' if self.poly16 else 'checkSincTabQ48Bracket'
        return f"""open Buthe.Opt.OSFFTSincTabQ48

def winAnchor : SincWindowAnchor where
  {wa}
theorem winAnchor_ok : checkSincWindowAnchor anchor128 logNu128 winAnchor = true := by decide +kernel

def tabs : List SincTabBracket := [
  {lt}]

def nudges : List TouchNudgeBracket := [
  {ln}]

def stencils : List (Nat × List CN48) := _root_.Psi094.Stage2.grids tabs nudges
def allFastRat := _root_.Psi094.Stage2.fallback tabs nudges

theorem stencils_ok : checkGridStencilsOSFFT cert core fullPb logNu128 epsGrid48 stencils = true := by decide +kernel
theorem tabs_ok : tabs.all ({checker} winAnchor) = true := by decide +kernel
theorem nudges_ok : nudges.all (checkTouchNudgeBracket winAnchor) = true := by decide +kernel
"""
