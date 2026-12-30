// Integer interval certificate for the two-site curvature inequality.
// See the manuscript section on a positive weight floor for the
// equations, domain tests, changes of variables and bisection rule.
// Each endpoint is in units of 2^(-32). The only approximation is
// enclosing a rational operation by rounding its endpoints outwards.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>

namespace {
using std::max;
using std::min;
using Z = std::int64_t;
using Big = __int128;
#ifndef FRACTION_BITS
#define FRACTION_BITS 32
#endif
static_assert(28 <= FRACTION_BITS && FRACTION_BITS <= 36);
constexpr Z unit = Z(1) << FRACTION_BITS;
constexpr Z cap = Z(1) << 61;

Z checked(Big x) {
    if (x < -cap || x > cap) throw std::overflow_error("fixed-point range");
    return static_cast<Z>(x);
}

// Products of two endpoints are bounded by 2^122 before rounding.
Z down(Big n, Z d = unit) {
    if (d <= 0) throw std::domain_error("positive divisor required");
    return checked(n < 0 ? -((-n + d - 1) / d) : n / d);
}

struct I {
    Z l, h;
    I(int n = 0) : l(checked(Big(n)*unit)), h(l) {}
    static I span(Z a, Z b) {
        if (a > b) throw std::logic_error("empty interval");
        I x;
        x.l = checked(a);
        x.h = checked(b);
        return x;
    }
};

I point(Z x) { return I::span(x, x); }
I lo(I x) { return point(x.l); }
I hi(I x) { return point(x.h); }
I join(I a, I b) { return I::span(a.l, b.h); }
I meet(I a, I b) { return I::span(max(a.l, b.l), min(a.h, b.h)); }
I operator+(I a, I b) { return I::span(a.l+b.l, a.h+b.h); }
I operator-(I a, I b) { return I::span(a.l-b.h, a.h-b.l); }
I operator*(I a, I b) {
    Big p = Big(a.l)*b.l, q = Big(a.l)*b.h;
    Big r = Big(a.h)*b.l, s = Big(a.h)*b.h;
    return I::span(down(min(min(p,q),min(r,s))), -down(-max(max(p,q),max(r,s))));
}
I operator/(I a, I b) {
    if (b.l <= 0) throw std::domain_error("division interval");
    return I::span(down(Big(a.l)*unit, a.l < 0 ? b.l : b.h),
                  -down(-Big(a.h)*unit, a.h > 0 ? b.l : b.h));
}
I rat(int p, int q) { return I(p)/q; }
I half() { return point(unit/2); }
I sq(I a) { return a*a; }

// Enclose X = sqrt(s) cot(sqrt(s)) at a point, extended by zero
// after pi^2/4. Alternating Taylor bounds for cos and sinc.
I cot_value(I s) {
    if (s.l >= 5*unit/2) return 0;
    I c = 1, f = 1, term = 1;
    for (int j = 1; j <= 4; ++j) {
        term = term*s/((2*j-1)*(2*j));
        I sign = j%2 ? -1 : 1;
        c = c+sign*term;
        f = f+sign*term/(2*j+1);
    }
    term = term*s/90;
    I value = join(c-term,c)/join(f-term/11,f);
    return I::span(max(Z(0),value.l),max(Z(0),value.h));
}

using Box = std::array<I,5>;
enum class Region { central, large_v, large_x };

bool positive(I a, I b, I c) {
    // Lower quadratic on [0,1]. A possible interior minimum
    // is checked by the sign of 4AC-B^2.
    Z A = a.l, B = b.l, C = c.l;
    if (A <= 0 || A+B+C <= 0) return false;
    if (C <= 0 || B >= 0 || B+2*C <= 0) return true;
    return Big(4)*A*C > Big(B)*B;
}

// In the first two regions b=1, l=x. In the third b=1/x, l=1.
// In all cases M=b*z and the upper wave number is t=l*z.
bool verify(const Box& box, Region region) {
    auto [z, arg, r, u, v] = box;
    bool tail = region == Region::large_x;
    I b = tail ? arg : I(1), l = tail ? I(1) : arg;
    I M = z*b, s = sq(z*l), m = M*u, l2 = sq(l);
    if (s.l >= 5*unit/2 || (M+s/3).l >= unit) return true;

    // a is the fraction tau*t^2 divided by the upper jump factor.
    // low bounds the contribution from the ground mode.
    I low, a;
    if (region == Region::central) {
        I k = u*(u+v);
        if ((M*(u+v)*(1-m/3)).l > unit) return true;
        if (v.h < (u*(r*r-1)).l) return true;
        if ((v*(1+(1+2*r)*m)).h < (r*(r+2)*u*(1-m)).l) return true;
        if (((2+r)*(1-u+M*(rat(3,10)*k+l2/3))).l
            > ((2-r)*(v+(l2+1)/2)).h) return true;

        // At fixed u+v, E decreases in u. At fixed u it increases in u+v.
        auto e = [](I U, I S, I X) { return (1-U)*S/(X+(2-U)*S); };
        I E = join(e(hi(u),lo(u+v),hi(l2)), e(lo(u),hi(u+v),lo(l2)));
        E = meet(E,join(0,half()));
        I C = 4*u*E*(1-m/2)/(1+r*sq(1-m)+M*v*(1-2*E));
        C = meet(C,join(0,rat(11,16)));
        I y = v*(half()-m/3);
        low = y*(1-2*M*C)-(4-3*u)*C;
        a = join((1-hi(u))*lo(l2)/(lo(l2)+hi(k)),
                 (1-lo(u))*hi(l2)/(hi(l2)+lo(k)));
    } else {
        a = u; // independent variable on [0,1]
        low = tail ? rat(-11,4) : I(3);
    }

    // X decreases and H=s+X^2 increases up to pi^2/4.
    I left = cot_value(lo(s)), right = cot_value(hi(s));
    I X = join(right,left);
    I H = join(lo(s)+sq(left),hi(s)+sq(right));
    I p = X-M;
    if (p.h <= 0) return true;
    p = meet(p,join(0,1));
    if (region == Region::central &&
        (M-m+rat(3,10)*m*M*(u+v)+1-X).l > ((2-r)/2).h) return true;

    I dx = X-H, h = 2*a-1, w = sq(b)+l2;
    I Y = meet(z*w+(1+r)*b*p, (1+r)*b*X+z*(l2-r*sq(b)));
    I W = meet(z*w+2*b*p, 2*b*X+z*(l2-sq(b)));
    I L = l2*sq(p)+sq(Y);
    if (L.l < unit/16 || W.h <= 0) return false;
    // Second side of the stationarity test, using P < m
    // and the exact expression for M+Q in terms of p.
    if (region == Region::central && W.l > 0 &&
        ((2+r)*(1-u+M*(u*(u+v)/3+l2/2))).h <
        ((2-r)*(v/2+(1+l2)*p/W)).l) return true;
    I N = (z*w+b*h)*H+b*h*r*sq(p);
    I D = rat(157,100)*L+l*N;
    if (D.l < unit/32) return false;

    I dp = dx-2*a*M;
    I dV = 2*z*l2+2*b*dx+4*a*b*p;
    I dY = 2*z*l2+(1+r)*b*dx+2*a*b*((1-r)*M+(1+r)*p);
    I dL = 2*l2*p*(p+dp)+2*Y*dY;
    I dN = (2*z*l2+4*a*b*M+2*a*b)*H+(z*w+b*h)*2*(s+X*dx)
           +2*a*b*r*sq(p)+2*b*h*r*p*dp;

    // Only a lower bound is needed for the first fraction of F.
    I F = lo(w)/hi(b*W)-2*(l2*p+b*(r-1)*Y)/L;
    I G = (3-2*a)*W+2*dV-2*W*dL/L;
    I J = W*(N*dL/L-dN);
    I R = l/D;
    return positive(F+low, G*R, J*sq(R));
}

struct Count {
    Z leaves = 0;
    int depth = 0;
};

void visit(Box box, Region region, int depth, Count& count) {
    if (verify(box,region)) {
        ++count.leaves;
        count.depth = max(count.depth,depth);
        return;
    }
    if (depth >= 65) throw std::runtime_error("unresolved box");
    constexpr int weight[5] = {40,20,14,14,3};
    int axis = 0;
    Z best = -1;
    for (int j=0; j<5; ++j) {
        I q = box[j];
        Z score = (q.h-q.l)*weight[j];
        if (j == 1 && region != Region::large_x)
            score = checked((Big(score)*2*unit)/(2*unit+q.l));
        if (j == 4) score = checked((Big(score)*4*unit)/(4*unit+q.l));
        if (score > best) {
            best = score;
            axis = j;
        }
    }
    I x = box[axis];
    Z mid = (x.l+x.h)/2;
    if (mid <= x.l || mid >= x.h) throw std::runtime_error("split");
    box[axis] = I::span(x.l,mid);
    visit(box,region,depth+1,count);
    box[axis] = I::span(mid,x.h);
    visit(box,region,depth+1,count);
}

void run(const char* name, Region r, I z, I arg, I v) {
    Count c;
    visit({z,arg,join(0,2),join(0,1),v},r,0,c);
    std::cout << name << " verified on " << c.leaves
              << " boxes, maximum depth " << c.depth << std::endl;
}
} // namespace

int main() {
    run("large x",Region::large_x,join(0,rat(8,5)),join(0,rat(1,6)),0);
    run("large v",Region::large_v,join(0,rat(1,10)),join(0,6),0);
    run("central",Region::central,join(0,1),join(0,6),join(0,16));
}
