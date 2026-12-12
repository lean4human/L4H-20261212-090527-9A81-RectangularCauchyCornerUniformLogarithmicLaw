# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Uniform logarithmic trace-norm law for rectangular Cauchy corners

## Original statement

    Prove that the corner is trace class and that there is an absolute constant $C\ge 0$ such that
    $$\left|\|C_{a,L,R}\|_1-\tfrac12\log(1+2m/a)\right|\le C$$
    uniformly in the shift and both side lengths, including $M=\infty$.

## Source or original work

    loning, Trureturing Books, issue 10057, 2026. First checklist item, uniform bounded difference for unequal sides.

## Definitions and assumptions

    Let $a>0$ and $L,R\in[0,\infty]$ with $m=\min(L,R)<\infty$ and $M=\max(L,R)$. Use complex Lebesgue $L^2$ spaces on the open intervals, with $L^2(0,0)=\{0\}$. Let $C_{a,L,R}\colon L^2(0,R)\to L^2(0,L)$ be the integral operator with kernel $[a-i(u+v)]^{-1}$. Write $\|\cdot\|_1$ for the full trace norm. The kernel may be extended by zero to the full real line.

## Source attribution

Authors: loning

Location: First checklist item, uniform bounded difference for unequal sides. 核对清单第一项，长短边不等时的一致有界差。

loning supplied the subsequent written proof in the same issue thread. The theorem and the proof subsections on dilation and transpose, the rotated integral, and square compression. The comparison and tail bounds give the stated uniform constant. loning 在同一议题的后续评论中给出了书面证明。定理及证明中的伸缩与转置、旋转积分、方形与压缩三节。方形比较与尾项估计给出所列一致常数。

Previous manuscript commit: `40fda8d964c50f23fb78d857618116c2be31ec5a`

## 中文题面

证明该角算子属于迹类，且存在绝对常数 $C\ge 0$，使
$$\left|\|C_{a,L,R}\|_1-\tfrac12\log(1+2m/a)\right|\le C$$
对移位和两条边长一致成立，包括 $M=\infty$。
