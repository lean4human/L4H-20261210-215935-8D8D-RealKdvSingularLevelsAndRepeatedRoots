# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Singular levels and repeated roots in the real KdV reduction

## Original statement

    For every polynomial $c$ and every pair of real level values $(h,f)$ as specified below, is the common level of the momentum map $(H,F)$ singular over the real region $w^2-4z\ge 0$ if and only if the separation polynomial
    $$P_{h,f}(\lambda)=\lambda h-f-c(\lambda)$$
    has a repeated root?
    
    Here the common level is singular if it contains a point $(w,z,p_w,p_z)$ with $w^2-4z\ge 0$ at which $\operatorname{rank}d(H,F)<2$. The differential is taken in the original cotangent coordinates, including at $w^2-4z=0$. A repeated root means that there exists $r\in\mathbb{C}$ with $P_{h,f}(r)=P'_{h,f}(r)=0$.

## Source or original work

    Alexey V. Bolsinov, Andrey Yu. Konyaev and Vladimir S. Matveev, Research problems on relations of Integrable Systems, Liouville Foliations, and Nijenhuis Geometry, arXiv:2611.39065v1, 28 November 2026. Section 4.2, The real case, page 30, Problem 7, second question. Definitions on pages 27–29 and 68.

## Definitions and assumptions

    Use the two-degree-of-freedom KdV system with $n=1$, $d=0$ and $m(\lambda)=1$. Let $c\in\mathbb{R}[\lambda]$ be monic of degree five with five distinct real roots. In the canonical cotangent coordinates $(w,z,p_w,p_z)$ on $T^*\mathbb{R}^2$, put
    $$M=\begin{pmatrix}-w&1\\-z&0\end{pmatrix},\qquad c(M)=g_1 M+g_2 I,$$
    which defines the potentials $g_1$ and $g_2$. The Hamiltonian and first integral are
    $$\begin{aligned}
    H&=\tfrac12(2p_wp_z+wp_z^2)+g_1,\\
    F&=\tfrac12(-p_w^2-2wp_wp_z+(z-w^2)p_z^2)-g_2.
    \end{aligned}$$
    The levels are $H=h$ and $F=f$, with $h,f\in\mathbb{R}$. Over the strict real chart $w^2-4z>0$ the ordered eigenvalues of $M$ are $\lambda_{1,2}=(-w\pm\sqrt{w^2-4z})/2$. With $q_i$ the canonical momenta conjugate to $\lambda_i$, the separation relations are $q_i^2=2P_{h,f}(\lambda_i)$ for $i=1,2$.
