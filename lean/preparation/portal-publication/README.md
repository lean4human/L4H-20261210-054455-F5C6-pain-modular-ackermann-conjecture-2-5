# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Pain’s Universal Threshold Absorption Conjecture for Modular Ackermann Maps

## Original statement

    For an integer $N\ge 2$, let $\operatorname{res}_N(x)$ be the least nonnegative residue of $x$ modulo $N$. Define $A_N$ on pairs of natural numbers by the recursion in Definition 2.1.
    
    $$
    \begin{aligned}
    A_N(0,n) &= \operatorname{res}_N(n+1),\\
    A_N(m+1,0) &= A_N(m,1),\\
    A_N(m+1,n+1) &= A_N\bigl(m,A_N(m+1,n)\bigr).
    \end{aligned}
    $$
    
    For each natural number $k\ge 3$, set $N=2^k$ and $c=2^k-3$. For every depth $m\ge 3$, there exists a natural number $\tau\le k$ such that
    
    $$
    A_N(m,n)=c \qquad\text{for all }n\ge \tau.
    $$

## Source or original work

    Jean-Christophe Pain, Modular Ackermann maps and hierarchical structures, arXiv:2603.25677v2 (9 June 2026). §2.3, Conjecture 2.5 (Universal threshold absorption), printed and PDF p. 4. §2, Definition 2.1, printed and PDF p. 2.

## Definitions and assumptions

    The depth $m$, input $n$, exponent $k$, and threshold $\tau$ range over natural numbers including zero, subject to the displayed bounds. The input $n$ ranges over all natural numbers at or above $\tau$.
