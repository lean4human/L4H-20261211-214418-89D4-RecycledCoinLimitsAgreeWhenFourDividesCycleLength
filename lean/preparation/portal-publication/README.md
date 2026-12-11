# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Do Krawec’s recycled-coin walks have the same limit on cycles of length divisible by four?

## Original statement

    Let $\psi_a=|\downarrow\downarrow\rangle=(1,0,0,0)^{\mathsf T}$ and $Q=\operatorname{diag}(1,1,1,-1)$ in the ordered coin basis $(|\downarrow\downarrow\rangle,|\downarrow\uparrow\rangle,|\uparrow\downarrow\rangle,|\uparrow\uparrow\rangle)$. The walk with memory parameter $\phi=0$ starts with coin state $\psi_a$, and the walk with $\phi=2$ starts with coin state $Q\psi_a$. Both start at vertex zero, and $Q\psi_a=\psi_a$.
    
    For every positive integer $d$ divisible by $4$, is the total variation distance between their limiting position distributions equal to zero?
    
    $$
    \frac{1}{2}\sum_{n=0}^{d-1}
    \left|\bar p(n,0;\psi_a)-\bar p(n,2;Q\psi_a)\right|=0.
    $$

## Source or original work

    Walter O. Krawec’s numerical observation and the question of its proof in the first arXiv version of History Dependent Quantum Walk on the Cycle with an Unbalanced Coin. Section Three, subsection B, pages twelve and thirteen, equation twenty-six, the paragraph on the initial state with both coins down, and figure two, panels a and b.

## Definitions and assumptions

    The position space has basis indexed by $\mathbb{Z}/d\mathbb{Z}$. In the coin basis $(|\downarrow\rangle,|\uparrow\rangle)$, let
    
    $$
    C(\theta)=
    \begin{pmatrix}
    \cos\theta & \sin\theta\\
    \sin\theta & -\cos\theta
    \end{pmatrix}.
    $$
    
    Each step applies the following three operations in order. First apply $C(\pi/4)$ to the second coin when the first coin is down, and $C(\pi(1+\phi)/4)$ when the first coin is up. Next shift the position by $-1$ if the resulting second coin is down, and by $+1$ if it is up, with arithmetic modulo $d$. Finally swap the two coins. Denote the resulting step operator by $U_\phi$.
    
    For coin state $\psi$ at vertex zero, the position probability at vertex $n$ after $t$ steps and its limiting time average are
    
    $$
    \begin{aligned}
    p(n,t,\phi;\psi)
      &= \sum_{c_1,c_2\in\{\downarrow,\uparrow\}}
      \left|\bigl(U_\phi^t(|0\rangle\otimes\psi)\bigr)_{n,c_1,c_2}\right|^2,\\
    \bar p(n,\phi;\psi)
      &= \lim_{T\to\infty}\frac{1}{T}\sum_{t=1}^{T}p(n,t,\phi;\psi).
    \end{aligned}
    $$
