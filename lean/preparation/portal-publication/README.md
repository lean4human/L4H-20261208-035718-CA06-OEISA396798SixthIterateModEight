# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    OEIS A396798 sixth compositional iterate modulo 8

## Original statement

    Let $A(x)\in\mathbb Z[[x]]$ be the unique ordinary formal power series with $A(0)=0$ satisfying
    $$A(x)=x+A^{\circ4}(x)\,A^{\circ5}(x).$$
    Define $A^{\circ0}(x)=x$ and $A^{\circ(k+1)}(x)=A^{\circ k}(A(x))$ for $k\ge 0$. The product in the equation is the ordinary formal power series product. Prove Hanna’s sixth conjecture.
    $$[x^n]A^{\circ6}(x)\equiv 0\pmod{8}\qquad\text{for every }n>3.$$

## Source or original work

    Paul D. Hanna, OEIS A396798 (2026), the %C clause on the sixth iterate and %F formula (1.a). Dev D. Goyal proved the conjecture in Corollary 3.2 of his October 2026 preprint.

## Definitions and assumptions

    The coefficients are integers. The index $n$ is a natural number, and $[x^n]$ extracts the ordinary coefficient of degree $n$.
