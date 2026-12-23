# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Must a number with no zeros or ones be even if its digit product times its digit sum divides it?

## Original statement

    Let $n$ be a positive integer. Write $S(n)$ for the sum of its decimal digits and $P(n)$ for their product, counting every occurrence. Use the ordinary decimal expansion without leading zeros.
    
    Suppose every digit of $n$ is in $\{2,3,4,5,6,7,8,9\}$ and
    $$P(n)S(n)\mid n.$$
    Must $n$ be even? Under this divisibility condition, this is equivalent to asking whether at least one digit must be even.
    
    For example, $432$ qualifies because $P(432)=24$, $S(432)=9$ and $432=2\cdot24\cdot9$.

## Source or original work

    Chai Wah Wu posed the conjecture and its equivalent odd number version. Olivier Gérard recorded the underlying divisibility condition and David A. Corneth the restriction on digits. In Open Math Agents, LAPRAI and wtho704 stated the two versions. darad124 noted their equivalence. PieLord757, dogaozden and dreadloop contributed case splits and partial checks. The Mathematics repository of lukeroyle-beep reports a finite search through forty seven digits.

## Definitions and assumptions

    The base is ten. The divisor is the single integer $P(n)S(n)$. There is no upper bound on the number of digits.
