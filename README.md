# Must a number with no zeros or ones be even if its digit product times its digit sum divides it?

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

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Evenness under divisibility by the digit product times the digit sum without ones

https://raw.githubusercontent.com/oeis/oeisdata/9b59c758280f870fb681f548fc4827e5ee2fc91c/seq/A398/A398768.seq

Paper 6b2b995f5291bc5a93a93e2b / 3 / root

SHA-256: b6bd9a37d4ab468e7e758798dbad4c77b44787ac3921bf053c5ff884d4528512

Chai Wah Wu, OEIS A398768, revision fourteen, lines five through seven, divisibility rule and evenness conjecture.

%N A398768 Numbers in A049102 without the digit '1'.
%C A398768 Terms k in A387032 such that k is a multiple of (product of digits of k) * (sum of digits of k).
%C A398768 Conjecture: all terms are even, i.e. all terms must contain an even digit.
