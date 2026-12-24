# The five-and-seven case of Wu’s digit conjecture

Suppose a positive odd integer is divisible by its decimal digit product times its decimal digit sum and every digit belongs to ${5,7}$. Lean proves that the integer has exactly two fives and ends in 75. The remaining two-five family and words containing a three or nine are open in this work.

Three or more fives would force divisibility by 125. The eight possible three-digit endings over ${5,7}$ all fail that test. With exactly one five, divisibility by five puts it in the units position. If there are sevens, the resulting number has residue 5 modulo 7 even though the digit product contains a factor of 7. The one-digit case fails directly. With all sevens, divisibility requires the stronger condition $49mid n$ unless the one-digit case already fails. The repunit formula and the odd length rule out that condition. In the surviving case, divisibility by 25 restricts the ending to 75.

Chai Wah Wu posed the original conjecture in [OEIS A398768, revision 14](https://raw.githubusercontent.com/oeis/oeisdata/9b59c758280f870fb681f548fc4827e5ee2fc91c/seq/A398/A398768.seq). The written two-five reduction appears in [lukeroyle-beep’s pinned A398769 notes, Section 2](https://github.com/lukeroyle-beep/Mathematics/blob/563a474d546daf2b5195ba8b8248d0b40c2c343b/research/a398769/reviews/2026-12-11-adversarial/structure/notes.md#L86-L95). [Issue #2](https://github.com/lean4human/L4H-20261223-193926-77E1-WuDigitProductTimesSumParityWithoutOnes/issues/2) verifies a complementary five-adic valuation bound for all four odd digits.

## Reproduce

From the repository root, use Lean 4.35.0 and the Mathlib revision in `lean/environment/lake-manifest.json`.

```sh
root="$(pwd)"
scratch="$(mktemp -d)"
cd lean/environment
lake env bash -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  cp "$2/lean/targets/proposition/Target.lean" "$2/research/wu-two-fives/FiveSeven.lean" "$1/"
  cd "$1"
  lean --trust=0 -DwarningAsError=true -o Target.olean Target.lean &&
    lean --trust=0 -DwarningAsError=true -o FiveSeven.olean FiveSeven.lean &&
    leanchecker -v FiveSeven
' _ "$scratch" "$root"
```

Original proof code and explanation are licensed CC BY 4.0.
