# Loop Equations Characterize Random Matrix Statistics

Paul Bourgade and Jiaoyang Huang

[Read the manuscript](characterization.pdf) · [LaTeX source](characterization.tex) · [Lean coverage](../COVERAGE.md) · [Theorem 6.5](../THEOREM65.md)

This manuscript accompanies the Lean formalization. The [arXiv version cited by the project](https://arxiv.org/abs/2607.07617v2) is available separately.

## Version notes

- Equation (6.42) uses the final coordinate $z_{n+m}$. The explanation of the principal square roots uses the angular restriction in the definition of the configuration space.
- In Theorem 6.5, (6.44) treats the order-zero term and (6.45) concerns derivatives of positive order. Step 5 of the proof repeats this convention.
- Equation (8.46) uses $c_*\min\{2,\beta\}$ as the uniform positive lower bound. This includes $0<\beta<1$.
- The source includes the typeset bibliography and uses distinct labels for the application sections and the two branch asymptotic displays.

## Rebuilding the PDF

Run these commands in this directory with a TeX Live installation. The source includes all references, so there is no separate BibTeX step.

```sh
for pass in 1 2 3
do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error characterization.tex || exit 1
done
```

For local builds that leave the repository verification snapshot unchanged, copy the source to an empty working directory before running the commands.
