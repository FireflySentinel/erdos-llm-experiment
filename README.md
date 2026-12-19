This repository collects raw research output, it is not actively maintained. The Lean formalizations are used for checking. They are correct as far as they go, but they may be incomplete, and they may not match the current version of the corresponding paper, since the papers are revised separately.

**Disclaimer** *This repository contains work-in-progress, written largely by LLM. Its content has not been satisfactorily vetted. All claims should be understood as tentative, pending verification.* Novel mathematical ideas should be attributed to GPT-6 Astra.

#### Current project status ####
- **[Erdős Problem 1075](https://www.erdosproblems.com/1075)**: counterexamples for every $r\ge5$; consequently $r!/r^r$ is the smallest non-jump for $r$-uniform hypergraphs for every $r\ge5$. Lean 4 proof in [problem-1075](problem-1075). Paper: [hexagon:2611.01428](https://hexagonmath.org/2611.01428); earlier version on [Zenodo](https://doi.org/10.5281/zenodo.22667633).
- **[Erdős Problem 917](https://www.erdosproblems.com/917)**: dense $k$-critical graphs for every $k\ge8$, improving Toft's 1970 lower bound for every $k\ge8$ except $k=9$, and disproving the asymptotic formula of Problem 917 for every $k\ge12$ divisible by three. Lean 4 proof in [problem-917](problem-917). Paper: hexagon:2612.00037 (in moderation); earlier version on [Zenodo](https://doi.org/10.5281/zenodo.22569201).

## This project ##
We are using LLM agents to work on open problems from [erdosproblems.com](https://www.erdosproblems.com), with complete Lean 4 formalizations.

## Layout ##
Each problem is a self-contained Lean 4 (`v4.35.0`) project in its own directory, with its own README, a standalone `Challenge.lean`, the proved `Solution.lean`, a Comparator configuration (`comparator.json`) and `formalization.yaml`. To check one:
```bash
cd problem-1075   # or problem-917
lake exe cache get
lake build
```

## License ##
Apache License 2.0; see [LICENSE](LICENSE).
