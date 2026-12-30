<!-- Copyright (c) Meta Platforms, Inc. and affiliates. -->

# AutoformBench

[![License: CC BY-NC 4.0](https://img.shields.io/badge/License-CC%20BY--NC%204.0-blue.svg)](LICENSE)
[![Lean 4.32.2](https://img.shields.io/badge/Lean-4.32.2-purple.svg)](https://lean-lang.org/)

AutoformBench is a benchmark for evaluating the formalization of mathematical
statements in Lean 4. This source-free release contains 341
audited problems, clean-room grading workspaces, a deterministic Harbor adapter,
and task-level leaderboard data.

The benchmark uses Lean `v4.32.2` and Mathlib commit
`905b95818eb32af7874a58b427f50c1711a5e96c`.

Paper [here](https://github.com/facebookresearch/autoformbench/blob/main/paper.pdf)

## Results at a glance

<p align="center">
  <a href="figures/budget_conditioned_cost_usd.pdf"><img src="figures/budget_conditioned_cost_usd.png" width="100%" alt="Tasks solved as a function of maximum spend per task"></a>
</p>

<p align="center">
  <a href="figures/model_capability.pdf"><img src="figures/model_capability.png" width="100%" alt="Model solve rates at a 200 dollar per-task budget"></a>
</p>

Performance and cost efficiency on the full 341-task benchmark. Select either
figure to open its vector PDF.

## Leaderboard

The official ranking uses the full frozen **341-task** benchmark in the paper's
source-present evaluation condition. The linked task-level CSVs cover all 341
tasks.

<!-- leaderboard:start -->
| Rank | Model | Solved | Results |
| ---: | --- | ---: | --- |
| 1 | GPT-6 Astra | 281 / 341 (82.4%) | [CSV](leaderboard_data/gpt-6-astra.csv) |
| 2 | Opus 5 | 211 / 341 (61.9%) | [CSV](leaderboard_data/opus-5.csv) |
| 3 | GPT-5.6 Sol | 201 / 341 (58.9%) | [CSV](leaderboard_data/gpt-5.6-sol.csv) |
| 4 | Fable 5 | 181 / 341 (53.1%) | [CSV](leaderboard_data/fable-5.csv) |
| 5 | DeepSeek V4.1 Flash | 180 / 341 (52.8%) | [CSV](leaderboard_data/deepseek-v4.1-flash.csv) |
| 6 | Gemini 3.7 Flash | 179 / 341 (52.5%) | [CSV](leaderboard_data/gemini-3.7-flash.csv) |
| 7 | Kimi K3 | 165 / 341 (48.4%) | [CSV](leaderboard_data/kimi-k3.csv) |
| 8 | Sonnet 5 | 152 / 341 (44.6%) | [CSV](leaderboard_data/sonnet-5.csv) |
| 9 | Opus 4.8 | 150 / 341 (44.0%) | [CSV](leaderboard_data/opus-4.8.csv) |
<!-- leaderboard:end -->

Pass rates should be compared together with each run's model, agent scaffold,
source access, tool access, token budget, and stopping policy. The CSV files
preserve the reported token, cost, turn, and code-size measurements for
reproducible analysis; the source excerpts used in those evaluations are not
redistributed here.

## Benchmark release

This repository contains all 341 audited AutoformBench tasks. Task IDs are
listed in [`MANIFEST.csv`](MANIFEST.csv).

## Repository contents

| Path | Contents |
| --- | --- |
| [`workspaces/`](workspaces/) | 341 canonical Lean grading workspaces |
| [`MANIFEST.csv`](MANIFEST.csv) | Problem IDs, source groups, and graded declarations |
| [`SOURCES.csv`](SOURCES.csv) | Bibliographic metadata and source URLs |
| [`leaderboard_data/`](leaderboard_data/) | Task-level evaluation outcomes |
| [`harbor/`](harbor/) | Deterministic Harbor 0.22 adapter and verifier images |

This release contains no textbook excerpts, textbook PDFs, informal source
files, model traces, accepted submissions, gold proofs, or internal audit
records. Source material can be obtained independently through the references in
[`SOURCES.csv`](SOURCES.csv).

## Use a workspace directly

Each workspace contains a trusted challenge, a submission skeleton, and a
clean-room grader. Pick an ID from `MANIFEST.csv`, then:

```bash
cd workspaces/<problem_id>
lake exe cache get
# Replace the target `sorry` declarations in Submission.lean.
lake test
```

Auxiliary Lean code may be added under `Submission/`. A passing submission must
match the challenge statement, use only permitted axioms, pass Comparator, and
survive independent-kernel replay.

## Use with Harbor

Generate the Harbor task view and validate the release:

```bash
make check
```

`make check` runs `make harbor-tasks` first, so it regenerates `harbor/tasks/`,
replacing any previous export, and then validates the result. To validate an
existing export without regenerating it, run `python3 harbor/export.py --check`.

The generated `harbor/tasks/` directory is intentionally not tracked. See the
[Harbor guide](harbor/README.md) for image construction and runner commands.

## Citation

Please cite AutoformBench using [`CITATION.cff`](CITATION.cff). Bibliographic
details for the mathematical sources are retained in `SOURCES.csv`.

## License

AutoformBench is released under the [Creative Commons Attribution-NonCommercial
4.0 International license](LICENSE) (CC BY-NC 4.0). It is intended for
evaluation and research, not for use as training data; see [`NOTICE`](NOTICE).
Referenced and downloaded third-party projects remain subject to their own licenses; see
[`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md).
