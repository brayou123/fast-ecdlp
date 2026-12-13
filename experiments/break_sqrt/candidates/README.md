# Candidate directory contract

Each child directory must provide `build.sh` and `run.sh`. The parent runner exports:

- `LAB_ROOT`: absolute path to `experiments/break_sqrt`.
- `CANDIDATE_ID`: directory name.
- `BUILD_DIR`: private output directory for that candidate.

The candidate executable reports its result using the `CANDIDATE_RESULT` and `CANDIDATE_REASON` lines described in the parent README. The runner does not use a candidate's nonzero exit code to decide whether another candidate should run; it records the failure and continues.
