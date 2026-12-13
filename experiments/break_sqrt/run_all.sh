#!/usr/bin/env bash
# Run every candidate independently. A failed compile or execution is recorded,
# and the loop always moves to the next candidate.
set -uo pipefail

LAB_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
CANDIDATES_DIR="$LAB_ROOT/candidates"
RUN_TAG="${GITHUB_RUN_ID:-manual-$(date -u +%Y%m%dT%H%M%SZ)}"
ARTIFACTS_DIR="${ARTIFACTS_DIR:-$LAB_ROOT/artifacts/$RUN_TAG}"
BUILD_ROOT="$ARTIFACTS_DIR/build"
LOG_ROOT="$ARTIFACTS_DIR/logs"
SUMMARY_TSV="$ARTIFACTS_DIR/summary.tsv"
SUMMARY_MD="$ARTIFACTS_DIR/summary.md"

mkdir -p "$BUILD_ROOT" "$LOG_ROOT"
printf 'candidate\tstatus\tresult\treason\n' > "$SUMMARY_TSV"

candidate_count=0
for candidate_dir in "$CANDIDATES_DIR"/*; do
    [[ -d "$candidate_dir" ]] || continue
    candidate_count=$((candidate_count + 1))
    candidate_id="$(basename "$candidate_dir")"
    build_dir="$BUILD_ROOT/$candidate_id"
    build_log="$LOG_ROOT/$candidate_id.build.log"
    run_log="$LOG_ROOT/$candidate_id.run.log"

    echo "============================================================"
    echo "CANDIDATE_BEGIN=$candidate_id"

    export LAB_ROOT CANDIDATE_ID="$candidate_id" BUILD_DIR="$build_dir"
    if ! (cd "$candidate_dir" && bash ./build.sh) >"$build_log" 2>&1; then
        status="BUILD_FAILED"
        reason="Build command failed; see logs/$candidate_id.build.log"
        printf '%s\t%s\t%s\t%s\n' "$candidate_id" "$status" "NONE" "$reason" >> "$SUMMARY_TSV"
        echo "CANDIDATE_STATUS=$status"
        tail -n 30 "$build_log" || true
        continue
    fi

    if ! (cd "$candidate_dir" && bash ./run.sh) >"$run_log" 2>&1; then
        status="RUNTIME_FAILED"
        result="NONE"
        reason="Candidate process exited nonzero; see logs/$candidate_id.run.log"
        printf '%s\t%s\t%s\t%s\n' "$candidate_id" "$status" "$result" "$reason" >> "$SUMMARY_TSV"
        echo "CANDIDATE_STATUS=$status"
        tail -n 30 "$run_log" || true
        continue
    fi

    result="$(grep '^CANDIDATE_RESULT=' "$run_log" | tail -n 1 | cut -d= -f2- || true)"
    reason="$(grep '^CANDIDATE_REASON=' "$run_log" | tail -n 1 | cut -d= -f2- || true)"
    if [[ -z "$result" ]]; then
        status="INVALID_REPORT"
        result="NONE"
        reason="Program returned zero but did not emit CANDIDATE_RESULT=..."
    else
        case "$result" in
            TOY_SCREEN_PASS|CONTROL_PASS) status="SCREEN_PASSED" ;;
            TOY_SCREEN_FAIL|CONTROL_FAIL) status="SCREEN_REJECTED" ;;
            INCONCLUSIVE) status="INCONCLUSIVE" ;;
            *) status="UNCLASSIFIED_RESULT" ;;
        esac
    fi

    printf '%s\t%s\t%s\t%s\n' "$candidate_id" "$status" "$result" "${reason//$'\t'/ }" >> "$SUMMARY_TSV"
    echo "CANDIDATE_STATUS=$status"
    cat "$run_log"
done

if [[ "$candidate_count" -eq 0 ]]; then
    echo "FATAL: no candidate directories found" >&2
    exit 2
fi

{
    echo "# Break-sqrt candidate run"
    echo
    echo "Run: $RUN_TAG"
    echo
    echo "A failed candidate never aborts the loop. Build/runtime failures and mathematical toy-screen rejections are separate statuses."
    echo
    echo "| Candidate | Status | Result | Reason |"
    echo "|---|---|---|---|"
    while IFS=$'\t' read -r candidate status result reason; do
        [[ "$candidate" == "candidate" ]] && continue
        printf '| %s | %s | %s | %s |\n' "$candidate" "$status" "$result" "$reason"
    done < "$SUMMARY_TSV"
    echo
    echo "## Interpretation"
    echo "SCREEN_PASSED means only that a declared finite toy gate passed. It does not establish a sub-square-root algorithm."
    echo "SCREEN_REJECTED means the declared toy gate failed; it is not a proof that the general mathematical idea is impossible."
    echo "BUILD_FAILED and RUNTIME_FAILED identify implementation failures, not mathematical counterexamples."
} > "$SUMMARY_MD"

echo "============================================================"
echo "ALL_CANDIDATES_FINISHED=$candidate_count"
echo "SUMMARY_TSV=$SUMMARY_TSV"
echo "SUMMARY_MD=$SUMMARY_MD"
cat "$SUMMARY_MD"

# Candidate failures are data, not a reason to cancel the other candidates or the workflow.
exit 0
