#!/usr/bin/env bash
set -euo pipefail
: "${BUILD_DIR:?BUILD_DIR is required}"
: "${CANDIDATE_ID:?CANDIDATE_ID is required}"
"$BUILD_DIR/$CANDIDATE_ID"
