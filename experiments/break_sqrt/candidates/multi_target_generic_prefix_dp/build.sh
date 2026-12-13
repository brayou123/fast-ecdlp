#!/usr/bin/env bash
set -euo pipefail
: "${LAB_ROOT:?LAB_ROOT is required}"
: "${BUILD_DIR:?BUILD_DIR is required}"
: "${CANDIDATE_ID:?CANDIDATE_ID is required}"
CXX="${CXX:-g++}"
mkdir -p "$BUILD_DIR"
"$CXX" -std=c++20 -O3 -Wall -Wextra -Wpedantic \
  -I "$LAB_ROOT/common" \
  "$PWD/main.cpp" \
  -o "$BUILD_DIR/$CANDIDATE_ID"
printf 'BUILD_OK=%s\n' "$CANDIDATE_ID"
