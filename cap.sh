#!/usr/bin/env bash
# run a command with a memory limit: too much memory then ends the command and not the runner
exec sudo systemd-run --scope -q --uid="$(id -u)" --gid="$(id -g)" -p MemoryMax=14G -p MemorySwapMax=13G env PATH="$PATH" HOME="$HOME" LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}" SHARD="${SHARD:-}" SHARDS="${SHARDS:-}" MIN_GB="${MIN_GB:-}" PARALLEL="${PARALLEL:-}" "$@"
