#!/usr/bin/env bash
# get.sh RUN NAME: download an artifact, waiting for it up to 80 minutes
for i in $(seq 160); do gh run download $1 -R "$GITHUB_REPOSITORY" -n $2 && exit 0; sleep 30; done; exit 1
