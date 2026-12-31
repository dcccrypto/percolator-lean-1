#!/usr/bin/env bash
# svm/: lean-svm at main 92f60822 and merges of branches into it.
set -euo pipefail
git clone -q https://github.com/aeyakovenko/lean-svm.git svm
cd svm
git checkout -q --detach 92f60822
git fetch -q https://github.com/dcccrypto/lean-svm.git '+refs/heads/r1231/*:refs/remotes/fork/r1231/*'
export GIT_AUTHOR_NAME=ci GIT_AUTHOR_EMAIL=ci@invalid GIT_COMMITTER_NAME=ci GIT_COMMITTER_EMAIL=ci@invalid
export GIT_AUTHOR_DATE=2026-12-31T16:00:00Z GIT_COMMITTER_DATE=2026-12-31T16:00:00Z
merge() { git merge -q --no-ff -m "Merge r1231/$1" "fork/r1231/$1"; }
for n in 272-colouring-allocator 273-stray-loads 280-lddw-second-slot 282-hot-helpers 283-flag-join 289-kernel-replay-once; do
  git checkout -q --detach 92f60822; merge "$n"; git branch -f "m/$n" HEAD
  echo "m/$n = $(git rev-parse --short=8 "fork/r1231/$n") + 92f60822"
done
git checkout -q --detach 92f60822
merge 272-colouring-allocator; merge 280-lddw-second-slot; merge 282-hot-helpers; git branch -f m/combined HEAD
git checkout -q --detach 92f60822
