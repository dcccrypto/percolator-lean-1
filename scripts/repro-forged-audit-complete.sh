#!/usr/bin/env bash
# Repro: #audit_check + hygiene accept an audit_complete the kernel never checked.
set -uo pipefail
lake build Percolator.ForgeDemo.Check 2>&1 | grep -E "FORGE|AUDIT_SURFACE|Hygiene & Axiom Audit|error|Build completed"
echo "build rc=${PIPESTATUS[0]} (0 = checker + hygiene accepted; boom : False depends on [propext] only)"
lake env leanchecker Percolator.ForgeDemo.Proofs.Pay; echo "leanchecker rc=$? (1 = kernel replay rejects it)"
