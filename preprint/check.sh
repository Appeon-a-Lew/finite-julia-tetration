#!/bin/sh
# Run from the repository root. The default library includes both paper modules.
set -eu
lake build
lake env lean lean/Audit.lean
lake env lean --run lean/Replay.lean
