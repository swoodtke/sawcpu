#!/bin/sh
# Records what the real compiler's Snake draws, for frames.test.js to match.
#   SAWC=/path/to/sawc test/record.sh
set -eu
cd "$(dirname "$0")/.."
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
cc -mmacosx-version-min=11.0 -c host/shim.c -o "$T/shim.o" 2>/dev/null || cc -c host/shim.c -o "$T/shim.o"
"${SAWC:-sawc}" build saw/snake.saw --link-object "$T/shim.o" -o "$T/snake"
mkdir -p test/golden
for run in 1 2 3 4; do
  if [ $run = 4 ]; then n=20000; else n=6000; fi
  node test/keys.js $run $n > "test/golden/snake$run.keys"
  XC_KEYS="test/golden/snake$run.keys" "$T/snake" > "$T/frames"
  # Only the frames that differ from the one before, with their numbers.
  awk 'NR==1 || ($0 "x")!=last {print NR-1, $0} {last=$0 "x"}' "$T/frames" > "test/golden/snake$run.frames"
  echo "run $run: $(wc -l < "$T/frames") frames, $(wc -l < "test/golden/snake$run.frames") distinct"
done
