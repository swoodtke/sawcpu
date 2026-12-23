#!/bin/sh
# Every check. Set SAWC=/path/to/sawc to have the real compiler judge too.
set -e
cd "$(dirname "$0")/.."
node tools/embed.js --check
for t in gates history language frames page; do node test/$t.test.js; done
