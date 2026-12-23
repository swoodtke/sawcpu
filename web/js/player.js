// The demo player. It sees only what you see, the screen, and presses keys. It
// takes the shortest safe path to the apple, or else the roomiest way out.
(function (root) {
  const STEP = { 1: (c) => (c + 240) & 255, 2: (c) => (c & 240) | ((c + 1) & 15), 3: (c) => (c + 16) & 255, 4: (c) => (c & 240) | ((c + 15) & 15) };
  function choose(screen) {
    let head = -1; for (let i = 0; i < 256; i++) if (screen[i] === 2) head = i;
    if (head < 0) return 0;
    const first = new Int8Array(256), queue = []; first[head] = -1;
    for (const k of [1, 2, 3, 4]) { const c = STEP[k](head); if (screen[c] !== 1 && !first[c]) { first[c] = k; queue.push(c); } }
    const room = [0, 0, 0, 0, 0];
    for (let q = 0; q < queue.length; q++) {
      const c = queue[q]; if (screen[c] === 3) return first[c]; room[first[c]]++;
      for (const k of [1, 2, 3, 4]) { const d = STEP[k](c); if (screen[d] !== 1 && !first[d]) { first[d] = first[c]; queue.push(d); } }
    }
    let best = 0; for (const k of [1, 2, 3, 4]) if (room[k] > room[best]) best = k; return best;
  }
  if (typeof module !== 'undefined') module.exports = { choose }; else root.Player = { choose };
})(typeof self !== 'undefined' ? self : this);
