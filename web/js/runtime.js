// This CPU has no multiplier and no divider, so `*`, `/` and `%` call these.
// They work on negative numbers because -32768 has no positive twin.
(function (root) {
  const source = `// Multiply and divide, for a CPU that can only add and shift.

func __mul(x: Int, y: Int) -> Int {
    let negative = (x < 0) != (y < 0)
    var a = if x > 0 { 0 - x } else { x }
    var b = if y > 0 { 0 - y } else { y }
    var sum = 0
    while b != 0 {
        if (b & 1) != 0 { sum = sum + a }
        b = (b &+ 1) >> 1
        if b != 0 { a = a + a }
    }
    if negative { sum } else { 0 - sum }
}

func __div(x: Int, y: Int) -> Int {
    if y == 0 { panic("division by zero") }
    let a = if x > 0 { 0 - x } else { x }
    let b = if y > 0 { 0 - y } else { y }
    let q = __long(a, b, false)
    if (x < 0) != (y < 0) { q } else { 0 - q }
}

func __rem(x: Int, y: Int) -> Int {
    if y == 0 { panic("division by zero") }
    let a = if x > 0 { 0 - x } else { x }
    let b = if y > 0 { 0 - y } else { y }
    let r = __long(a, b, true)
    if x < 0 { r } else { 0 - r }
}

func __long(a: Int, b: Int, remainder: Bool) -> Int {
    var step = b
    var weight = -1
    while step >= -16384 && step &+ step >= a {
        step = step &+ step
        weight = weight &+ weight
    }
    var rest = a
    var quotient = 0
    while weight != 0 {
        if rest <= step {
            rest = rest &- step
            quotient = quotient &+ weight
        }
        step = step >> 1
        weight = (weight &+ 1) >> 1
    }
    if remainder { rest } else { quotient }
}
`;
  if (typeof module !== 'undefined') module.exports = source; else root.RuntimeSource = source;
})(typeof self !== 'undefined' ? self : this);
