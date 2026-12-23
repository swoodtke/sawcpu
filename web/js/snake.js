// Generated from saw/snake.saw by tools/embed.js.
self.SnakeSource = "// Snake on a 16 x 16 screen. The edges wrap, so only your\n\
// own tail can end a game. There is one apple, and it is\n\
// NoCopy: eating it is a `move`.\n\
\n\
static SIZE: Int = 16\n\
static CELLS: Int = SIZE * SIZE\n\
static START: Int = 119     // near the middle\n\
static PACE: Int = 8        // frames between steps\n\
\n\
// Two pieces of hardware, seen as memory.\n\
@export(\"screen\")\n\
unsafe static var SCREEN: [Int; CELLS] = [0; CELLS]\n\
@export(\"keys\")\n\
unsafe static var KEYS: Int = 0\n\
\n\
extern \"C\" {\n\
    func wait_frame() safe\n\
}\n\
\n\
enum Color: UInt8 {\n\
    case Night = 0, case Tail = 1,\n\
    case Head = 2, case Apple = 3\n\
}\n\
enum Heading { case Up, case Right, case Down, case Left }\n\
\n\
extension Heading {\n\
    func opposite(&self) -> Heading {\n\
        match self {\n\
            case Up -> Heading.Down,\n\
            case Right -> Heading.Left,\n\
            case Down -> Heading.Up,\n\
            case Left -> Heading.Right\n\
        }\n\
    }\n\
}\n\
\n\
func paint(cell: Int, color: Color) unsafe {\n\
    SCREEN[cell] = color as Int\n\
}\n\
\n\
func color_at(cell: Int) unsafe -> Int {\n\
    SCREEN[cell]\n\
}\n\
\n\
// The arrow key that is down, if there is one.\n\
func pressed() unsafe -> Heading? {\n\
    match KEYS {\n\
        case 1 -> Heading.Up,\n\
        case 2 -> Heading.Right,\n\
        case 3 -> Heading.Down,\n\
        case 4 -> Heading.Left,\n\
        case _ -> None\n\
    }\n\
}\n\
\n\
// A 15-bit shift register: it visits every state but zero,\n\
// in a scrambled order.\n\
struct Dice { state: Int }\n\
\n\
extension Dice {\n\
    func roll(&var self) -> Int {\n\
        for _ in 0..8 {\n\
            let bit = (self.state ^ (self.state >> 1)) & 1\n\
            self.state = (self.state >> 1) | (bit << 14)\n\
        }\n\
        self.state\n\
    }\n\
}\n\
\n\
struct Apple { cell: Int }\n\
\n\
extension Apple: NoCopy {\n\
    func deinit(&var self) {\n\
        // An apple's last act is to go dark.\n\
        paint(self.cell, Color.Night)\n\
    }\n\
}\n\
\n\
extension Apple {\n\
    static func grow(dice: &var Dice) -> Apple {\n\
        var cell = dice.roll() & (CELLS - 1)\n\
        while color_at(cell) != 0 {\n\
            cell = dice.roll() & (CELLS - 1)\n\
        }\n\
        paint(cell, Color.Apple)\n\
        Apple(cell: cell)\n\
    }\n\
}\n\
\n\
// What the next step runs into. Food carries the apple itself,\n\
// so a `Meets` can only be moved, like the apple.\n\
enum Meets {\n\
    case Nothing,\n\
    case Food(apple: Apple),\n\
    case Tail\n\
}\n\
extension Meets: NoCopy {}\n\
\n\
struct Snake {\n\
    body: [Int; CELLS]  // a ring of cells, tail to head\n\
    head: Int           // where in `body` the head is\n\
    length: Int\n\
    owed: Int           // cells still to grow\n\
    heading: Heading\n\
}\n\
\n\
extension Snake {\n\
    init() -> Snake {\n\
        Snake(body: [START; CELLS], head: 0, length: 1, owed: 3, heading: Heading.Right)\n\
    }\n\
\n\
    func steer(&var self, turn: Heading) {\n\
        if turn != self.heading.opposite() {\n\
            self.heading = turn\n\
        }\n\
    }\n\
\n\
    // The cell in front of the head.\n\
    func ahead(&self) -> Int {\n\
        let cell = self.body[self.head]\n\
        let row = cell & 240\n\
        let column = cell & 15\n\
        match self.heading {\n\
            case Up -> ((row - SIZE) & 240) | column,\n\
            case Right -> row | ((column + 1) & 15),\n\
            case Down -> ((row + SIZE) & 240) | column,\n\
            case Left -> row | ((column - 1) & 15)\n\
        }\n\
    }\n\
\n\
    // Looks at a cell, and takes the apple if that is there.\n\
    func meet(&self, cell: Int, apple: &var Apple?) -> Meets {\n\
        match color_at(cell) {\n\
            case 1 -> Meets.Tail,\n\
            case 3 -> Meets.Food(apple: apple.take()!),\n\
            case _ -> Meets.Nothing\n\
        }\n\
    }\n\
\n\
    func advance(&var self, next: Int) {\n\
        paint(self.body[self.head], Color.Tail)\n\
        if self.owed > 0 {\n\
            self.owed -= 1\n\
            self.length += 1\n\
        } else {\n\
            let tail = (self.head - self.length + 1) & (CELLS - 1)\n\
            paint(self.body[tail], Color.Night)\n\
        }\n\
        self.head = (self.head + 1) & (CELLS - 1)\n\
        self.body[self.head] = next\n\
        paint(next, Color.Head)\n\
    }\n\
\n\
    func eat(&var self, apple: Apple) {\n\
        self.owed += 2\n\
    }   // the apple was moved in, so it ends here\n\
}\n\
\n\
func play(dice: &var Dice) {\n\
    for cell in 0..CELLS {\n\
        paint(cell, Color.Night)\n\
    }\n\
    var snake = Snake()\n\
    paint(START, Color.Head)\n\
    var apple: Apple? = Apple.grow(&var dice)\n\
    while {\n\
        for _ in 0..PACE {\n\
            wait_frame()\n\
            if let turn = pressed() {\n\
                snake.steer(turn)\n\
            }\n\
        }\n\
        let next = snake.ahead()\n\
        match snake.meet(next, &var apple) {\n\
            case Food(found) -> snake.eat(move found),\n\
            case Tail -> return,\n\
            case Nothing -> {}\n\
        }\n\
        snake.advance(next)\n\
        if apple.is_none() { apple = Apple.grow(&var dice) }\n\
    }\n\
}\n\
\n\
func main() {\n\
    var dice = Dice(state: 77)\n\
    while {\n\
        play(&var dice)\n\
    }\n\
}\n\
";
