#!/usr/bin/env python3
"""Writes tammes-29-points.svg: a best configuration of 29 points, rotating, with its free point.

    python3 make_svg.py

The picture is an animated SVG without scripts. The coordinates are those of the table `X₀` of `Showcase29.lean`,
which agree with the exact ones up to 10^-11. Around every point the picture shows the cap whose radius is half
the least angular distance. The interiors of the caps are disjoint, and two caps touch exactly when their centres
are one of the pairs in the list `contacts` of `Showcase29.lean`; an arc of a great circle joins these pairs.
The rotation is stored in steps of 6 degrees, between which the browser interpolates. The program uses the
standard library of Python only.
"""
import itertools
import math
import os

# ---- the configuration ----------------------------------------------------------------------------
# the coordinates of the points, in units of 10^-12
TABLE = [
    (-590539174330, -429091672648, -683479202351),
    (843212174410, -1860894623, -537577683687),
    (531895076993, -752647810450, -388083625647),
    (707963057639, -296967404027, 640779735918),
    (-387483624964, -224034705408, 894239839840),
    (-917853701092, 342815951300, 200054509884),
    (-112038430983, -853413465358, -509050927834),
    (949486591762, 311647990431, 36752443776),
    (-963020845740, -191976868566, -189038971129),
    (932458369847, -360859425916, 17374211657),
    (603191018083, 709074833847, -365203334744),
    (226251469303, 13470202969, 973975783205),
    (-208400870842, 628525964316, -749349177095),
    (136289684368, -613362532959, 777953420904),
    (-725940432441, 219066247843, -651935938267),
    (-635882480905, -763483817333, -112897879291),
    (-629325421459, 736273142752, -248699363023),
    (515116260717, -812862618739, 271863202734),
    (83980836479, 628916631471, 772923728296),
    (375455715772, 336178060714, -863722939946),
    (443746000124, 857326019146, 260924480009),
    (677193729028, 365215633049, 638769281307),
    (-538317787083, 402835730932, 740227893283),
    (-811030870163, -408448067078, 418806762295),
    (11142399976, 973667060312, -227702223499),
    (-133007972344, -951993218649, 275713240412),
    (-337714212628, 882068963517, 328486611888),
    (370247782701, -326676024414, -869597236931),
    (-190981619753, 7872339490, -981562044492),
]
COS = 0.78028141594872                 # the largest inner product of two points
DEGREES = "38.7136511938"                       # the least angular distance, the digits that the theorem determines
N = 29
# the pairs at the least distance
CONTACTS = [
    (0, 6), (0, 8), (0, 14), (0, 15), (0, 28), (1, 7), (1, 19), (1, 27), (2, 6), (2, 17), (2, 27), (3, 11),
    (3, 17), (3, 21), (4, 11), (4, 13), (4, 22), (4, 23), (5, 8), (5, 16), (5, 22), (6, 15), (7, 10), (7,
    21), (8, 14), (8, 15), (8, 23), (10, 19), (10, 20), (10, 24), (11, 13), (11, 18), (11, 21), (12, 16),
    (12, 19), (12, 24), (12, 28), (13, 17), (13, 25), (14, 16), (14, 28), (15, 23), (15, 25), (16, 26), (17,
    25), (18, 21), (18, 22), (18, 26), (19, 27), (20, 21), (20, 24), (22, 26), (24, 26), (27, 28)
]
FREE = [9]                               # the points without a contact, which can be moved

X = [tuple(x / 1e12 for x in row) for row in TABLE]


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def unit(a):
    n = math.sqrt(dot(a, a))
    return (a[0] / n, a[1] / n, a[2] / n)


# the pairs of the list have the inner product COS, all other pairs have a smaller one
assert all(abs(dot(p, p) - 1) < 1e-11 for p in X)
for i, j in itertools.combinations(range(N), 2):
    assert abs(dot(X[i], X[j]) - COS) < 1e-10 if (i, j) in CONTACTS else dot(X[i], X[j]) < COS - 1e-6
DEGREE = [sum(i in e for e in CONTACTS) for i in range(N)]
assert FREE == [i for i in range(N) if DEGREE[i] == 0]

# ---- the picture ----------------------------------------------------------------------------------
W, HEIGHT = 840, 440
CX, CY, RAD = 228, 212, 168              # the centre and the radius of the sphere in the picture
ELEV = math.radians(19)                 # the elevation of the direction from which one sees the sphere
START = math.radians(131)               # the rotation of the first picture
AXIS = (0.0, 0.0, 1.0)
STEPS = 60                               # stored positions of a full turn: every 6 degrees
DUR = "48s"                              # the time of a full turn
BALL = 5.6                               # the radius of a point in the picture

PAGE, INK, INK2, MUTED = "#f9f9f7", "#0b0b0b", "#52514e", "#6f6e69"
BLUE, GREEN, VIOLET, ORANGE = "#2a78d6", "#149a6b", "#7a5bc9", "#d6842d"
TINT, RIM, ARC = "#8794a8", "#5b6b84", "#33415c"
COLOR = {3: GREEN, 4: BLUE, 5: VIOLET, 0: ORANGE}
GRAD = {GREEN: "g", BLUE: "b", VIOLET: "v", ORANGE: "o"}

AXIS = unit(AXIS)                        # this direction is vertical in the picture
E1 = unit(cross(AXIS, (0.0, 0.0, 1.0) if abs(AXIS[2]) < 0.9 else (1.0, 0.0, 0.0)))
E2 = cross(AXIS, E1)


def place(p, j):
    """The point `p` in picture number `j`: right, up, and towards the viewer."""
    t = START + 2 * math.pi * j / STEPS
    x, y, z = dot(p, E1), dot(p, E2), dot(p, AXIS)
    x, y = math.cos(t) * x - math.sin(t) * y, math.sin(t) * x + math.cos(t) * y
    return y, math.cos(ELEV) * z - math.sin(ELEV) * x, math.cos(ELEV) * x + math.sin(ELEV) * z


def num(x, digits=1):
    s = f"{x:.{digits}f}"
    if "." in s:
        s = s.rstrip("0").rstrip(".")
    return "0" if s in ("-0", "") else s


def smooth(x, lo, hi):
    t = min(1.0, max(0.0, (x - lo) / (hi - lo)))
    return t * t * (3 - 2 * t)


def element(tag, static, animated, inner=""):
    """An element whose attributes `animated` run through the given values."""
    attrs, anims = "", inner
    for attr, values in animated:
        attrs += f' {attr}="{values[0]}"'
        if any(v != values[0] for v in values):
            anims += f'<animate attributeName="{attr}" dur="{DUR}" repeatCount="indefinite" values="{";".join(values)}"/>'
    return f"<{tag}{static}{attrs}>{anims}</{tag}>" if anims else f"<{tag}{static}{attrs}/>"


def cap(p, static, strong, faint):
    """The cap around `p` with half the least distance as radius: an ellipse in the picture."""
    rho = math.acos(COS) / 2
    pos = [place(p, j) for j in range(STEPS + 1)]
    cx, cy = [num(CX + RAD * math.cos(rho) * q[0]) for q in pos], [num(CY - RAD * math.cos(rho) * q[1]) for q in pos]
    ry = [num(max(0.4, RAD * math.sin(rho) * abs(q[2]))) for q in pos]
    turn, last = [], 0.0                 # the direction of the short axis, without jumps
    for q in pos:
        a = math.degrees(math.atan2(-q[1], q[0])) + 90
        a += 180 * round((last - a) / 180)
        last = a
        turn.append(a)
    rot = [f"{num(a)} {x} {y}" for a, x, y in zip(turn, cx, cy)]
    op = [num(faint + (strong - faint) * smooth(q[2], -0.12, 0.12), 2) for q in pos]
    inner = (f'<animateTransform attributeName="transform" type="rotate" dur="{DUR}" repeatCount="indefinite" '
             f'values="{";".join(rot)}"/>')
    return element("ellipse", f'{static} rx="{num(RAD * math.sin(rho))}" transform="rotate({rot[0]})"',
                   [("cx", cx), ("cy", cy), ("ry", ry), ("opacity", op)], inner)


def arc(p, q, static=""):
    """The arc of a great circle from `p` to `q`, in two halves, each drawn as a parabola."""
    m, out = unit(tuple(a + b for a, b in zip(p, q))), []
    for end in (p, q):
        mid = unit(tuple(a + b for a, b in zip(end, m)))
        ds, ops = [], []
        for j in range(STEPS + 1):
            (a, b, _), (c, d, h), (e, f, _) = place(end, j), place(mid, j), place(m, j)
            u, v = 2 * c - (a + e) / 2, 2 * d - (b + f) / 2
            ds.append("M{} {}Q{} {} {} {}".format(*(num(CX + RAD * t if k % 2 == 0 else CY - RAD * t)
                                                   for k, t in enumerate((a, b, u, v, e, f)))))
            ops.append(num(0.15 + 0.77 * smooth(h, -0.08, 0.08), 2))
        out.append(element("path", static, [("d", ds), ("stroke-opacity", ops)]))
    return "".join(out)


def ball(p, color, near, static=""):
    """A point: its pale copy on the far side of the sphere, or its copy on the near side."""
    pos = [place(p, j) for j in range(STEPS + 1)]
    op = [smooth(q[2], -0.05, 0.05) for q in pos]
    op = [num(v, 2) for v in op] if near else ["1" if v < 0.98 else "0" for v in op]
    if all(v == "0" for v in op):
        return ""
    return element("circle", f' r="{BALL}" fill="url(#{GRAD[color]}{"" if near else "f"})"{static}',
                   [("cx", [num(CX + RAD * q[0]) for q in pos]), ("cy", [num(CY - RAD * q[1]) for q in pos]), ("opacity", op)])


def mix(color, other, t):
    a, b = ([int(c[i:i + 2], 16) for i in (1, 3, 5)] for c in (color, other))
    return "#" + "".join(f"{round(x + (y - x) * t):02x}" for x, y in zip(a, b))


def gradient(name, color, haze=0.0):
    stops = [(0, mix(color, "#ffffff", 0.62)), (.45, color), (1, mix(color, "#000000", 0.38))]
    return (f'<radialGradient id="{name}" cx=".34" cy=".3" r=".8">'
            + "".join(f'<stop offset="{num(o, 2)}" stop-color="{mix(c, "#e7e8ea", haze)}"/>' for o, c in stops)
            + "</radialGradient>")


TX = 506                                 # the left edge of the text


def legend(y, color, text):
    return (f'<circle cx="{TX + 6}" cy="{y - 5}" r="5.5" fill="url(#{GRAD[color]})"/>'
            f'<text x="{TX + 23}" y="{y}">{text}</text>')


def words(k, one, many):
    names = ("no", "One", "Two", "Three", "Four", "Five", "Six", "Seven", "Eight", "Nine", "Ten",
             "Eleven", "Twelve", "Thirteen", "Fourteen", "Fifteen", "Sixteen", "Seventeen", "Eighteen")
    return f"{names[k]} {one if k == 1 else many}"


def svg():
    font = "Inter,system-ui,-apple-system,'Segoe UI',Helvetica,Arial,sans-serif"
    used = sorted({COLOR[d] for d in DEGREE}, key=list(COLOR.values()).index)
    rows = [(COLOR[d], words(DEGREE.count(d), "point", "points") + f" with {('', '', '', 'three', 'four', 'five')[d]} contacts")
            for d in (5, 4, 3) if d in DEGREE]
    if FREE:
        rows.append((ORANGE, words(len(FREE), "free point", "free points") + " without contact"))
    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {HEIGHT}" width="{W}" height="{HEIGHT}" '
        f'font-family="{font}" role="img" aria-labelledby="t d">',
        '<title id="t">A best configuration of 29 points on the sphere: 29 caps of the same size, 54 pairs in contact</title>',
        '<desc id="d">29 points on the unit sphere, rotating. A cap of the same radius surrounds every point, and the caps have disjoint interiors. 54 pairs of caps touch; arcs join the centres of these caps. The least angular distance of two points is 38.7136511938 degrees.</desc>',
        "<defs>", *(gradient(GRAD[c], c) + gradient(GRAD[c] + "f", c, 0.52) for c in used),
        f'<radialGradient id="glass"><stop offset="0" stop-color="{TINT}" stop-opacity=".02"/>'
        f'<stop offset=".7" stop-color="{TINT}" stop-opacity=".05"/>'
        f'<stop offset=".92" stop-color="{RIM}" stop-opacity=".12"/>'
        f'<stop offset="1" stop-color="{RIM}" stop-opacity=".30"/></radialGradient>',
        '<radialGradient id="shadow"><stop offset="0" stop-color="#141a2a" stop-opacity=".19"/>'
        '<stop offset=".6" stop-color="#141a2a" stop-opacity=".06"/>'
        '<stop offset="1" stop-color="#141a2a" stop-opacity="0"/></radialGradient>',
        "</defs>",
        f'<rect x=".5" y=".5" width="{W - 1}" height="{HEIGHT - 1}" rx="14" fill="{PAGE}" stroke="{INK}" '
        'stroke-opacity=".1"/>',
        f'<ellipse cx="{CX}" cy="{CY + RAD + 22}" rx="{round(RAD * 0.8)}" ry="13" fill="url(#shadow)"/>',
        f'<circle cx="{CX}" cy="{CY}" r="{RAD}" fill="url(#glass)" stroke="{RIM}" stroke-opacity=".28"/>',
        "<g>", *(ball(X[i], COLOR[DEGREE[i]], False) for i in range(N)), "</g>",
        '<g fill-opacity=".17" stroke-opacity=".45" stroke-width="1">',
        *(cap(X[i], f' fill="{COLOR[DEGREE[i]]}" stroke="{COLOR[DEGREE[i]]}"', 1, 0.22) for i in range(N)), "</g>",
        f'<g fill="none" stroke="{ARC}" stroke-width="1.7" stroke-linecap="round">',
        *(arc(X[i], X[j]) for i, j in CONTACTS), "</g>",
        "<g>", *(ball(X[i], COLOR[DEGREE[i]], True) for i in range(N)), "</g>",
        # the text
        f'<text x="{TX}" y="90" font-size="13" fill="{MUTED}">Tammes problem for {N} points</text>',
        f'<text font-size="23" font-weight="600" fill="{INK}" letter-spacing="-.35">'
        f'<tspan x="{TX}" y="122">{N} equal caps,</tspan><tspan x="{TX}" y="150">{len(CONTACTS)} pairs in contact</tspan></text>',
        f'<g font-size="14" fill="{INK2}">',
        *(legend(192 + 26 * k, c, t) for k, (c, t) in enumerate(rows)),
        "</g>",
        f'<line x1="{TX}" y1="296" x2="{W - 44}" y2="296" stroke="{INK}" stroke-opacity=".1"/>',
        f'<text x="{TX}" y="325" font-size="12" fill="{MUTED}">Least angular distance, the largest possible</text>',
        f'<text x="{TX}" y="359" font-size="27" font-weight="600" fill="{INK}" letter-spacing="-.5">{DEGREES}…°</text>',
        "</svg>",
    ]
    return "\n".join(p for p in parts if p) + "\n"


if __name__ == "__main__":
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "tammes-29-points.svg")
    text = svg()
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)
    print(path, len(text.encode()), "bytes")
