"""draws figures/hypersum_balls.svg (no dependencies)"""
import math
from arms import signs, in_hypersum

angles = {"+": 0, "|": 120, "-": 240}      # same placement as the Plane: 1, ω, ω²
unit = 24                                    # pixels per unit


def pt(cx, cy, s, r):
    a = math.radians(angles[s])
    return cx + unit * r * math.cos(a), cy - unit * r * math.sin(a)


def panel(cx, cy, tot, title, sub):
    out = []
    ray_len = 6
    for s in signs:
        x, y = pt(cx, cy, s, ray_len)
        out.append(f'<line x1="{cx}" y1="{cy}" x2="{x:.1f}" y2="{y:.1f}" stroke="#999" stroke-width="2"/>')
        lx, ly = pt(cx, cy, s, ray_len + 0.8)
        out.append(f'<text x="{lx:.1f}" y="{ly+6:.1f}" font-size="22" text-anchor="middle" fill="#444">{s.replace("-", "−")}</text>')
    # real hypersum: thick segments
    for s in signs:
        rs = [k / 20 for k in range(0, 20 * ray_len + 1) if in_hypersum(tot, (s, k / 20) if k else (None, 0), integer=False)]
        if rs:
            x1, y1 = pt(cx, cy, s, min(rs)); x2, y2 = pt(cx, cy, s, max(rs))
            out.append(f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" stroke="#7aa7d8" stroke-width="10" stroke-linecap="round" opacity="0.6"/>')
    # integer hypersum: dots; other integer points: little ticks
    for s in signs:
        for r in range(0, ray_len + 1):
            x, y = pt(cx, cy, s, r)
            hit = in_hypersum(tot, (s, r) if r else (None, 0))
            if hit:
                out.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="5.5" fill="#1d4f91"/>')
            else:
                out.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="2.5" fill="#bbb"/>')
    out.append(f'<text x="{cx}" y="{cy+175}" font-size="17" text-anchor="middle" fill="#222">{title}</text>')
    out.append(f'<text x="{cx}" y="{cy+197}" font-size="14" text-anchor="middle" fill="#666">{sub}</text>')
    return out


body = []
body += panel(220, 195, {"+": 7, "-": 4, "|": 2}, "totals + 7, − 4, | 2", "Balance +3, radius 2: one segment")
body += panel(620, 195, {"+": 5, "-": 4, "|": 3}, "totals + 5, − 4, | 3", "Balance +1, radius 3: spills through 0")
svg = f'''<svg xmlns="http://www.w3.org/2000/svg" width="840" height="430" viewBox="0 0 840 430">
<rect width="840" height="430" fill="white"/>
{chr(10).join(body)}
<text x="420" y="420" font-size="15" text-anchor="middle" fill="#444">blue band = hypersum over the reals,  dark dots = over the integers</text>
</svg>'''
open("../figures/hypersum_balls.svg", "w").write(svg)
print("wrote figures/hypersum_balls.svg")
