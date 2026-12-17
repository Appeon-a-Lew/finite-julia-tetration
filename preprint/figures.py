"""Vector artwork for the paper. Labels are typeset with the manuscript in LaTeX.
Run with Python 3 and ReportLab in the preprint directory. No input data.
"""
from math import cos, sin, pi
from pathlib import Path

import reportlab
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas

DIR = Path(__file__).resolve().parent
INK = "#1B3040"
LIGHT = "#91A1AA"
SEA, MIST = "#08646A", "#E1F2F1"
RUST, SAND = "#A04322", "#F9EAE0"

# Select a lazy font so a text-free vector plate has no font references.
# ReportLab otherwise inserts a default Helvetica resource in the preamble.
pdfmetrics.registerFont(TTFont("Vera", str(Path(reportlab.__file__).parent / "fonts" / "Vera.ttf")))


def page(name, height):
    c = Canvas(str(DIR / (name + ".pdf")), pagesize=(430, height),
               pageCompression=1, invariant=1, initialFontName="Vera")
    c.setTitle(name.replace("-", " ").title())
    c.setLineCap(1)
    c.setLineJoin(1)
    return c


def line(c, x1, y1, x2, y2, color=INK, weight=0.7):
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(weight)
    c.line(x1, y1, x2, y2)


def point(c, x, y, color=INK, r=1.65):
    c.setFillColor(HexColor(color))
    c.circle(x, y, r, stroke=0, fill=1)


def arrow(c, x1, y1, x2, y2, color=INK):
    line(c, x1, y1, x2, y2, color, .85)
    dx, dy = x2-x1, y2-y1
    length = (dx*dx + dy*dy)**.5
    dx, dy = dx/length, dy/length
    for t in [-1, 1]:
        line(c, x2, y2, x2-4.3*dx+t*1.9*dy, y2-4.3*dy-t*1.9*dx, color, .85)


def charts():
    c = page("welding", 158)
    x, y, r = 70, 79, 55
    box = (x-r, y-r, x+r, y+r)
    c.setFillColor(HexColor("#F3F5F7"))
    c.circle(x, y, r, fill=1, stroke=0)
    c.setFillColor(HexColor(MIST))
    c.wedge(*box, 0, 180, stroke=0, fill=1)
    line(c, 6,y,134,y,LIGHT,.55)
    angle = 80
    for a, da, color in [(angle, 360-2*angle, SEA), (-angle, 2*angle, RUST)]:
        c.setStrokeColor(HexColor(color))
        c.setLineWidth(1.65)
        c.arc(*box, a, da)
    for a in [angle, -angle]:
        point(c, x+r*cos(a*pi/180), y+r*sin(a*pi/180), r=2.25)
    for t in [-1,0,1]:
        point(c, x+t*r, y)
    arrow(c, 151, 79, 199, 79)
    for h, color in [(79,MIST),(31,SAND)]:
        c.setFillColor(HexColor(color))
        c.rect(220,h,175,48,fill=1,stroke=0)
    for h, color in [(31,RUST),(79,SEA),(127,RUST)]:
        line(c,220,h,395,h,color,1.22)
        arrow(c,222,h,215,h,color)
    line(c,395,31,395,127,INK,.9)
    for h in [31,79,127]:
        point(c,395,h)
    c.showPage()
    c.save()


def bands():
    c = page("tip-bands", 108)
    x = [23, 129, 235, 291, 341, 397]
    for a in x:
        c.setDash(1.1,2.15)
        line(c,a,20,a,91,LIGHT,.45)
        c.setDash()
        line(c,a,18,a,22,INK,.65)
    arrow(c,10,20,417,20)
    for left,right,h,color,fill in [(23,129,43,RUST,SAND), (235,341,43,SEA,MIST),
                                   (291,397,78,RUST,SAND)]:
        c.setFillColor(HexColor(fill))
        c.rect(left,h-9,right-left,18,fill=1,stroke=0)
        line(c,left,h-9,right,h-9,color,1.35)
        for a in [left,right]:
            point(c,a,h-9,color,1.65)
    arrow(c, 77,58, 288,78, RUST)
    c.showPage()
    c.save()


if __name__ == "__main__":
    charts()
    bands()
