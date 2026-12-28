"""Render the bilinear map and the odd cyclic weights as vector figures.

Run with Python 3 and ReportLab. Coordinates are PDF points. The labels
are placed by LaTeX so every symbol uses the manuscript's math fonts.
"""
from pathlib import Path
import reportlab
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from math import sqrt

# A dynamic font avoids an unused standard-font resource on vector-only pages.
pdfmetrics.registerFont(TTFont("Vera", str(Path(reportlab.__file__).parent / "fonts/Vera.ttf")))
ROOT = Path(__file__).resolve().parent
ink, cap, line, background = "#0E4053", "#953D16", "#93B4BC", "#F1F7F8"


def draw(filename, w, h):
    pdf = Canvas(str(ROOT / (filename + ".pdf")), pagesize=(w, h),
                 pageCompression=1, invariant=1, initialFontName="Vera")
    pdf.setAuthor("Alexander J. D. Russell")
    pdf.setTitle({"side-map": "A side in bilinear coordinates",
                  "odd-weights": "Rational directions and their signed cycle"}[filename])
    pdf.setLineCap(1)
    pdf.setLineJoin(1)
    return pdf


def stroke(c, a, b, color=ink, width=1):
    c.setLineWidth(width)
    c.setStrokeColor(HexColor(color))
    c.line(*a, *b)


def polygon(c, vertices, color):
    p = c.beginPath()
    p.moveTo(*vertices[0])
    for a in vertices[1:]:
        p.lineTo(*a)
    p.close()
    c.setFillColor(HexColor(color))
    c.drawPath(p, stroke=0, fill=1)


def dot(c, pos, color=ink, radius=2.1):
    c.setFillColor(HexColor(color))
    c.circle(*pos, radius, stroke=0, fill=1)


def arrow(c, a, b, color=ink, width=.9):
    dx, dy = b[0]-a[0], b[1]-a[1]
    length = sqrt(dx*dx+dy*dy)
    dx, dy = dx/length, dy/length
    stroke(c, a, (b[0]-2*dx, b[1]-2*dy), color, width)
    polygon(c, [b, (b[0]-6*dx-2*dy, b[1]-6*dy+2*dx),
                (b[0]-6*dx+2*dy, b[1]-6*dy-2*dx)], color)


def diagram():
    pdf = draw("side-map", 420, 150)
    p, q = .32, .19
    def square(s,t):
        return (81+48*s, 74+48*t)
    def side(s,t):
        return (297+51*s*(1+p*t)+12*t*(1+q*s), 72+41*t*(1+q*s))
    for f in (square,side):
        corners = [f(-1,-1),f(1,-1),f(1,1),f(-1,1)]
        polygon(pdf,corners,background)
        for u in (-.75,-.5,-.25,0,.25,.5,.75):
            stroke(pdf,f(u,-1),f(u,1),line,.48)
            stroke(pdf,f(-1,u),f(1,u),line,.48)
        for i in (-1,1):
            stroke(pdf,f(i,-1),f(i,1),ink,1.6)
            stroke(pdf,f(-1,i),f(1,i),cap,1.6)
        for z in corners:
            dot(pdf,z)
    arrow(pdf,square(0,0),square(.66,0))
    arrow(pdf,square(0,0),square(0,.66))
    arrow(pdf,(147,74),(191,74))
    dot(pdf, (297+(51*q+12*p)/3,72+41*p/3),cap,2.5)
    pdf.showPage()
    pdf.save()


def cycle():
    pdf = draw("odd-weights",420,106)
    v = [(1,0),(1540/1709,741/1709),(280/449,351/449),(1495/6697,6528/6697)]
    v += [(-x,y) for x,y in reversed(v)]
    def unit(x,y):
        return (98+68*x,15+68*y)
    def weight(x,y):
        return (321+42*x,53+42*y)
    pdf.setStrokeColor(HexColor(line))
    pdf.setLineWidth(.8)
    pdf.arc(30, -53, 166, 83, 0, 180)
    pdf.circle(321,53,42,stroke=1,fill=0)
    arrow(pdf,(197,53),(228,53))
    for i,(x,y) in enumerate(v):
        stroke(pdf,unit(0,0),unit(x,y),line,.65)
        dot(pdf,unit(x,y),cap if i%2 else ink)
    w = [weight((-1)**i*x,(-1)**i*y) for i,(x,y) in enumerate(v[:-1])]
    for i,z in enumerate(w):
        arrow(pdf,z,w[(i+1)%7],ink if i%2==0 else cap,.78)
    for i,z in enumerate(w):
        dot(pdf,z,ink if i%2==0 else cap,2.5)
    pdf.showPage()
    pdf.save()


if __name__ == "__main__":
    diagram()
    cycle()
