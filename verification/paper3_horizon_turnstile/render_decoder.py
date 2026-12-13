"""Build the two-page Paper 3 brief. Optional dependency: reportlab>=4."""
from math import log10
from pathlib import Path

from reportlab.lib.colors import HexColor
from reportlab.lib.pagesizes import A4
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen import canvas

from verify_area_tail import area_coefficient
from verify_decoder import (
    MP, UG, Receiver, analog_channel, decoded_bits, helstrom_error, quadrature_error, thresholds_ug,
)

OUTPUT = Path(__file__).resolve().parents[2] / "output/pdf/paper_3_decoder_audit.pdf"
W, H = A4
L, R = 46, W - 46
INK, SUB, RULE = "#142D3C", "#425D69", "#D4DFE1"
TEAL, RUST, PALE = "#006D66", "#A8481F", "#EDF5F3"
BASE = Receiver()


class Brief:
    series = "DECODER AUDIT"

    def __init__(self, output=OUTPUT):
        output.parent.mkdir(parents=True, exist_ok=True)
        pdfmetrics.registerFont(TTFont("Body", "Vera.ttf"))
        pdfmetrics.registerFont(TTFont("Bold", "VeraBd.ttf"))
        self.c = canvas.Canvas(str(output), pagesize=A4, invariant=1)
        self.c.setTitle("Can a horizon read the branch? | Paper 3 decoder audit")
        self.c.setAuthor("Two Laws Program")

    def text(self, x, y, label, size=10, font="Body", color=INK, align="left"):
        self.c.setFillColor(HexColor(color))
        self.c.setFont(font, size)
        draw = {"left": self.c.drawString, "right": self.c.drawRightString,
                "center": self.c.drawCentredString}[align]
        width = pdfmetrics.stringWidth(label, font, size)
        if align == "left" and x + width > R + 0.1:
            raise ValueError(f"Line ends at {x+width:.1f} beyond margin {R:.1f}: {label}")
        draw(x, H-y, label)

    def line(self, x1, y1, x2, y2, color=RULE, weight=0.6):
        self.c.setStrokeColor(HexColor(color))
        self.c.setLineWidth(weight)
        self.c.line(x1, H-y1, x2, H-y2)

    def paragraph(self, y, words, size=10.3, spacing=15, color=SUB):
        line = ""
        for word in words.split():
            candidate = (line + " " + word).strip()
            if pdfmetrics.stringWidth(candidate, "Body", size) > R-L:
                self.text(L, y, line, size, color=color)
                y += spacing
                line = word
            else:
                line = candidate
        self.text(L, y, line, size, color=color)
        return y

    def page(self, n, topic, title):
        self.text(L, 43, f"TWO LAWS     /     PAPER 3     /     {self.series}", 8.5, "Bold", TEAL)
        self.text(R, 43, topic, 8.5, "Bold", SUB, "right")
        self.line(L, 54, R, 54, INK, 1)
        self.text(L, 97, title, 29, "Times-Bold")
        self.line(L, 790, R, 790)
        self.text(L, 807, "Technical supplement     /     13 December 2026", 8.2, color=SUB)
        self.text(R, 807, f"{n}   /   2", 8.2, "Bold", SUB, "right")

    def table(self, y, headings, cols, rows):
        self.c.setFillColor(HexColor(PALE))
        self.c.rect(L, H-y-7, R-L, 22, stroke=0, fill=1)
        for j, row in enumerate([headings, *rows]):
            for i, (x, label) in enumerate(zip(cols, row)):
                self.text(x, y, label, 9 if not j else 10,
                          "Bold" if not j else "Body", TEAL if not j else INK,
                          "right" if i else "left")
            if j:
                self.line(L, y+7, R, y+7)
            y += 22

    def axes(self, top, bottom, ticks_y, ticks_x, xmax, xlabel):
        left, right = L+36, R-12
        x = lambda t: left+(right-left)*t/xmax
        y = lambda t: bottom-(bottom-top)*(t-ticks_y[0][0])/(ticks_y[-1][0]-ticks_y[0][0])
        for v, label in ticks_y:
            self.line(left, y(v), right, y(v))
            self.text(left-9, y(v)+3, label, 8.5, color=SUB, align="right")
        for v, label in ticks_x:
            self.text(x(v), bottom+15, label, 8.5, color=SUB, align="center")
        self.text((left+right)/2, bottom+33, xlabel, 9, "Bold", SUB, "center")
        return x, y

    def curve(self, points, color, width=2.2):
        path = self.c.beginPath()
        path.moveTo(points[0][0], H-points[0][1])
        for x, y in points[1:]:
            path.lineTo(x, H-y)
        self.c.setLineWidth(width)
        self.c.setStrokeColor(HexColor(color))
        self.c.drawPath(path)

    def dot(self, x, y, color):
        self.c.setFillColor(HexColor(color))
        self.c.circle(x, H-y, 3.3, stroke=0, fill=1)

    def comparison(self):
        self.page(1, "01    MEASUREMENT", "Can a horizon read the branch?")
        self.paragraph(126, "For the same two states, reading one quadrature of the signal requires 26.8% more "
                       "mass than the best unrestricted measurement to reach 10% error. Both results "
                       "depend on how the geometry drives the receiver.", 11.2, 16, INK)
        self.text(L, 192, "Minimum error in one trial", 12, "Bold")
        self.text(L+236, 192, "All POVMs", 9, "Bold", TEAL)
        self.text(L+312, 192, "One quadrature", 9, "Bold", RUST)
        self.text(R, 192, "Invariant", 9, "Bold", SUB, "right")
        x, y = self.axes(215, 369, [(v/10, f"{v*10}%") for v in range(6)],
                         [(i, str(i)) for i in range(0, 101, 20)], 100, "Source mass (µg)")
        self.c.setDash(4, 3)
        for target in (0.5, 0.1):
            self.line(x(0), y(target), x(100), y(target), SUB, 1)
        self.c.setDash()
        risks = (helstrom_error, quadrature_error)
        for risk, color, m, offset in zip(risks, (TEAL, RUST), BASE.masses_ug(0.1), (-1, 1)):
            self.curve([(x(i/4), y(risk(BASE.gain * (i/4)*UG/MP))) for i in range(401)], color)
            self.dot(x(m), y(0.1), color)
            self.text(x(m)+offset*9, y(0.1)-12*offset+3, f"{m:.2f}", 9, "Bold", color,
                      "right" if offset < 0 else "left")
        self.text(x(98), y(0.1)-5, "Target", 8.4, color=SUB, align="right")
        self.text(L, 431, "What the receiver gets", 12, "Bold")
        self.paragraph(451, "Place a sphere of radius 50 µm at either of two equally likely positions 1 mm "
                       "apart. Center a diamond of radius 1 mm at the midpoint. Its first odd angular "
                       "signal in the trace-free tidal field has order three. Give the receiver one coherent "
                       "oscillator carrying that signed projection, a phase reference and no source access.")
        self.paragraph(521, "Assume one input noise unit equals the Planck length divided by the diamond "
                       "radius, with no loss. The separation s is the full difference of the two means in "
                       "single-branch standard deviations. At one Planck mass, s = 1.0351.")
        self.text(L, 588, "How much reaches the record at s² = 1?", 12, "Bold")
        e, q = (risk(1) for risk in risks)
        self.table(615, ["Accessible record", "Best error", "Information"], [L+8, 408, R-8], [
            ["Reflection-invariant outcomes", "50.00%", "0.0000 bits"],
            ["Sign of the quadrature", f"{q:.2%}", f"{decoded_bits(q):.4f} bits"],
            ["Full quadrature value", f"{q:.2%}", f"{analog_channel(1)[1]:.4f} bits"],
            ["Optimal quantum measurement", f"{e:.2%}", f"{decoded_bits(e):.4f} bits"]])
        self.paragraph(736, "A full bit requires zero uncertainty about the label after the measurement. "
                       "These coherent states overlap at every finite mass. Even the unrestricted receiver "
                       "falls short of one bit in a single trial.", 10, 14, INK)
        self.c.showPage()

    def geometry(self):
        self.page(2, "02    GEOMETRY", "Why the coefficient passes through 85")
        self.paragraph(126, "Reflecting the two branches leaves each total area unchanged. The historical "
                       "calculation squares the difference between their directional shears. Its coefficient "
                       "K measures a squared distance between two field patterns.", 11.2, 16, INK)
        self.text(L, 192, "Relative-shear coefficient K", 12, "Bold")
        self.text(R, 192, "Diamond radius R = d/2 + 2a", 9, "Bold", TEAL, "right")
        x, y = self.axes(212, 351, [(v, str(v)) for v in range(70, 101, 5)],
                         [(i, f"{10**(i+1):,}") for i in range(5)], 4.5,
                         "Separation d divided by sphere radius a   (log scale)")
        self.c.setDash(4, 3)
        self.line(x(0), y(85), x(4.5), y(85), RUST, 1)
        self.c.setDash()
        self.text(x(4.42), y(85)+12, "Historical input 85", 8.8, "Bold", RUST, "right")
        values = {z: area_coefficient(z) for z in
                  (20, 25, 32, 40, 50, 75, 100, 150, 250, 500, 1000, 2000, 8000, 32000, 256000)}
        self.curve([(x(log10(z)-1), y(k)) for z, k in values.items()], TEAL)
        for z in (20, 250, 2000, 256000):
            px, py = x(log10(z)-1), y(values[z])
            self.dot(px, py, TEAL)
            self.text(px-6, py-(10 if z == 20 else 5), f"{values[z]:.2f}", 8.7, "Bold", TEAL,
                      "right" if z > 20 else "center")
        self.paragraph(411, "At fixed clearance the leading term is (π/2) ln(d/2a), with a bounded remainder. "
                       "Rays approaching the source contribute at every intermediate impact scale. "
                       "The previous large-distance formula applies when R/d stays fixed above 1/2.")
        self.text(L, 474, "What if a detector used the full shear pattern?", 12, "Bold")
        self.paragraph(494, "Give one oscillator the signed difference mode weighted by the area integral. "
                       "Assume unit noise in that weighting, so s² equals K times the squared mass in "
                       "Planck units. This changes the encoding from page 1. All masses below are in µg.")
        rows = []
        for z, clearance in ((20, 10), (20, 2), (250, 2)):
            k = area_coefficient(z, clearance)
            m0 = MP / UG / k**0.5
            h, q = thresholds_ug(k**0.5, 0.1)
            rows.append([str(z), f"{z/2+clearance:.0f}", f"{k:,.2f}", f"{m0:.3f}",
                         f"{h:.3f}", f"{q:.3f}"])
        self.table(557, ["d/a", "R/a", "K", "s = 1", "10% all POVMs", "10% quadrature"],
                   [L+8, 141, 222, 293, 409, R-8], rows)
        self.text(L, 659, "The missing physical premise", 12, "Bold")
        self.paragraph(679, "A prediction requires a coupling that retains the sign, a derived noise "
                       "covariance and a reason to privilege a decision rule. Even a perfect description "
                       "of the measured quadrature leaves conjugate information undetermined. "
                       "A separate dynamical argument must explain why the record cannot be reversed.",
                       10.3, 15, INK)
        self.line(L, 739, R, 739)
        self.text(L, 755, "Derivations and checks     /     verification/paper3_horizon_turnstile/decoder.md and area_tail.md",
                  8.5, color=SUB)
        self.text(L, 772, "Binary receivers     /     Takeoka & Sasaki, arXiv:0706.1038", 8.5, color=TEAL)
        self.c.linkURL("https://arxiv.org/abs/0706.1038", (L, H-776, 325, H-762))
        self.c.showPage()


if __name__ == "__main__":
    report = Brief()
    report.comparison()
    report.geometry()
    report.c.save()
    print(OUTPUT)
