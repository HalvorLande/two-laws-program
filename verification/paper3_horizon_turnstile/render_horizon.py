"""Build the two-page Paper 3 recovery comparison with NumPy and ReportLab."""
from math import inf, pi

from render_decoder import Brief, INK, L, OUTPUT as FIRST_BRIEF, R, RUST, SUB, TEAL
from verify_collector import Station, corrected_share
from verify_escaped_radiation import C, D, MP, T, graviton_number, shape
from verify_horizon_cut import baseline, total_gain
from verify_schwarzschild_rate import rate

OUTPUT = FIRST_BRIEF.with_name("paper_3_horizon_access.pdf")
PREF = graviton_number(MP, D, T, 1.)/shape(1.)


class HorizonBrief(Brief):
    series = "HORIZON ACCESS"

    def collect(self):
        self.page(1, "01    THE RECOVERY DEADLINE", "Can waiting restore a superposition?")
        self.paragraph(125, "It depends on where the apparatus was when the radiation passed. A prepared "
                       "collector can send back the phase needed to restore an unknown quantum state. "
                       "An observer starting late can still make a much smaller correction.", 11.2, 16, INK)
        self.text(L, 193, "Fraction of the radiation record erased", 12, "Bold")
        self.text(R, 193, "Inertial vacuum   /   ideal collection", 8.5, "Bold", SUB, "right")
        x, y = self.axes(219, 352, [(v/4, f"{v*25}%") for v in range(5)],
                         [(v, str(v)) for v in range(0, 601, 100)], 600,
                         "Recovery deadline at the source, in nanoseconds from opening")
        stations = [Station(0, .5, 20), Station(.5, .8, 40), Station(.8, 1., 80)]
        end, guard = 3*T, (D/2+50e-6)/C
        points = [(x(0), y(0))]
        value = 0.
        for station in stations:
            t = station.report(end, guard)
            px = x(1e9*t)
            points.append((px, y(value)))
            value = corrected_share(stations, t, end, guard)
            points.append((px, y(value)))
            self.dot(px, y(value), TEAL)
            self.text(px+6, y(value)-6, f"{value:.1%}", 8.5, "Bold", TEAL)
        self.curve([*points, (x(600), y(value))], TEAL)
        self.text(x(565), y(0)-8, "Missed launch", 8.5, "Bold", RUST, "right")
        self.c.setDash(4, 3)
        self.line(x(0), y(0), x(600), y(0), RUST, 1)
        self.c.setDash()
        self.paragraph(411, "Three pre-positioned stations cover disjoint bands of directions at 20, 40 and "
                       "80 metres. Each returns one phase measurement that reveals no branch label. "
                       "Their combined ideal coverage reaches 100% at 535 ns. A command sent only "
                       "after the last wave has left cannot overtake it.")
        self.text(L, 490, "How much can a second pulse undo?", 12, "Bold")
        self.paragraph(511, "With no collector, allow any outgoing correction after the source closes. "
                       "The table gives the fraction erased in parts per million. Each interval is in "
                       "units of the opening duration T. The hold and the return each last T.")
        rows = []
        for name, k, acc in (("Inertial", 0., False), ("Rindler", 1., True), ("de Sitter", 1., False)):
            vals = [total_gain(k, 1., a, b, acc)*1e6/baseline(k, 1., acc)
                    for a, b in [(0., .25), (0., inf), (.5, inf)]]
            rows.append([name, *(f"{v:.4g}" for v in vals)])
        self.table(577, ["Setting", "First 0.25 T", "All later times", "After 0.5 T"], [L+8, 274, 411, R-8], rows)
        self.paragraph(676, "Fractions refer to N, the squared separation of the outgoing coherent fields. "
                       "Remaining visibility equals exp(-N/2). The two horizon examples use k = 1, "
                       "where k is the horizon frequency times T. We allow control of every later "
                       "radiative direction, an optimistic assumption.", 10.1, 14, INK)
        self.line(L, 739, R, 739)
        self.text(L, 756, "Derivations     /     verification/paper3_horizon_turnstile/collector.md and horizon_cut.md",
                  8.4, color=SUB)
        self.text(L, 773, "Horizon purification     /     Danielson et al., arXiv:2501.04773 and arXiv:2512.20754",
                  8.4, color=SUB)
        self.c.showPage()

    def compare(self):
        self.page(2, "02    THE HOLD DURATION", "Which records keep growing?")
        self.paragraph(125, "With the opening and closing motion fixed, the inertial record levels off. "
                       "In the two horizon models it eventually grows linearly with the hold. "
                       "The largest possible correction after closing stays bounded.", 11.2, 16, INK)
        self.text(L, 192, "Uncorrected record strength", 11.5, "Bold")
        self.text(L+192, 192, "N × 10", 11, "Bold", SUB)
        self.text(L+234, 187, "10", 7, "Bold", SUB)
        self.text(R, 192, "Illustrative k = 2", 8.5, "Bold", SUB, "right")
        x, y = self.axes(212, 355, [(i/2, f"{i/2:.1f}") for i in range(2, 8)],
                         [(i, str(i)) for i in range(0, 101, 20)], 122,
                         "Hold duration divided by the opening duration")
        for name, color, k, acc in (("Rindler", RUST, 2., True), ("de Sitter", TEAL, 2., False),
                                    ("Inertial", SUB, 0., False)):
            line = [(x(h), y(1e10*PREF*baseline(k, h, acc))) for h in (0, 1, 2, 5, 10, 25, 50, 75, 100)]
            self.curve(line, color)
            self.dot(*line[-1], color)
            self.text(x(104), line[-1][1]+3, name, 9.1, "Bold", color)
        self.paragraph(415, "A Planck mass follows two reflected paths 1 mm apart. A support ten times as "
                       "massive recoils. Each ramp lasts 100 light-crossing times. "
                       "We compare inertial motion, permanent acceleration and the center of a de Sitter "
                       "patch, with supports adapted to each setting.")
        self.text(L, 496, "The physical scale", 12, "Bold")
        self.paragraph(517, "This comparison uses extreme conditions. At equal horizon frequency the "
                       "central de Sitter growth rate is 9/37 of the supported Rindler rate. "
                       "Temperature alone cannot determine the strength of the effect.")
        cosm = PREF*36/pi*(C*T/1.65e26)**6
        bh = rate(MP, D, 1.5e6, 1.5e4)
        self.table(585, ["Separate physical examples", "Late growth in N"], [L+8, R-8], [
            ["Paper 3 cosmological radius", f"{cosm:.2e} per expansion time"],
            ["Far black hole, lab at 100 gravitational radii", f"{bh:.2e} per second"]])
        self.paragraph(666, "The black-hole estimate uses a 15 km gravitational radius and a prescribed "
                       "static tide. It excludes switching transients. Both numbers are tiny. Permanent "
                       "loss of access can limit recovery without producing a universal mass threshold "
                       "or exact loss of phase at a finite time.", 10.1, 14, INK)
        self.line(L, 739, R, 739)
        self.text(L, 756, "Derivations     /     rindler_spectrum.md, curved_horizon.md and schwarzschild_rate.md",
                  8.4, color=SUB)
        self.text(L, 773, "Background     /     Danielson et al., arXiv:2301.00026     ·     Taylor & Poisson, arXiv:0806.3052",
                  8.4, color=SUB)
        self.c.showPage()


if __name__ == "__main__":
    report = HorizonBrief(OUTPUT)
    report.c.setTitle("Horizon access and recovery | Paper 3")
    report.collect()
    report.compare()
    report.c.save()
    print(OUTPUT)
