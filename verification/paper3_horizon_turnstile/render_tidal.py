"""Build the Paper 3 tidal readout and recovery brief with NumPy and ReportLab."""
from math import comb, exp, factorial, pi, sqrt

from render_decoder import Brief, INK, L, OUTPUT as FIRST_BRIEF, R, RUST, SUB, TEAL
from verify_escaped_radiation import D, MP, T, graviton_number, record
from verify_record_recovery import outputs, recovery_factor
from verify_tidal_channel import Probe, optimum

OUTPUT = FIRST_BRIEF.with_name("paper_3_tidal_recovery.pdf")


def window(t, trial):
    """Return T times unit-integral w(tT) for the two compact temporal profiles."""
    if trial:
        return 32/(5*pi)*max(0, 1-4*t*t)**2.5
    u = 8*(0.5-abs(t))
    return 8/factorial(7)*sum((-1)**k*comb(8, k)*max(u-k, 0)**7 for k in range(5))


class Tidal(Brief):
    series = "GRAVITATIONAL RECORDS"

    def readout(self):
        self.page(1, "01    SIGNAL", "What can a tidal detector read?")
        self.paragraph(125, "A signed tidal signal can identify a mass in one of two locations. The receiver's "
                       "sensitivity depends strongly on when it samples the field. The two pulses below "
                       "use the same time interval and the same physical aperture.", 11.2, 16, INK)
        self.text(L, 193, "Normalized sampling weight", 12, "Bold")
        self.text(R-198, 193, "Eight-box pulse", 9, "Bold", RUST)
        self.text(R, 193, "Broader trial pulse", 9, "Bold", TEAL, "right")
        x, y = self.axes(213, 351, [(i, str(i)) for i in range(5)],
                         [(i/4, s) for i, s in enumerate(("-0.50", "-0.25", "0", "0.25", "0.50"))],
                         1, "Time relative to the pulse center, in units of the full duration")
        for trial, color in [(False, RUST), (True, TEAL)]:
            self.curve([(x(i/300), y(window(i/300-0.5, trial))) for i in range(301)], color)
        self.paragraph(412, "A sphere of radius 50 µm occupies one of two positions 1 mm apart. A support "
                       "ten times as massive recoils to keep the center of mass fixed. Two quadrupole "
                       "probes sit 0.75 mm from the midpoint on opposite sides. Each samples a region of "
                       "radius 25 µm for 1.33 picoseconds.")
        self.text(L, 491, "Mass needed for 90% correct decisions", 12, "Bold")
        _, mass = Probe().operating_point()
        # Fixed-aperture trial and rigorous bracket reproduced by verify_window_bound.py.
        self.table(518, ["Pulse or bound", "Mass in Planck units"], [L+8, R-8], [
            ["Eight-box pulse", f"{mass/MP:.2f}"],
            ["Broader trial pulse", "26.86"],
            ["Analytic bounds on the best nonnegative pulse", "19.83 to 28.24"]])
        self.paragraph(616, "The probes share a two-state system. The tidal difference shifts its phase. "
                       "Vacuum fluctuations reduce its contrast. The gravitational noise power grows "
                       "with the fifth power of frequency before filtering, making rapid changes costly. "
                       "The broader pulse cuts the mass requirement 5.7-fold.")
        self.paragraph(691, "These are one-trial calculations with equal priors and a freely retuned "
                       "quadrupole strength. The conserved stress model assumes ideal controls. "
                       "It supplies no mechanism for a detector to appear at a horizon.", 10.3, 15, INK)
        self.line(L, 741, R, 741)
        self.text(L, 757, "Proofs     /     verification/paper3_horizon_turnstile/tidal_channel.md and window_bound.md",
                  8.6, color=SUB)
        self.text(L, 773, "Tidal coupling and vacuum normalization     /     arXiv:2210.14921 and arXiv:2007.09838",
                  8.6, color=SUB)
        self.c.showPage()

    def recovery(self):
        self.page(2, "02    REVERSAL", "When does a record prevent reversal?")
        self.paragraph(125, "Hold the source still. The probe reads the label with 90% accuracy. A second "
                       "quadrupole can copy that outcome into outgoing waves. As the copies become "
                       "easier to tell apart, the probe stays equally accurate.", 11.2, 16, INK)
        self.text(L, 194, "Best recovery fidelity", 12, "Bold")
        self.text(L+194, 194, "Copy alone lost", 9, "Bold", TEAL)
        self.text(R, 194, "Copy and probe radiation lost", 9, "Bold", RUST, "right")
        x, y = self.axes(215, 352, [(v/10, f"{v/10:.1f}") for v in range(6, 11)],
                         [(i/4, s) for i, s in enumerate(("0", "0.25", "0.50", "0.75", "1"))], 1.11,
                         "Distinguishability of the two emitted copies (trace distance)")
        strength, r = optimum(0.1)
        phase, v = strength*r, exp(-strength**2/2)
        for keep, color in [([0, 1], TEAL), ([0], RUST)]:
            curve = []
            for i in range(161):
                d = i/160
                states = outputs(phase, v, sqrt(1-d*d))
                fidelity = (1+recovery_factor(states, keep))/2
                curve.append((x(d), y(fidelity)))
            self.curve(curve, color)
            self.dot(*curve[-1], color)
            self.text(R-14, curve[-1][1]+3, f"{fidelity:.3f}", 9, "Bold", color, "right")
        self.paragraph(412, "Recovery fidelity measures how well the laboratory restores an unknown "
                       "source qubit entangled with a reference. At 1 the original joint state returns "
                       "exactly. Perfect recovery requires identical states of everything outside control, "
                       "including correlations between the lost systems.")
        self.text(L, 491, "What the escaping waves carry", 12, "Bold")
        self.paragraph(513, "The first waves encode the sign of the probe quadrupole. Losing them alone "
                       "still allows perfect recovery by measuring that sign and correcting the source phase. "
                       "The second waves carry the measured outcome. Once a distinguishable copy escapes, "
                       "the laboratory can no longer undo the interaction perfectly.")
        self.text(L, 593, "What changes when the source moves?", 12, "Bold")
        loss, _ = record(graviton_number(MP, D, T, 1))
        self.paragraph(615, "Even without a detector, opening and closing the paths emits radiation. For a "
                       "Planck-mass source with 1 mm separation, choose each ramp and the hold to last "
                       "100 light-crossing times of that separation. The leading visibility loss is "
                       f"{loss*1e12:.1f} parts per trillion. Doubling all durations divides that loss by "
                       "about 64.")
        self.paragraph(691, "A finite diamond sets a deadline for recovery. Permanent loss of access would "
                       "need an additional physical explanation. No universal sealing mass follows "
                       "from this calculation.", 10.3, 15, INK)
        self.line(L, 741, R, 741)
        self.text(L, 757, "Proofs     /     verification/paper3_horizon_turnstile/record_recovery.md and escaped_radiation.md",
                  8.6, color=SUB)
        self.text(L, 773, "Recovery and horizon context     /     arXiv:quant-ph/0209025 and arXiv:2407.02567",
                  8.6, color=SUB)
        self.c.showPage()


if __name__ == "__main__":
    report = Tidal(OUTPUT)
    report.c.setTitle("Gravitational records and reversal | Paper 3")
    report.readout()
    report.recovery()
    report.c.save()
    print(OUTPUT)
