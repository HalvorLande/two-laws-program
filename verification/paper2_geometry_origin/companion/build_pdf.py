"""Build the Paper 2 geometry companion with Python 3.10+ and ReportLab 4.

Run this file from any directory. On non-Windows hosts set GEOMETRY_FONTS
to a folder with the Cambria, Calibri and Consolas families used below.
The twelve verification programs run independently of this typesetter.
"""
from math import cos, sin, pi
import os
from pathlib import Path

from reportlab.lib.colors import HexColor
from reportlab.lib.pagesizes import A4
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen import canvas
from reportlab.platypus import Paragraph

ROOT = Path(__file__).resolve().parents[3]
PDF = ROOT / 'output' / 'pdf' / 'paper_2_geometry_origin.pdf'
FONTS = Path(os.environ.get('GEOMETRY_FONTS', os.environ.get('WINDIR', 'C:/Windows') + '/Fonts'))
W, H = A4
L = 56
R = W - L
WIDTH = R - L
MID = W/2
BLUE = '#1B4F72'
INK = '#192F40'
TEAL = '#117864'
RUST = '#A04000'
MUTED = '#456174'
RULE = '#BCCFD6'
WASH = '#EFF5F7'
MINT = '#EBF5F1'
CREAM = '#FCF4EC'
WHITE = '#FFFFFF'
BOOK = 'When do public commitments acquire a geometry?'
BYLINE = 'Halvor S. Lande and GPT-6.3 Astra'
REPO = 'https://github.com/HalvorLande/two-laws-program'
PAGES = 12

for name, path in [('Text', 'cambria.ttc'), ('Strong', 'cambriab.ttf'),
                   ('Italic', 'cambriai.ttf'), ('BI', 'cambriaz.ttf'),
                   ('Sans', 'calibri.ttf'), ('Bold', 'calibrib.ttf'),
                   ('Mono', 'consola.ttf')]:
    pdfmetrics.registerFont(TTFont(name, str(FONTS / path)))
pdfmetrics.registerFontFamily('Text', normal='Text', bold='Strong', italic='Italic', boldItalic='BI')
pdfmetrics.registerFontFamily('Sans', normal='Sans', bold='Bold', italic='Sans', boldItalic='Bold')


def rect(x, y, w, h, color):
    c.setFillColor(HexColor(color))
    c.rect(x, H-y-h, w, h, fill=1, stroke=0)


def line(x, y, u, v, col=RULE, weight=.65):
    c.setLineWidth(weight)
    c.setStrokeColor(HexColor(col))
    c.line(x, H-y, u, H-v)


def label(x, y, s, size=10, face='Sans', color=INK, align='left'):
    c.setFillColor(HexColor(color))
    c.setFont(face, size)
    if any(not pdfmetrics.getFont(face).face.charToGlyph.get(ord(ch)) for ch in s):
        raise ValueError(('Missing glyph', face, s))
    method = {'left': c.drawString, 'center': c.drawCentredString, 'right': c.drawRightString}
    method[align](x, H-y, s)


def para(s, y, size=11.6, leading=16, face='Text', color=INK, x=L, w=WIDTH, align=0):
    style = ParagraphStyle('body', fontName=face, fontSize=size, leading=leading,
                           textColor=HexColor(color), alignment=align,
                           splitLongWords=False, allowWidows=0, allowOrphans=0,
                           spaceBefore=0, spaceAfter=0)
    p = Paragraph(s, style)
    for f in p.frags:
        bad = [ch for ch in f.text if not pdfmetrics.getFont(f.fontName).face.charToGlyph.get(ord(ch))]
        if bad:
            raise ValueError((bad, f.fontName, f.text))
    _, h = p.wrap(w, 900)
    for row in p.blPara.lines:
        space = row.extraSpace if hasattr(row, 'extraSpace') else row[0]
        if space < -2.0:
            raise ValueError(('Line too long', space, s))
    p.drawOn(c, x, H-y-h)
    return y+h


def body(s, y, gap=9):
    return para(s, y)+gap


def sub(s, y):
    label(L, y+13, s, 14.3, 'Bold', BLUE)
    return y+21


def formula(s, y, h=40, fs=15):
    line(L, y+1, R, y+1)
    line(L, y+h-1, R, y+h-1)
    para(s, y+(h-fs*1.25)/2, fs, fs*1.25, color=BLUE, align=1)
    return y+h+10


def textlink(s, page):
    return f'<link href="#p{page}" color="{TEAL}"><b>{s}</b></link>'


def hit(x, y, w, h, page):
    c.linkRect('', 'p'+str(page), (x, H-y-h, x+w, H-y), relative=0, thickness=0)


def note(name, desc, tint=False, end=767):
    color = RUST if tint else TEAL
    top = end-69
    rect(L, top, WIDTH, 69, CREAM if tint else MINT)
    rect(L, top, 2.8, 69, color)
    label(L+13, top+17, name, 11.3, 'Bold', color)
    tail = para(desc, top+22, 10.55, 13.8, color=INK, x=L+13, w=WIDTH-25)
    assert tail <= end-4, (name, tail)
    return top


def table(y, headers, rows, widths, height=30, highlight=-1, fs=10.9):
    assert abs(sum(widths)-WIDTH) < .1
    rect(L, y, WIDTH, 24, BLUE)
    for i, row in enumerate([headers]+rows):
        head = i == 0
        h = 24 if head else height
        if not head and i == highlight:
            rect(L, y, WIDTH, h, MINT)
        elif not head and i % 2 == 0:
            rect(L, y, WIDTH, h, WASH)
        x = L
        for s, w in zip(row, widths, strict=True):
            f = 'Bold' if head else 'Text'
            size = 10.3 if head else fs
            color = WHITE if head else (TEAL if i == highlight else INK)
            assert pdfmetrics.stringWidth(s, f, size) <= w-13, (s, w)
            label(x+8, y+h/2+size*.34, s, size, f, color)
            x += w
        y += h
        if not head:
            line(L, y, R, y, RULE, .4)
    return y+12


def start(num, topic, title, lead):
    c.bookmarkPage('p'+str(num))
    c.addOutlineEntry(title or BOOK, 'p'+str(num))
    label(L, 37, 'THE TWO LAWS PROGRAM     /     PAPER 2', 9.5, 'Bold', BLUE)
    label(R, 37, topic.upper(), 9.5, 'Bold', TEAL, 'right')
    line(L, 47, R, 47, BLUE, .9)
    line(L, 792, R, 792)
    label(L, 811, 'The Great Occlusion     /     Geometry companion', 9.3, 'Sans', MUTED)
    hit(L, 796, 206, 22, 1)
    if num < 11:
        label(R-65, 811, 'Verification index', 9.3, 'Bold', TEAL, 'right')
        hit(R-151, 795, 93, 22, 11)
    label(R, 811, f'{num:02d}    /    {PAGES}', 9.6, 'Bold', BLUE, 'right')
    if not title:
        return 69
    size = min(22.6, WIDTH/pdfmetrics.stringWidth(title, 'Strong', 1))
    assert size > 18, (title, size)
    label(L, 88, title, size, 'Strong', BLUE)
    return para(lead, 102, 12.8, 17.4, color=MUTED)+17


def finish(n, y, floor=698):
    print(f'Page {n:2}: {floor-y:5.1f} pt clear below main text')
    if y > floor:
        raise ValueError((n, y, floor))
    c.showPage()


def point(x, y, r=4.1, color=BLUE, fill=WHITE, weight=1.45):
    c.setLineWidth(weight)
    c.setFillColor(HexColor(fill))
    c.setStrokeColor(HexColor(color))
    c.circle(x, H-y, r, stroke=1, fill=1)


def graph(vertices, edges, special=(), edge_color=BLUE, radius=4):
    for i, j in edges:
        highlight = i in special or j in special
        line(*vertices[i], *vertices[j], RUST if highlight else edge_color, 1.55 if highlight else 1.1)
    for i, (x, y) in enumerate(vertices):
        point(x, y, radius, RUST if i in special else edge_color,
              RUST if i in special else WHITE, 1.3)


def ring(x, y, r, n, special=(), radius=4):
    vertices = [(x+r*cos(i*2*pi/n), y+r*sin(i*2*pi/n)) for i in range(n)]
    graph(vertices, [(i, (i+1) % n) for i in range(n)], special, radius=radius)


def grid(x, y, side, r=2.9, focus=True):
    vertices = [(x+(i-1)*side, y+(j-1)*side) for i in range(3) for j in range(3)]
    edges = [(i, i+1) for i in range(9) if i % 3 != 2] + [(i, i+3) for i in range(6)]
    graph(vertices, edges, [4] if focus else [], radius=r)


def cover():
    start(1, 'Mathematical companion', '', '')
    label(L, 104, 'When do public commitments', 32, 'Strong', BLUE)
    label(L, 141, 'acquire a geometry?', 32, 'Strong', BLUE)
    label(L, 170, 'A companion to The Great Occlusion', 15.1, 'Bold', TEAL)
    label(L, 195, 'Halvor S. Lande   ·   GPT-6.3 Astra', 11.8, 'Text', INK)
    label(R, 195, 'Research draft     /     13 December 2026', 10.2, 'Sans', MUTED, 'right')
    line(L, 213, R, 213)
    y = para('Two offices receive the same two messages. Each checks them and signs an answer. A file now contains both messages. Must there have been a third office where the messages first came together?', 234, 14.2, 19.6)
    y = para('The offices could have worked independently. A geometry starts to emerge when we ask which answers each office can guarantee, how many handoffs they take and what happens when those handoffs change order.', y+11, 11.9, 16.7)
    top = 389
    rect(L, top, WIDTH, 135, WASH)
    cx = [L+WIDTH*(i+.5)/4 for i in range(4)]
    yy = top+51
    graph([(cx[0]+i*18, yy) for i in range(-2, 3)], [(i, i+1) for i in range(4)], [4], radius=3.6)
    ring(cx[1], yy, 28, 8, [1], 3.5)
    grid(cx[2], yy, 24)
    for shift, col in ((11, TEAL), (-11, BLUE)):
        a = cx[3]+shift*.7
        b = yy+shift
        graph([(a-19, b-16), (a+19, b-16), (a+19, b+16), (a-19, b+16)],
              [(0, 1), (1, 2), (2, 3), (3, 0)], edge_color=col, radius=2.8)
    line(cx[3]-26.7, yy+5, cx[3]-11.3, yy+27, RUST, 2)
    point(cx[3]-26.7, yy+5, 2.9, RUST, RUST)
    point(cx[3]-11.3, yy+27, 2.9, RUST, RUST)
    for i, (title, detail) in enumerate([('A line', 'Standby cost'), ('A ring', 'One loss'),
                                         ('A grid', 'Shorter routes'), ('A return shift', 'Order replay')]):
        label(cx[i], top+101, title, 11.3, 'Bold', BLUE, 'center')
        label(cx[i], top+116, detail, 9.8, 'Sans', MUTED, 'center')
    assert y < top-4, y
    y = para('Different service promises can select each of these structures. The experiments change the promise explicitly. No single construction is assumed to pass through all four stages.', 539, 11.4, 15.5)
    y = sub('Reading guide', y+13)
    for page, pages, text in [(2, '02 to 03', 'Why an archive overstates what can reach a site'),
                             (4, '04 to 06', 'How failure, receipts and joint deadlines change the network'),
                             (7, '07 to 08', 'When routes grow into grids and loops retain a bit'),
                             (9, '09 to 10', 'Which operations win under storage or correction costs'),
                             (11, '11 to 12', 'Evidence by file and instructions for reproducing the checks')]:
        line(L, y, R, y)
        label(L, y+16, pages, 10.5, 'Bold', TEAL)
        label(L+70, y+16, text, 11.3, 'Text', INK)
        hit(L, y, WIDTH, 24, page)
        y += 29
    line(L, y, R, y)
    finish(1, y, 774)


def records():
    y = start(2, 'Records and events', 'A record can imply too much spatial order',
              'Counting possible records, recovering actual dependencies and identifying everything that could have arrived are three different tasks.')
    y = body('<b>Law 1</b> requires a way to carry out each promised operation, with agreement under changes of presentation. <b>Law 2</b> compares proposals against the present history. An accepted proposal must suffice, contain no proper part that already suffices, and lose to no eligible rival. Ties can persist. Each model below specifies what counts as a gain and what it costs.', y)
    y = sub('One accounting choice changes the apparent dimension', y)
    y = body('Append receipts of type A or B. Check each new receipt against every earlier one of the opposite type. With <i>a</i> and <i>b</i> receipts the work is always <i>a</i> + <i>b</i> + <i>ab</i>. A pooled report needs only the counts to predict all later reports. A separate account for B must also retain the number of A-before-B pairs. Appending one B reveals the earlier A count by the increase in that account.', y)
    y = table(y, ['Report to be preserved', 'States through 10 acts', 'Growth through N acts'],
              [('Total cross-checks', '66', 'Quadratic'), ('Checks charged to B', '561', 'Quartic')],
              [187, 143, WIDTH-330], height=25)
    y = body('Both runs perform the same work for the same word. A ten-act history visits just eleven prefixes, including the empty one. The growth exponent counts possible reports.', y)
    y = sub('An archive can always merge files where events cannot meet', y)
    y = body('A restorable file contains each token together with its required predecessors. If two files sit below two larger files by inclusion, their union sits between both pairs. For fixed replay dependencies, the nonempty files that cannot split into two smaller files recover individual events with their pasts. Treating every restorable file as an event imposes a stronger condition.', y)
    y = body('Consider two arrivals at time 0 at opposite points (±3, 0), and two later events at time 5 at (0, ±3). At unit signal speed all four cross-distances are √18, below five. An intermediate meeting would need at least three ticks after the arrivals and three before the later events. No such meeting fits.', y)
    y = sub('Using a source differs from being able to reach it', y)
    y = body('With six independent input bits, reusable exclusive-or gates realize all 63 nonempty subsets as patterns of actual use. An independent event gives the empty pattern. Complete causal pasts in flat spacetime with three spatial dimensions realize at most 63 of the 64 patterns. A processor can ignore a signal even if it could have arrived.', y, 0)
    finish(2, y, note('What survives the test', 'A dependency order can be recovered under a fixed replay contract. A physical interpretation needs a separate account of which unused signals could also reach each event.', True))


def standby():
    y = start(3, 'Readiness and locality', 'A promise can cost memory before anyone asks',
              'A station signs for an unknown bit. A reader can ask for it later, after the station has lost contact with everyone else. How much must already be there?')
    y = sub('The last chance to prepare fixes the reserve', y)
    y = body('Suppose <i>k</i> independent bits are possible and any one can be named after isolation. Two inputs that differ in some bit must produce different receipts, since the reader might name that bit. The receiver needs at least 2<super>k</super> states, or <i>k</i> bits. Copying the inputs attains this bound. ', y)
    y = table(y, ['Seven independent bits', 'One named bit', 'Any pair', 'Any triple'],
              [('No later reply', '7', '7', '7'), ('One reply bit', '0', '6', '6'),
               ('Two reply bits', '0', '0', '4')], [174, 120, 94, WIDTH-388], height=24)
    y = body('Entries give advance bits for requests up to the stated size. With one late bit and a pair due, six comparisons against one reference suffice. The reply supplies the reference.', y)
    y = sub('The same online gain can make one attachment cheaper', y)
    y = body('Each station supplies one independent bit. Links carry messages in either direction. Every partner must also stand in for the signer after isolation, including its direct duties to other partners. Compare the two ways to attach D to the existing line A, B, C.', y)
    rect(L, y, WIDTH, 115, WASH)
    line(MID, y+11, MID, y+104)
    for j, dx in enumerate((0, 1)):
        x = L+WIDTH*(j+.5)/2
        v = [(x-34, y+60), (x+6, y+60), (x+46, y+60),
             (x-74, y+60) if not dx else (x+6, y+22)]
        graph(v, [(0, 1), (1, 2), (dx, 3)], [3], radius=5)
        for index, (u, w) in enumerate(v):
            label(u+(15 if dx and index == 3 else 0), w+(3 if dx and index == 3 else 18),
                  'ABCD'[index], 10.2, 'Bold', INK, 'center')
        label(x, y+101, 'Join at A     /     4 extra bits' if j == 0 else 'Join at B     /     6 extra bits',
              11.5, 'Bold', TEAL if j == 0 else RUST, 'center')
    y = body('Both choices open six reads. The reserve rises from six bits to ten on the line or twelve on the star. Require one new read per extra bit and prefer the same reads for less. Joining A wins.', y+127)
    y = body('The argument repeats between paths. Joining two ends suffices on its own. Internal links add no reads. From isolated sites, every run that continues while possible ends in a line.', y, 0)
    finish(3, y, note('The third partner matters', 'Cap substitute appointments at two per signer and the price gap disappears. All 1,296 labelled trees on six sites can then occur. Requiring the third appointment leaves only the 360 labelled paths.'))


def failure():
    y = start(4, 'Failure and recovery', 'A single loss can close the line into a ring',
              'Prepare the copies first. Then remove a station and all its records. Every surviving reader must still be able to obtain every original bit, including the lost one.')
    y = body('Each station receives copies from up to two links away. After one loss, survivors can relay these copies. A lost relay can matter even when its own bit survives.', y)
    rect(L, y, WIDTH, 110, WASH)
    x0 = L+53
    for idx, text in enumerate(('A', 'B', 'C', 'D', 'E', 'F')):
        x = x0+idx*75
        if idx:
            line(x-75, y+63, x, y+63, RULE if idx in (3, 4) else BLUE, 1.7)
    for idx, text in enumerate('ABCDEF'):
        x = x0+idx*75
        point(x, y+63, 9.5, RUST if idx == 3 else BLUE)
        label(x, y+67, text, 10.2, 'Bold', RUST if idx == 3 else BLUE, 'center')
    label(x0+225, y+45, 'removed', 10, 'Bold', RUST, 'center')
    c.setStrokeColor(HexColor(TEAL))
    c.setLineWidth(1.8)
    c.bezier(x0, H-y-53, x0+30, H-y-3, x0+345, H-y-3, x0+375, H-y-53)
    label(MID-74, y+35, 'A to F closes the ring', 10.2, 'Bold', TEAL, 'center')
    label(MID, y+93, 'Without the new link, A cannot obtain F’s bit after D disappears.', 11, 'Text', INK, 'center')
    y = sub('The cheapest complete repair costs six new bits', y+123)
    y = body('For <i>n</i> stations, the line stores 4<i>n</i> − 6 extra bits. The ring stores 4<i>n</i>. For <i>n</i> ≥ 6, any complete installation with these exact two-round lists needs at least four extra bits per station.', y)
    y = body('If a site lies beyond two links, each of the first two layers needs at least two stations. Losing a lone first neighbor isolates the receiver. Losing a lone second neighbor cuts the distant reader off from all copies of the source. If everyone is nearby, <i>n</i> − 1 copies are needed.', y)
    y = body('At equality everyone has two neighbors, so the connected graph is a cycle. Only one cycle retains the old line. It joins the ends. This repair must cover every missing read.', y)
    y = sub('The same recovery promise has different prices', y)
    y = table(y, ['Additional local obligation', 'Least total reserve', 'Attaining example'],
              [('Two rounds of prescribed copies', '4n bits', 'Ring'),
               ('Only direct partner copies', '2n bits', 'Ring'),
               ('No required local partner reads', '2 bits', 'Two parity stores on a clique')],
              [202, 119, WIDTH-321], height=24, fs=10.45)
    y = body('In the last row, at least one copy of the total parity survives. The survivors combine it with their own bits to recover the missing one.', y, 0)
    y = body('Of 32,768 six-site graphs, 13,144 pass the two-round test. Just 60 attain the 24-bit minimum. All are rings. With optional improvements, 180 of 3,396 terminal graphs still lack a read.', y+9, 0)
    finish(4, y, note('What counts as a new service?', 'A hidden backup may be invisible to every ordinary command. A permitted failure can expose it through an ordinary read. The set of public tests determines whether the backup changes the service.'))


def rights():
    y = start(5, 'Local rights', 'Holding a receipt need not reveal its contents',
              'A receipt can authorize a call to an issuer while leaving both possible answers open. Ask what the holder can verify after disconnection.')
    y = sub('A yes-or-no test can reveal an entire bit', y)
    y = body('A local verdict on “the bit is zero” reveals the bit. Yet two signers can exchange valid receipts that support online reads while neither can make that judgment alone.', y)
    y = sub('Comparisons keep a shared ambiguity', y)
    y = body('With <i>d</i> partners, store whether each value differs from the first. Exclusive-or (XOR) returns one exactly when its two input bits differ. These <i>d</i> − 1 differences let the holder compare any pair. Flipping every input leaves the entire receipt unchanged.', y)
    y = table(y, ['Possible partner values', 'Stored differences from first', 'Do entries 2 and 4 agree?'],
              [('0   1   1   0', '1   1   0', 'No'), ('1   0   0   1', '1   1   0', 'No')],
              [147, 172, WIDTH-319], height=27)
    y = body('All pair comparisons leave just this ambiguity. Fixing the first value leaves 2<super>d−1</super> distinct settings, so the code is minimal. A local reset of one peer to a known value, if authorized, would give a reference for reading all the others.', y)
    y = sub('Deletion and continued validity are different duties', y)
    y = body('XOR accepts two contributions in either order. Naming a departing partner cannot undo its contribution, but supplying that partner’s value can. Preserving an earlier answer may require no withdrawal command at all.', y)
    y = body('Consider an audit of a list. It accepts the true list and its simultaneous complement, and rejects any one-bit change to either. Suppose the holder can still exercise every prefix audit issued as partners arrived, on the same batch. Orient two candidate lists to agree at the first entry. If they first differ at entry <i>j</i>, the old length-<i>j</i> check must distinguish them. So the final receipt again needs <i>d</i> − 1 bits.', y)
    y = body('One parity bit suffices for a single closing audit of an even list. A common flip preserves parity.', y, 0)
    y = body('If the holder may omit one named partner and still audit the rest, the price can rise. Among six-site networks with one-loss recovery, this stronger right leaves only rings at the minimum.', y+8, 0)
    finish(5, y, note('An operational distinction', 'Issuing a receipt, checking a proposed value, comparing two entries and cancelling one update are four possible rights. A proof about one of them carries over only if the holder can perform the required operation.', True))


def rosters():
    y = start(6, 'Joint exercise', 'Two answers due together can select a ring',
              'A registration can immediately direct where a later collective reply will go. This is a real public capability even while the submitted value remains hidden.')
    y = body('With at least two partners a station can freeze its list and issue the audit on page 5. Compare separate replies with one shared reply bit for a fixed pair due together.', y)
    y = table(y, ['Partners at closure', 'Separate replies', 'One joint reply bit'],
              [('Two', '1 stored bit', '1 stored bit'), ('Odd, at least three', '2 stored bits', '2 stored bits'),
               ('Even, at least four', '1 stored bit', '2 stored bits')], [168, 148, WIDTH-316], height=24, highlight=3)
    y = body('<b>Why the extra bit?</b> Each of the four settings of the requested pair must occur with at least two receipts. Otherwise the audit misses a flip of a third entry. A given receipt plus one reply bit can distinguish at most two pair settings. Eight required incidences therefore need at least four receipt states. Two stored bits suffice.', y)
    y = sub('Which offers can be accepted one step at a time?', y)
    y = body('Let a link cost <i>a</i>, a reserve bit cost <i>b</i>, and each new service earn <i>v</i>. Count new online reads and one audit per sealed list. Require earnings to cover cost. Reject bundles with a sufficient proper part.', y)
    y = formula('Joint delivery forces a ring among connected completions when   <i>b</i> + <i>a</i>/2 ≤ <i>v</i> &lt; 2<i>b</i>.', y, 39, 12.25)
    y = body('A seal with three or more partners costs 2<i>b</i> and earns only <i>v</i>. Deleting that seal from a sufficient bundle leaves a sufficient remainder. So every completed station must have exactly two partners. A line can close by selling its final link with one or both endpoint seals, depending on price.', y)
    rect(L, y, WIDTH, 91, WASH)
    ring(L+56, y+45, 30, 6)
    verts = [(MID+22, y+45), (MID+105, y+45)] + [(MID+63, y+j) for j in (13, 34, 56, 77)]
    graph(verts, [(i, j) for i in range(2) for j in range(2, 6)], radius=3.8)
    for x, main, desc in ((L+106, 'Ring', 'Six links'), (MID+121, 'Two hubs', 'Eight links')):
        label(x, y+33, main, 12.5, 'Bold', BLUE)
        label(x, y+50, desc, 10.5, 'Sans', MUTED)
        label(x, y+65, 'Six reserve bits', 10.5, 'Sans', MUTED)
    y = body('At <i>a</i> = 1, <i>b</i> = 2 and <i>v</i> = 3, both networks can finish with separate replies at the costs shown. Joint delivery adds one reserve bit at each hub, ruling out the two-hub outcome.', y+101, 0)
    finish(6, y, note('The result is conditional on completion', 'On five labelled sites, joint delivery leaves 12 connected completed graphs and 180 unfinished terminal graphs in the exhaustive comparison. Larger examples also include two disconnected triangles.', True))


def routes():
    y = start(7, 'Routing and dimension', 'Shorter routes can open a new direction',
              'A ring can survive more failures simply by linking farther along the ring. To test dimension, switch from recovering old bits to delivering a fresh message on time.')
    y = body('For three or five losses, joining the nearest two or three stations on each side minimizes the earlier two-round reserve on large rings. With width <i>w</i>, at most 2<i>wr</i> + 1 sites lie within <i>r</i> hops. Growth remains linear. We keep the old seals and add a separate forwarding service.', y)
    y = sub('One local scheduling right constrains every new call', y)
    y = body('Let <i>S</i> advance one step round the old ring. If a new deterministic call takes <i>x</i> to <i>y</i>, require that taking the old step first permits the call from <i>Sx</i> to <i>Sy</i>. Repeating this exchange carries one successful call around the ring. It is a fixed shift at every site. All such calls commute.', y)
    y = sub('The selector sees delivery times alone', y)
    y = body('Install both directions of a call together. The diameter <i>D</i> is the fewest hops sufficient for every sender and recipient. Prefer the largest reduction in <i>D</i> per new call. Require at least <i>τ</i> saved hops per call. Keep old calls and all ties. On 1,009 sites the comparisons below also bound every larger bundle.', y)
    y = table(y, ['Installed service', 'Worst hops', 'Saving on entry', 'Price to stop here'],
              [('Original ring', '504', 'Inherited', 'τ > 482'),
               ('Two calls', '22', '482', '12 < τ ≤ 482'),
               ('Three calls', '10', '12', '3 < τ ≤ 12')], [144, 98, 116, WIDTH-358], height=25, highlight=3)
    y = body('A fourth call reaches seven hops. A hard deadline of 21 hops forces a third call but allows repeating two old steps as one move. That shortcut leaves growth quadratic.', y)
    y = sub('Why the local lattice is genuine', y)
    y = body('With <i>k</i> commuting calls, a route has a signed count vector. A relation is a nonzero vector returning to the same site. For fixed <i>k</i>, the extension argument produces a new shift while retaining every old one. Across tied optimum histories, the diameter scales as <i>n</i><super>1/k</super> and the shortest relation grows at least proportionally to that diameter.', y)
    y = body('Before two short vectors can reach the same site, neighborhoods are exactly those of the integer lattice. For two calls this gives square neighborhoods and for three it gives cubic ones, out to a fixed fraction of the diameter as the population grows.', y, 0)
    finish(7, y, note('Where the inference stops', 'The geometry measures hops. Global wrapping can be twisted. Neither the preferred number of dimensions nor the physical duration of a hop follows from this model. The next experiment removes the interchange requirement.', True))


def replay():
    y = start(8, 'The cost of order', 'A loop can return to a different state',
              'Allow every reversible call. A private scheduler may execute either order. A later holder receives the call counts and must reproduce the actual effect on a fresh input.')
    y = body('A fixed priority can eliminate order storage if waiting is allowed. Here the trace disappears. If AB and BA send one late input to different sites, identical receipts would fail on that input.', y)
    y = body('Let <i>G</i> be the finite group of available operations under composition. A commutator compares two orders of the same calls. Write <i>K</i> = [<i>G</i>, <i>G</i>] for the group generated by all such discrepancies. The exact extra width for arbitrary finite batches, including inverse calls, is', y)
    y = formula('<i>B</i>(<i>G</i>) = ⌈log<sub>2</sub> |<i>K</i>|⌉ bits.', y)
    y = body('For the upper bound, use a fixed order of the counted calls as a reference. Every possible result differs from that reference by an element of <i>K</i>. Conversely, a product of commutators uses each call equally often forward and backward. Add cancelling pairs until the words for every element of <i>K</i> share the same signed counts. A later input can distinguish any two different operations.', y)
    y = sub('A two-valued discrepancy records area', y)
    y = body('A discrepancy <i>Z</i> is <i>central</i> if it commutes with both calls. Suppose <i>Z</i>² = 1 and <i>AB</i> = <i>ZBA</i>. Each exchange toggles one bit. Moving <i>i</i> copies of A past <i>j</i> copies of B requires <i>ij</i> exchanges. Thus', y)
    y = formula('<i>A</i><super>i</super> <i>B</i><super>j</super> <i>A</i><super>−i</super> <i>B</i><super>−j</super> = <i>Z</i><super>ij</super>.', y)
    rect(L, y, WIDTH, 97, WASH)
    for k, w in enumerate((2, 3)):
        x = L+WIDTH*(.25+.5*k)
        col = TEAL if k == 0 else RUST
        a = x-86
        for i in range(w):
            for j in range(3):
                rect(a+i*16, y+30+j*16, 16, 16, '#DBEDE7' if not k else '#F5DDCE')
        for i in range(w+1):
            line(a+16*i, y+30, a+16*i, y+78, col, 1.3 if i in (0, w) else .55)
        for j in range(4):
            line(a, y+30+j*16, a+16*w, y+30+j*16, col, 1.3 if j in (0, 3) else .55)
        point(a, y+78, 3.7, col, col)
        label(x-20, y+39, f'{w} by 3 rectangle', 11.3, 'Bold', BLUE)
        label(x-20, y+58, '6 crossings' if k == 0 else '9 crossings', 10.7, 'Text', INK)
        label(x-20, y+76, 'Same state' if k == 0 else 'Opposite state', 11.2, 'Bold', col)
    line(MID, y+12, MID, y+89)
    y = body('Ignoring the bit identifies two sites as one. Both loops then close. A reader who sees the bit detects the odd-area loop. This change on return is called <i>holonomy</i>.', y+107, 0)
    y = body('<b>Example.</b> On a ring of 1,228 sites, let B advance one site and let A send <i>x</i> to 615<i>x</i> + 324 modulo 1,228. Exchanging the calls changes the result by 614 sites. Two exchanges cancel.', y+9, 0)
    finish(8, y, note('Small in information, large on the ring', 'The flip is a half-turn of the inherited ring. One bit identifies it and four routing steps can execute it. A phase invisible to all permitted tests would cost nothing to reproduce.'))


def prices():
    y = start(9, 'Selection under a storage price', 'At an intermediate price, one bit wins',
              'On a ring of 1,228 sites, the slowest delivery takes 614 hops. A new operation can shorten that trip, but it may leave more possible effects of reordering.')
    y = body('Each call costs one unit and each reserve bit costs <i>λ</i>. Rank proposals adding <i>a</i> calls by saved hops per unit, with new diameter <i>D</i> and width <i>B</i>. Require a score of at least 32 and reject bundles with a sufficient proper part.', y)
    y = formula('Efficiency = (614 − <i>D</i>) / (<i>a</i> + <i>λB</i>).', y, 39)
    y = table(y, ['New call on the ring', 'Order bits', 'Best hops', 'Efficiency'],
              [('Commuting', '0', '25', '589'),
               ('Central half-turn', '1', '18', '596 / (1 + λ)'),
               ('Noncentral, 12 effects', '4', '13', '601 / (1 + 4λ)'),
               ('All other cases', 'At least 9', '6 to 10', 'At most 608 / (1 + 9λ)')],
              [150, 84, 84, WIDTH-318], height=26, highlight=2)
    y = body('The final row gives bounds. The call 5<i>x</i> + 2 modulo 1,228 reaches ten hops. Its four-step discrepancy needs nine bits across repeated uses. A bundle scores at most 613/2, below 589.', y)
    y = sub('Where the winner changes', y)
    rect(L, y+5, WIDTH, 78, WASH)
    u = [L+14, L+14+(WIDTH-28)*(5/1783)/.017, L+14+(WIDTH-28)*(7/589)/.017, R-14]
    for i, (col, txt) in enumerate([(RUST, 'Noncentral'), (TEAL, 'Central, one bit'), (BLUE, 'Commuting')]):
        rect(u[i], y+34, u[i+1]-u[i], 6, col)
        label((u[i]+u[i+1])/2, y+24, txt, 11, 'Bold', col, 'center')
    for pos, t in zip(u, ['0', '5 / 1783', '7 / 589', 'Higher price']):
        line(pos, y+31, pos, y+45, BLUE, .8)
        label(pos, y+62, t, 10.1, 'Text', INK, 'right' if pos == u[-1] else 'center')
    y = body('Adjacent classes tie at the marked fractions. At <i>λ</i> = 0.01 the central offer wins. In every range the remaining diameter is below 32, so growth stops.', y+93)
    y = sub('How the comparison covers arbitrary permutations', y)
    y = body('With fewer than 307 possible discrepancies, each call reduces to a permutation of four rows and a common shift of 307 columns. The script checks all 24 × 307 cases. Other calls need at least nine bits. Four neighbors give at most 485 sites in five hops, hence the six-hop lower bound.', y, 0)
    finish(9, y, note('The price depends on the client', 'Toggle the destination bit at just one projected site. Delivery still takes 18 hops. For a known starting site the endpoint needs one order bit. Replaying the modified operation on an arbitrary later input needs 612 bits.', True))


def live():
    y = start(10, 'Live delivery', 'Four correction hops change the winner',
              'Two dispatchers act immediately on one packet. Neither may wait. After both finish, a controller can correct the destination. No archive is required.')
    y = body('Give the controller the actual location and the target of a prescribed ordering. Impose a deadline on corrective hops. Among qualifying offers, reward faster ordinary delivery per added call.', y)
    y = sub('The correction has an exact geometric cost', y)
    y = body('Applying all discrepancies in <i>K</i> to one site gives its <i>orbit</i>. The worst correction equals the greatest distance between two sites in the same orbit. Every correction stays within an orbit. The common counts on page 8 can demand every such move by varying the order and initial site.', y)
    y = table(y, ['Example on 1,228 sites', 'Ordinary delivery', 'Worst correction'],
              [('Commuting shift', '25 hops', '0 hops'),
               ('Central half-turn', '18 hops', '4 hops'),
               ('Noncentral four-row call', '13 hops', '4 hops'),
               ('Call sending x to 5x + 2', '10 hops', '9 hops')], [200, 140, WIDTH-340], height=24, highlight=3)
    y = sub('Why three extra hops still favor commuting calls', y)
    y = body('A site has at most four neighbors after one addition. Within four hops it can reach at most 161 sites. Orbit size divides 1,228, so an orbit fitting in that ball has at most four sites. Collapsing each orbit therefore leaves at least 307 sites with commuting shifts.', y)
    y = body('A nontrivial correction in at most three steps must give a short relation in the collapsed network. A word this short with zero signed counts simply cancels. Counting the sites that fit before a short relation repeats bounds the population by 3(2<i>D</i> + 1). Reaching 307 sites then requires at least 51 hops. The commuting shift wins with 25.', y)
    y = body('Four steps allow a genuine commutator loop. The third example beats every central or commuting offer. At four extra hops the optimum is bounded between 12 and 13 delivery hops. Larger correction allowances still admit this noncentral competitor.', y)
    y = sub('Which assumption should be tested next?', y)
    y = body('An acknowledgement or a short wait could cost less than moving a misrouted packet. Compare the cheapest buffering and correction protocols under the same deadline.', y, 0)
    finish(10, y, note('What the models establish', 'A public promise can select a geometry of access. The proofs leave open why nature supplies that promise, why space has three dimensions, and how a continuous metric or gravitational dynamics would arise.', True))


PYTHON = [
    ('charges', 2, 'All words through ten acts give 66 pooled and 561 separate states. At work budget ten the counts are 29 and 52.'),
    ('dependencies', 2, 'Checks 357 five-token orders. With cached answers, 731 of 1,231 five-token wirings fail the intermediate-event condition.'),
    ('pasts', 2, 'Tests exclusive-or schedules on six and nine inputs, recovering all 64 patterns on each chosen set of six.'),
    ('standby', 3, 'Enumerates possible receipt classes through four bits. Checks late-reply protocols including the seven-input example.'),
    ('locality', 3, 'Checks 2,932 forests on six sites and the change from all trees to paths. Tests bundles separately on five sites.'),
    ('public_replay', 4, 'Checks all graphs on five and six sites and 913 robust extensions of one six-site line.'),
    ('local_right', 5, 'Tests all 14 nonconstant Boolean pair tests. On six sites, one omission right narrows 540 minimum graphs to 60 rings.'),
    ('release', 5, 'Checks 63 nested schedules through seven partners, sequential decoding through ten and expiry controls.'),
    ('pending', 6, 'Tests all 65,535 nonempty classes of four-bit inputs and 64 menus of pair requests. Checks joint delivery.'),
    ('open_rosters', 6, 'Enumerates five-site histories. Checks proposed six-, eight- and ten-site runs against rivals, losses and all input settings.'),
    ('routing', 7, 'Checks eligible shifts, 126,253 pairs of additions on the 1,009-site ring, and failure controls.'),
    ('order_replay', 9, 'Searches 5,784 and 7,368 reduced cases. Tests the one-bit family, the 612-bit change and correction distances.'),
]

AGDA = [
    ('PairCharge', 2, 'Reports now and after one B determine the minimal predictive state for the separate account.'),
    ('Interpolation', 2, 'Union supplies an intermediate cut. The four integer events in two space dimensions admit no intermediate integer event.'),
    ('Standby', 3, 'Every exact isolated receipt determines all authorized late answers. Independent answers force an injective encoding.'),
    ('Substitutes', 3, 'The local extra price of joining the middle is twice the increase in required substitutes at degree three.'),
    ('PublicReplay', 4, 'For deterministic total commands, matching replies and related successor states characterize agreement on adaptive tests.'),
    ('LocalRight', 5, 'A bare Boolean challenge can recover a bit. Mutual online authorization can leave both parties unable to read locally.'),
    ('LocalRestriction', 5, 'Pair comparisons determine all entries up to one common flip. A permitted omission can rule out a single-bit code.'),
    ('Release', 5, 'Commuting deposits need not allow cancellation by name. Continuing prefix checks leave at most a common flip.'),
    ('Pending', 6, 'A destination can be set while data stay hidden. One receipt bit fails the three-input audit and joint-answer requirement.'),
    ('Routing', 7, 'One successful functional call respecting exchange with a transitive successor is a fixed power. Two such calls commute.'),
    ('OrderReplay', 8, 'Counts alone suffice exactly for commuting calls. For positive words with central discrepancy, crossings give the rectangle law.'),
]


def index_rows(y, rows, mode):
    py = mode == 'python'
    col = 172 if py else 154
    height = 39.5 if py else 39
    rect(L, y, WIDTH, 23, BLUE)
    for x, txt in ((L+7, 'Script' if py else 'Module'), (L+col, 'Finite check' if py else 'Formal statement'),
                   (R-32, 'Page')):
        label(x, y+15.7, txt, 10.3, 'Bold', WHITE)
    y += 23
    for i, (short, page, desc) in enumerate(rows):
        if i % 2:
            rect(L, y, WIDTH, height, WASH)
        name = 'verify_'+short+'.py' if py else short+'.agda'
        assert pdfmetrics.stringWidth(name, 'Mono', 9.85) <= col-10
        label(L+7, y+height/2+3, name, 9.85, 'Mono', BLUE)
        tail = para(desc, y+(height-25.2)/2, 10.1, 12.6, x=L+col, w=WIDTH-col-39)
        if tail > y+height-3:
            raise ValueError((name, tail-y, desc))
        label(R-21, y+height/2+3.4, f'{page:02d}', 10.6, 'Bold', TEAL, 'center')
        hit(L, y, WIDTH, height, page)
        y += height
        line(L, y, R, y, RULE, .4)
    return y+12


def scripts():
    y = start(11, 'Verification index     /     Python', 'What the twelve programs check',
              'All twelve standard-library scripts passed. Each row links to the relevant discussion. An exhaustive check at one size leaves the general proof to the mathematical argument.')
    label(L, y+6, 'verification/paper2_geometry_origin/', 10.5, 'Mono', BLUE)
    y = index_rows(y+16, PYTHON, 'python')
    y = sub('Reproduce the finite checks', y)
    y = para('From the repository root, run each file with Python 3.10 or later and assertions enabled. For example, the last command below checks the return-action and live-delivery examples.', y, 10.8, 14.3)
    label(L, y+15, 'python verification/paper2_geometry_origin/verify_routing.py', 10.3, 'Mono', BLUE)
    label(L, y+31, 'python verification/paper2_geometry_origin/verify_order_replay.py', 10.3, 'Mono', BLUE)
    finish(11, y+34, 780)


def proofs():
    y = start(12, 'Verification index     /     Agda', 'What the eleven formal proofs establish',
              'All eleven modules passed a clean type check in safe Cubical Agda. The graph arguments, general counting formulas and price boundaries are separate mathematical results.')
    label(L, y+6, 'proofs/agda/RecordGeometry/', 10.5, 'Mono', BLUE)
    y = index_rows(y+16, AGDA, 'agda')
    y = sub('Reproduce the formal checks', y)
    y = para('Use Agda 2.8.0 with the registered Cubical 0.9 library. From the repository root, substitute each module name in this command, written on one line.', y, 10.8, 14.3)
    label(L, y+17, 'agda --no-default-libraries -l cubical-0.9 -i proofs/agda proofs/agda/RecordGeometry/Routing.agda',
          8.8, 'Mono', BLUE)
    line(L, y+33, R, y+33)
    label(L, y+52, 'Source and further reading', 11.7, 'Bold', BLUE)
    label(R, y+52, 'Open the project repository', 10.3, 'Bold', TEAL, 'right')
    c.linkURL(REPO, (R-139, H-y-58, R, H-y-37), relative=0, thickness=0)
    tail = para('Paper 0 introduces the two laws. Paper 2, <i>The Great Occlusion</i>, develops the broader spacetime question. The README in each directory above links to the individual proofs and derivations.', y+58, 10.6, 14)
    finish(12, tail, 780)


def check_inventory():
    scripts_dir = ROOT / 'verification' / 'paper2_geometry_origin'
    proofs_dir = ROOT / 'proofs' / 'agda' / 'RecordGeometry'
    assert {p.name for p in scripts_dir.glob('verify_*.py')} == {'verify_'+s+'.py' for s, _, _ in PYTHON}
    assert {p.stem for p in proofs_dir.glob('*.agda')} == {s for s, _, _ in AGDA}


def build():
    global c
    check_inventory()
    PDF.parent.mkdir(parents=True, exist_ok=True)
    c = canvas.Canvas(str(PDF), pagesize=A4, pageCompression=1)
    c.setAuthor(BYLINE)
    c.setTitle(BOOK)
    c.setSubject('Paper 2 companion on public records, local access, routing and discrete holonomy')
    c.setCreator('Two Laws Program')
    c.setViewerPreference('DisplayDocTitle', 'true')
    c.showOutline()
    for section in (cover, records, standby, failure, rights, rosters, routes,
                    replay, prices, live, scripts, proofs):
        section()
    c.save()


if __name__ == '__main__':
    build()
