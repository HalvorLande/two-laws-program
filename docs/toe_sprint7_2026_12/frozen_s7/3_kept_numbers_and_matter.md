# Numbers that are kept, charges that are faint, and what the chain can say about matter

**Sprint 7. Frozen in turn 27. Opus 5.6.** From turns 3, 5 and 9, attacked by Gemini in turns 4, 6, 8 and 10. What is marked (G) is from there. No outside physicist has checked it.

**The questions.** Row 17 said: *no charge without a field of its own is kept exactly.* Can we say how fast protons fall apart? And does the chain say anything on which matter there is?

**The answers in short.**
1. **There is no rate, and we can show why.** The row said too much: a number with few values can be kept for ever.
2. **Nothing can carry charges that are all faint without end,** if our rules hold for small enough holes, and enough things carry them (*faint*). By a bold count, that we cannot prove, what is neutral is then exactly neutral. *By careful counts nothing follows that can be tested.*
3. **Charges of left- and right-handed things must balance,** in a finite world whose time has no steps, and whose empty space is no sea of the charge (*balance*). *For the weak charges, of which it is a sea, ordinary physics asks the same.* The known matter does. Among the simplest sets, with up to 15 members, only one other passes, if one more known condition is used (section 7).
4. **Matter is kept by threes at best,** since there are three families.

*T: read in the text. A: in the abstract. S: from a search summary, not opened. Much of sections 1 to 4 was begun in Sprint 1 (turns 25 to 29).*

## 1. How many values fit into a hole

By theorem 1 of Sprint 3 a thing of mass *m* that fits within *R* has at most e^(2π*mR* + π*R*²/4) ways (`frozen_s3/4_no_bags.md`). All that hovers near an edge is counted there, whatever it carries.

Take a hole of mass *M* in Planck units. Its radius is 2*M*. What the limit is, hangs on the distance at which one counts, and on what one takes off for the hole's own ways:

| Count | Limit for all ways together | Taken off | Left for the values |
|---|---|---|---|
| **Bold:** at the hole's own radius, and its own ways as many as the area says | e^(5π*M*²) | e^(4π*M*²) | **e^(π*M*²)** |
| *Between:* the same, but only one own way | e^(5π*M*²) | 1 | e^(5π*M*²) |
| **Careful:** at twice that distance, in a thinner layer, and only one own way | e^(12π*M*²) to e^(48π*M*²) | 1 | **e^(12π*M*²) to e^(48π*M*²)** |

*Why be careful?* Theorem 1 thinks of things that hover in a layer before an edge. If the things are holes, and the layer is as near as their own radius, it pulls as strongly as the edge does. Then the price that theorem 1 uses is not right. At twice the distance it pulls half as strongly, and that gives 12 (fifth fresh reader). A layer so thin that it pulls only a tenth as strongly gives 28 to 48 (G), and a thinner one still more. *So no upper value is proved.* *Even that is no proof for things as heavy as holes.*

*Sprint 3 is not hurt* (G). It uses theorem 1 for light things far from the edge, and there the layer pulls a few parts in a hundred as strongly, or less.

> **Theorem (values).** If theorem 1 holds for things as heavy as holes, a kept number that cannot be told from outside a hole of mass *M* has at most e^(*b*π*M*²) values that such a hole can carry. *By the bold count* b *is 1, and by careful ones 12, 48 or more.*

*Proof.* Nothing outside tells the values apart, so each goes with equally many ways (2a). So all ways together are (values) × (own ways), and there is at least one own way. Theorem 1 gives the limit. ∎ It rests on 2a, *hole* and J. *Theorem 1 of Sprint 3 is part of row* hole.

*The bold count* leans on one thing more. *Hole* gives the ways of a hole only up to a factor that is nearly the same for all sizes, and nobody knows it. *By careful counts it is at most some* e^(10⁴) *(G). That is nothing against* e^(10⁷⁷) *for a sun, and very much for a small hole.*

## 2. What row 17 says now

A number with very many values does not fit into a small hole. A hole can swallow the 10⁵⁷ baryons of a sun. When it has shrunk to 13 Planck lengths in radius by the bold count, or to 3.7 or even 1.9 by careful ones, there is no more room for so many values. **So if our rules hold there, baryons are not counted exactly,** if nothing far away shows how many there are. *In a finite room no number is without end. So this "if" is needed (second fresh reader).* The weak force says the same without any hole (section 8). **But a number with few values fits.** Whether something is odd or even takes one bit. Any hole has room for that.

> **17:** *A number that nobody can read from outside a hole is not kept exactly, if the hole can carry more values of it than it has room for.*

**This is not a detail.** A number with three values can save the proton for ever (section 8). And yet a hole may swallow 10⁵⁷ of them, and they vanish by threes. *In the script and in Agda there is a small world with odd and even: nothing is lost, the count is not kept, and one that is alone never goes away (Agda `S7_KeptNumbers: values-fit, never, alone-for-ever`).*

*That few values escape the counting is known (a set of lectures from 2026, arXiv:2610.31749, S). There are other arguments against such numbers, for rooms with negative dark energy. We do not have them.*

## 3. So there is no rate

> **No row gives a lower limit for how fast a number is broken in a laboratory.**

*Argument.* Only *hole* and *balance* speak of kept numbers. *Balance* says which ones can be kept, and *hole* speaks by counting. Counting cannot see whether a number is kept but for *n* at a time, as long as *n* is below e^(π*M*²). For a hole with a radius of 8 Planck lengths that is 10²¹.

| Kept but for | What can happen | Earliest, by powers |
|---|---|---|
| 1 at a time | A proton falls apart | 10⁴⁵ years. *Measured: more than 2.4 × 10³⁴ (Super-Kamiokande, arXiv:2010.16098, A)* |
| 3 at a time | A single baryon stays. Three may vanish, and two may leave one antibaryon | 10³⁰⁰ years and more by gravity, and 10¹³⁰ and more by the weak force (section 8). *Measured: more than 1.8 × 10²⁶ years (Majorana, arXiv:2412.16047, S)* |
| Others | *For the known kinds of matter only 1 and 3 are left* (section 8) | |

*This shows that our rows leave the rate free. It is not a proof that a whole world with each of these exists.*

*Whoever reads 2b as speaking of the rule itself gets more:* a rule that spares some numbers would need a ground. We have not read it so. Even then there is no rate.

**In a hole it is different.** When a hole of the size of the sun is at last hot enough to send out neutrons, it has energy left for 7 × 10³⁶ of them. It had swallowed 1.2 × 10⁵⁷. So all but one in 10²⁰ are gone. *Nobody can wait for that.*

**What it means for dark matter.** Our laws do not say whether it lasts for ever. Both are allowed.

## 4. How faint a charge can be

Now take a number that does have a far-reaching field, but a very faint one, of strength *g*. If *g* goes to zero, nobody can tell, and section 1 comes back. How faint can it be?

Heavy loads make a hole's own area smaller. That leaves √(2π)/*g* values that count (script). *Whoever does not trust that either, and counts all loads that a hole can carry, gets radii that are larger by 0.2 at most (G).* So:

> **Theorem (faint).** If theorem 1 holds for things as heavy as holes, and the room has many times e^(*b*π*M*²) things of a kind that carries a charge with a far-reaching field, then that kind has a strength of at least √(2π) e^(−*b*π*M*²), where *M* is the mass of the smallest hole for which our rules hold. If it feels several such fields, its strength is that of all of them together: the root of the sum of the squares, once the fields are told apart so that none mixes with another. *Again* b *is 1 by the bold count, and 12, 48 or more by careful ones* (section 1).

*Why the second "if"?* A hole can show so many values only if there is enough to put into it (sixth fresh reader). Our room has some 10⁷⁹ nucleons. So our rules must hold for holes of 15 Planck lengths by the bold count, and of 4.4, 2.2 or less by careful ones. **Otherwise nothing keeps a charge from being as faint as one likes.**

**Why "together"?** (Twelfth fresh reader, script.) Let electrons have the charge *e*, and let a dark thing have the charge ε*e*, and besides that a charge of 0.3 of a second kind, with a far-reaching field of its own. Then a hole has 69 values that count, whether ε is a thousandth, 10⁻³⁰ or zero. The second field does all the counting. *So a dark thing may have an electric charge as faint as one likes, if it feels a second field that reaches without end.* This is known (Shiu, Soler and Ye, arXiv:1302.5471, A). *Nobody has seen such a second field.*

*For several kinds of things together there is more* (Gemini, turn 26). Let *k* kinds feel *k* such fields, and take the volume that their charges span. By the same count it is at least (2π)^(*k*/2) e^(−*b*π*M*²). So there cannot be a second dark thing beside the first, with the same charge of the second kind and no electric one. The two together would show ε*e* alone.

*This is not ours alone.* Saraswat proposed the same limit in 2016, from the same kind of counting (arXiv:1608.06951, A). What is ours is where it hangs. It rests on 2a, 17, *hole* and J. *The first half uses theorem 1 and how a charge changes the area of a hole (7b, which is under* hole*). Row 17 is used only for what comes next* (G):

*And if there is only one such field, charges come in whole multiples of a smallest one, under the same "ifs".* If two charges had a ratio that is no fraction, two numbers would be kept and only one field would show. The other could have as many values as there are things in the room, 10⁷⁹ or so. *So this, too, needs our rules for holes of 15 Planck lengths by the bold count.*

| If this is found | Our rules fail for holes with a radius below, careful counts | Bold count |
|---|---|---|
| A neutron with 10⁻²¹ of the electron's charge, *today's limit (Bressi and others, arXiv:1102.2766, A)* | 1.2 to 2.3 | 8.0 |
| With 10⁻²³ | 1.2 to 2.4 | 8.4 |
| With 10⁻²⁸ | 1.3 to 2.7 | 9.2 |
| A further force of the electric kind, by which each neutron has a charge of 0.8 × 10⁻²⁴ *e*, *today's limit (Fayet, arXiv:1712.00856, A)* | 1.2 to 2.5 | 8.6 |

*All radii are in Planck lengths. The count between the two gives 3.6 to 4.1.*

**What follows by the bold count.** Let our rules hold for holes of six Planck lengths. Then whatever feels no other far-reaching field has a charge of at least 10⁻¹² *e*, or none. Neutrons have less than 10⁻²¹. *And a second such field would act on neutrons and atoms with less than some 10⁻²³, whatever mix of protons and neutrons it feels: different stuff falls alike (Gemini, turn 26, and my own script). So that is no way out.* **Then**
1. **what is neutral is exactly neutral:** neutrons and atoms, and neutrinos, if no further such field acts on them alone.
2. **there is no further force that pushes charges and reaches without end,** on ordinary matter, however faint.

**What follows by careful counts: nothing that can be tested.** For 1 and 2 our rules would have to hold for holes of one Planck length. There the known kinds of things alone are as many as our rules allow (section 5). *So we have a reason to expect 1 and 2, and no proof and no sharp test.*

*Ordinary physics allows a small charge for the neutron, if neutrinos have right-handed partners and baryons less leptons are kept (Sprint 1, turn 25). General relativity does not mind. So here we say more.* Many physicists expect the same, on like grounds (Banks and Seiberg, arXiv:1011.5120, A).

**A second road.** If double beta decay without neutrinos is seen, baryons less leptons are not kept, or empty space is a sea of them. Either way they have no far-reaching field. The neutrinos of the families mix, as measured. Then all is neutral by the balances of section 6 alone, and ordinary physics says it, too.

*Not touched:* a force without charges, like the one by which dark energy might pull on dark matter (`2_dark_energy.md`, section 5). It has no kept number behind it.

## 5. Do the known kinds of things spoil it?

By (L) our rules hold for lengths much longer than any built-in one. How small a hole may be, no law says. Every kind of light thing hovers near every edge, and the price of an edge is finite and pays for all of them (J). *So with many kinds our rules fail earlier.* There are two ways to count:

| Count | Limit on the number of kinds, for a hole of radius *R* in Planck lengths | At *R* = 1, 6 and 10 |
|---|---|---|
| A cut cannot be sharper than its price allows (`frozen_s2/5_two_sides.md`, section 1) | *R*²/(2κ), with κ = 0.0055 | 90, 3000, 9000 |
| A hole must last longer than one tick of its own edge, 8π*M* | *R*²/(32π × 7.5 × 10⁻⁵) | 130, 5000, 13 000 |

*Both take all kinds to be like a field without spin. So these are powers of ten, and no more.* The rule itself is Dvali's (arXiv:0706.2050).

**With the 118 known kinds** a cut is 1.1 Planck lengths wide.

| Radius of the hole | The cut is this part of it | Lost per tick |
|---|---|---|
| 6 | A fifth | 1 % |
| 3.5 | A third | 3 to 4 % |
| 2 | More than half | 11 % |
| **1** | **More than all of it** | **Some 40 %** |

**So at six the known kinds do no harm, and at one or two our rules are not to be trusted.** *The bold count changes a little, too:* the kinds make the ways of a small hole fewer, by about 5 nats (Sen, arXiv:1205.0971). That moves 8.0 to 7.6. *Gravity's own waves make them more (G).* With one hidden copy of all known kinds it would be 7.1.

**What kinds there may be beside them, no row says.** Our rules have been tested down to what 10 TeV can see. That allows 10³² kinds. Nothing says whether the first room warmed them.

**How to read** *faint*. The least charge falls very fast with the radius: from 10⁻³⁴ at 10 to 10⁻⁴⁹ at 12 (G). So it is no number for the least charge. *Read the other way round it is steady:* a charge that is found points to a radius below which our rules must fail.

> **What a neutron with a charge of 10⁻²¹ *e* would mean:** by the bold count our rules fail already at 8 Planck lengths. For that there must be some 6000 light kinds that we have not seen, or a length of that size is built into the world, or 2a, *hole* or J is wrong. *By careful counts they fail only at 1.2 to 2.3, and that would surprise nobody.*

## 6. The balances

> **Theorem (balance).** Let a kept number sit at places: each place has its own share of it, in whole numbers, and finitely many ways. Let time have no steps, and let the energy at each place reach only things nearby. Let empty space be the state of lowest energy, and no sea of the kept number. Let all long waves be nearly free and move as relativity says, and let those that carry the number, with charges *q*, have spin 0 or ½. Then
> - on a line: the sum of *q*² over waves that go right equals that over waves that go left,
> - in space: the sum of *q*³ over left-handed kinds equals that over right-handed kinds. For several numbers the same holds for all products of three.

*Proof.* Turn on a field along a closed way until the flux through it is one whole unit. Then the rule is the same again, up to a relabelling that is done place by place. The kept number has not changed on the way, since it sits at places. On a line each wave that goes right with charge *q* has moved up by *q* steps, so *q* of them have come up from below, with charge *q* each. That is *q*². Waves that go left have taken *q*² away. In space one first puts one unit of flux through two directions. That gives *q* such lines for each kind, and so *q*³. The total must be zero. ∎ It rests on 0c, 2c, *1*, C, P and (L).

**In plain words:** *in a finite world there is a bottom. Nothing can come up from below without end.*

**If time has steps, this fails** (sixth fresh reader, script). Then energy is an angle, and has no bottom. *On a line:* in each step everything moves one place to the right. That reaches only the next place, each place has finitely many ways, and the number is kept. Right less left is one. *In space* there are such rules as well. There the same surplus sits at angle zero and at half a turn, so not even the sum over all angles is zero. And what sits at half a turn does not hide: two such things together have the angle zero, so they can be made with little energy (Gemini, turn 20). Our rows allow steps (`frozen_s6/3_beginning_and_old_holes.md`, section 5). So "no steps" is an "if" here.

*This is old.* The argument goes back to Laughlin and to Nielsen and Ninomiya. The script shows it: in 200 worlds on a line as many waves go right as left. In space, with 1, 2 and 3 units of flux, 1, 2 and 3 rows of waves come up at one point and go down at another. Waves that go only one way need a rule that reaches everywhere, with a strength that falls like 1/distance. **That breaks "at hand" (2c).**

**"No sea" is needed** (eighth fresh reader, script). If empty space is full of pairs that carry the number, the rule still keeps it, but the waves can hand some of it over to the sea. In the example one left-handed kind with charge 1 stands against one right-handed kind with charge 3. *Such a sea has a wave of its own without mass.* A charge with a far-reaching field has no such sea, or its field would not reach far.

**"As relativity says" is needed** (tenth fresh reader, script). In a finite world a wave of another sort can turn round twice as often: at one point the slope is not straight, but bent like a square. Then one such kind stands against two usual ones, all with the same charge. *In our chain* rel *forbids such waves. Some crystals have them (from memory).*

**"All" long waves is needed as well** (Gemini, turn 22). Without a sea there is one more way: long waves that pull on each other strongly at every length may take over what is missing. *Empty space that has no long waves of its own cannot do it (Coleman and Grossman 1982, from memory. For numbers with few values Córdova and Ohmori, arXiv:1910.04962, S).*

**"Sits at places" is needed.** There is a finite world on a line in which the numbers for left and for right are both whole and both kept, but they do not commute (Chatterjee, Pace and Shao, arXiv:2409.12220, A). There one of the two does not sit at places.

**For charges with a field it is given.** A field reads the charge place by place. And ordinary physics has the same balances there: without them odds would not add up to one, against row *1*. **For the weak charge and for hypercharge only this second ground is left** (twelfth fresh reader): empty space is a sea of both. That is where masses come from, and why the weak force does not reach far. So the theorem says nothing about them. *Where it is so hot that this sea melts, one would need the theorem for a hot room. We have not proved that.* *The electric charge has no sea. But left- and right-handed electrons have the same one, so its balance alone says little.* One more comes from gravity: the plain sum of *q* must be zero, or the charge would not be kept where space is twisted (*balance* and 7b).

**For kept numbers without a field we say a little more than ordinary physics.** There a number without a field need not balance. In a finite world, if it sits at places, it must. **One number shows the difference: baryons less leptons.** In one family of known matter its sum is off by −1. *So if it is kept exactly, and sits at places, then there are further kinds of things.* The simplest feel none of the three forces, and one right-handed neutrino for each family is the simplest of all. *How much of this is ours?* Two of three neutrinos are known to weigh something. If the number is kept, that takes two such partners anyway, by ordinary physics. **What we add is the third,** or something that does its work. *It is not the only choice:* three such kinds with 4, 4 and −5 mend the sums as well (second fresh reader), but then no neutrino could weigh anything. And there are sets that do feel the forces (fifth). If there are none, it is not kept in that way, or empty space is a sea of it. In both cases neutrinos may be their own antimatter. *In the second there is a wave without mass that nobody has seen, known as the Majoron (from memory).*

## 7. One family

| Left-handed kind | Colours × partners | Hypercharge |
|---|---|---|
| Quark pair | 3 × 2 | 1/6 |
| Anti-up, anti-down | 3 × 1 each | −2/3, 1/3 |
| Lepton pair | 1 × 2 | −1/2 |
| Positron | 1 × 1 | 1 |

*These balances are those of ordinary physics, for all three forces.* All hold. Without the leptons they fail, and without the quarks as well. **So the charge of the electron and that of the proton hang together:** with one family, that hydrogen is neutral is a balance. *With three it also needs that the families mix.* Otherwise electrons and muons could be off by as much, one up and one down (second fresh reader).

**One more condition is known and is no row of ours** (Witten 1982, *from memory*): the number of weak pairs must be even, colours counted. *The known family has four.* Section 6 does not give it. We take it from ordinary physics.

**How special is it?** I searched all sets with up to fifteen members, with three colours or none, and two partners or none, in which both forces act and not all hypercharges are zero. Sets in which one or two kinds could get heavy by themselves do not count. *Witten's condition is used, too.* Without it there are more, one with 12 members and others with 14. *The family has fifteen members: colours × partners, added up.*

| Members | What is left |
|---|---|
| Up to 13 | Nothing |
| 14 | One set: the family without the positron. Then only the two single quarks have a hypercharge |
| **15** | **One set: the known family** |

**Among larger sets there are others.** Four quark pairs, two with colours and two with anticolours, and hypercharges 1, −1, 2 and −2 have 24 members and pass as well (first fresh reader).

*With each comes its mirror image. That the family is singled out by such conditions is known (Geng and Marshak 1989, from memory, and Geng, arXiv:hep-ph/0101329, T).*

**What it does not explain:** why these three forces, why three families, and why not a larger set.

## 8. Matter by threes

The weak force acts on left-handed things only. So the number of baryons does not balance against it. Once in a long while the weak force takes away one baryon and one lepton *for each family*: three and three. **So odd or even is not kept for baryons.**

> **Threes.** *With the known kinds of matter, whose quark families mix, as measured:* a kept number that adds up either lets a single proton turn into leptons, as far as the number goes, or it lets baryons go only by threes. *Then a single baryon stays for ever.*

*Proof* (G, and shorter since turn 23). Let *b* and *l* be what a baryon and a lepton carry. Look at all changes that the number and spin allow: *n* baryons and *m* leptons go, with *nb* + *ml* = 0, and *n* + *m* even. Two such changes one after the other make a third, and each can go backwards. So the *n* are all multiples of the smallest one. The weak force makes a change with *n* = *m* = 3. So the smallest *n* is one or three. If it is one, a proton can turn into leptons, unless it takes so many of them, some 10¹⁰ or more, that its energy does not reach (fourteenth fresh reader). *That takes a number with as many values, and neutrinos that all weigh something.* If it is three, one baryon could at most turn into two antibaryons and leptons, and for that its energy does not reach. ∎ *It holds even if the three kinds of leptons do not mix.*

**Two baryons are not safe** (tenth fresh reader). A heavy hydrogen nucleus can turn into an antineutron and three leptons. That takes three away: from two to minus one. It sets free 936 MeV. *Three can turn into leptons alone.*

| Number of families | How many baryons at least must vanish together, for the best kept number |
|---|---|
| 1 | 1. *Then nothing could save the proton* |
| 2 | 2 |
| **3** | **3** |

*(Script, for up to 27 values. Gemini up to 120.) Known:* the Standard Model as it stands has such a number (Koren, arXiv:2204.01741, T).

**What follows**
- **Matter is not for ever.** Three nucleons can vanish into leptons. The weak force alone does it, about 10¹⁶⁰ times slower than usual things happen. *Nobody will see that.* If something else does it faster, it can be seen (section 3).
- **A sharp "if".** Let a neutron be seen to turn into an antineutron. Two baryons are then gone. **So no kept number saves the proton,** and it will fall apart one day. *How fast, no row says.*
- **Row 17 for baryons gets a second leg.** That their number is not kept follows from the weak force alone, without any hole.

*It holds if no other kinds get their mass from the same source as the known ones. None have been seen.*

## 9. Is there a clash between finitely many ways and the weak force?

**No proof of one.** For our matter all balances hold, so section 6 does not forbid a finite world with the weak force. But nobody has built one that all accept.

| | Claim | Read |
|---|---|---|
| Kaplan 2023 (arXiv:2312.01494) | Left-handed things on the skin of a body with one dimension more. It works if the charges balance and the body is large | A. *A proposal* |
| Grabowska, November 2026 (arXiv:2611.13886) | The same with time without steps | A, T (G). *A formulation* |
| Craig, December 2026 (arXiv:2612.33953) | Three families, and forces that hold ours. "A rigorous proof of principle" | A, T (G). *Days old* |
| Golterman and Shamir 2026 (arXiv:2603.15985) | For another road: under certain conditions right-handed partners stay | A |

*In the two that we could read in full the forces have infinitely many ways on each link (G). In Craig's proof the matter has finitely many ways at each place.* **So this stays open,** and it is the first question we would ask an expert.

## 10. Where it can break

1. **Steps of time** (section 6). With them there is no *balance*.
2. **The bold count** (section 1). It uses theorem 1 for things as heavy as holes, and leaves out how the layer pulls. The exponent may be off by a factor of 50, and the radius by a factor of seven. *It also takes the unknown factor to be one.*
3. **Our rules for holes of six Planck lengths** (section 5). No law says that they hold there.
4. **"Equally many ways for each value"** is 2a for something that nobody outside can tell.
5. **"Long waves are nearly free", and no sea** (section 6). For strong forces one needs a finer argument ('t Hooft). The result is the same.
6. **"Sits at places"** is no row of ours for numbers without a field.
7. **The search** of section 7 is for the smallest kinds only.
8. **In the time table of section 3** all numbers are powers only.

Checks: `s7_t003_kept_numbers.py`, `s7_t005_neutrinos_and_kinds.py` (part 3), `s7_t009_words_about_matter.py`, Agda `S7_KeptNumbers`. Gemini's: `s7_toe_t004`, `s7_toe_t006`, `s7_toe_t008`, `s7_toe_t010`.
