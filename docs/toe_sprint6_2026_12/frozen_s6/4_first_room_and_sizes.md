# The first room, and the size of a room

**Sprint 6. Frozen in turn 31. Opus 5.6.** From turns 9 and 11, attacked by Gemini in turns 10 and 12. The first proof of *drift* had a gap, and this one is new. No outside physicist has checked it. Sections 1 to 4 go with sections 3, 4, 7 and 8 of `frozen_s5/6_first_rooms.md`.

**Two questions.**
1. *Why did the first room end everywhere together?* Our hot phase began everywhere at once, up to about one part in 20 000 of a crossing. *(One crossing is the time that light needs for the size of the room.)* A room that ends by chance makes bubbles instead. In Sprint 5 we wrote: *it takes a clock that all places have brought with them, and where it comes from is open.*
2. *Can a whole room be open between two sizes?*

**The answers in short.** The clock can be the size of the room. If the room was in balance (section 2), counting gives how wrong such a clock must be, and that is what the spots on the sky show. And a room may well be open between two sizes, but whoever has only one side of its edge cannot tell.

## 1. Not by chance

> Two places that have parted share only what they have brought with them (2c). If nothing at hand tells how long ago that was, the chance to end is the same in all equal stretches (2a). Then the two end apart by about as long as the room lasts.

For our sky the odds would be below one in a million, for each two places. **So something at hand told the time.**

**What can that be?** In an empty room nothing is settled but the room and the viewpoint (E). *The room* means also: how large it is. So a room that stays the same has no clock. *A room that grows has one: its size.* Two places that part have the same size at that moment, and bring it with them.

*But a room that grows is not quite empty* (section 8, point 3). If what is in it tells the time as well, the room has more than one clock. **From here on we take its size to be the only one.**

## 2. A room whose size changes by chance grows

> **Theorem (drift).** Let the size of a room change by chance, in small pieces, and let all ways of a size be alike, of whatever kind the room is. Let the room be **in balance:** each way goes to one way, and each has come from one. Then in the mean
>
> **growth = ½ × (spread² × rise of the ways + rise of the spread²).**
>
> *If there are about as many kinds of room at each size, and if large rooms are shaken as much as small ones,* the first rise is 1 and the second is nearly nothing. **Then the room grows by ½ × spread².**

Size is counted here by what the room can hold, ln(ways). *Rise of the ways* is how much ln(all ways in a stretch of sizes) rises from one natural unit of size to the next. A room that is larger by one unit has e times as many ways. So with the same number of kinds of room in each stretch this rise is 1. *Rise of the spread²* is how much the spread² rises over one unit. *Small* means small against 1, and against the stretch over which ways and chances change.

**In balance** says three things:
- *The room is closed:* what has left is counted in.
- *Nothing is lost:* no two ways become one (row *1*).
- *Nothing is new:* no way of a room has come from none. With finitely many ways in all this follows from the other two, by counting. *(That a rule which shuffles finitely many ways takes as many up as down is Agda `S6_Balance: same-ways`.)* If there is no largest room, it has to be asked for. In ordinary inflation with one field it is so, for there the spread of the rooms comes to rest where all ways count alike (Starobinsky 1986, *from memory*).

*Proof.* Draw a line at one size. Below it there are finitely many ways, and in balance they are as many after a step as before. So as many go up over the line as come down *(Agda `S6_Balance: up-and-down, in-balance`)*. A piece *x* upwards takes over the line all rooms that lie less than *x* below it. On average they lie *x*/2 below. A piece downwards takes those that lie less than its length above, on average half of it. If ways and chances were the same all around, then up minus down would be ways × growth. At the place where the rooms do lie, ways × chance differs by *x*/2 times its rise. So

> up minus down = ways × growth − ½ × rise of (ways × spread²).

This is nothing. Divide by the ways. ∎ It rests on 2a, C and row *1*, and on no condition.

*If new ways come forth,* one more term is added: the new ways at all smaller sizes, over the ways in one unit of size. **So then the room grows by more, and never by less.**

*If kinds and chances are just the same all around, it holds for pieces of any size, in this form:* the mean of e^(−*x*) is 1.

*No term goes away when the pieces get smaller. We left out one after the other on this page.* The fourth fresh reader found the rise of the spread². The fifth, and Gemini in the same round, found that the number of kinds counts. The sixth found the new ways. So the counting is now checked by machine, and the sum of all terms by script.

*In the first room* (section 3) *n* changed by a tenth in 10⁹ natural units, so the rise of the spread² is a ten-thousand-millionth part. The rooms there hold more than 10¹¹ units. If the number of kinds goes like some small power of the size, as for one field or a few, it changes the first rise by less than 10⁻¹⁰. **That it does not go like a power of the ways is taken for granted there.**

*In plain words:* there are more ways to be large than to be small. So whatever shakes a closed room, in small pieces and without a push, makes it grow, if large rooms are shaken as much as small ones, and are not much rarer in kind.

**What it does not need.** The rule may go round: up in one piece and down in two others. In the line everything is counted, and the script finds the same half.

**What it does need** (Gemini, turn 10):

| Without | World in which it fails |
|---|---|
| Nothing new | There is no largest room. A share of the ways goes one size up, and a little fewer come down than balance asks for. Nothing is lost, and all else holds. If one in a hundred is missing, pieces of 0.01 make the room grow twice as fast (sixth fresh reader, script) |
| Closed | A warm thing that shines into empty space. Nothing is lost in all, and all its ways of a size are alike. Yet it only gets smaller (third fresh reader, script) |
| Chances that change little | Each natural unit of size makes the chances e² times smaller. Then the room shrinks, by as much as it should grow, however small the pieces are (fourth fresh reader, script) |
| As many kinds of room | Each room that is larger by one unit has e times as many ways, but there are e² times fewer kinds of them. Then the room shrinks, by as much as it should grow (fifth fresh reader, and Gemini in turn 30, script) |
| Small pieces | Three sizes, and one piece takes you through a third of all there is. The middle room shrinks |
| All ways of a size alike | A room with a push downwards. *Its past tells where it goes* |
| Little by little | A jump into a much larger room |

*If the pieces are independent, and each is far below one natural unit,* the sum may be as large as it likes. In the first room it was about 44 000 per crossing. So that takes far more than 10⁹ pieces in each crossing. *A bell curve that is only nearly right is not enough,* for the mean of e^(−*x*) hangs on its far end (script).

*A push is forgotten.* By 7b a room with something in it that goes down slowly does not shrink even if that thing first goes up. In 3 crossings the push is gone, and growth is half of the spread² again (script).

## 3. The spots on the sky

Let the size of the room grow by *n* per crossing. *(So the number of ways is multiplied by* eⁿ. *The natural unit of* n *is 1.44 bits.)* By *drift* the spread² of each piece is twice its growth. If no piece hangs on an earlier one, these add up, and the spread² per crossing is 2*n*. So a clock that reads the size is wrong by √(2*n*)/*n*:

> **Theorem (spots).** Let the first room be as *drift* asks for, with as many kinds at each size and large rooms shaken as much as small ones. *Let this hold at every moment, whatever went before, so that no piece hangs on an earlier one.* If it grew by *n* per crossing, and its size was its only clock, then each place ends off the mean by **√(2/*n*) crossings, for each crossing since it parted from the others.** These add up like independent throws.

Such differences are the seeds of all structure, and we see them as warm and cold spots in the oldest light. *At one size on the sky we see what came in one crossing.* What came later is found at smaller sizes. *If* n *went as guessed in section 4,* all crossings together give about 19 times as much. Their measured strength is 2.1 × 10⁻⁹ = 2/*n*. **So the first room grew by about 10⁹ natural units per crossing** when the places that we see parted. That is at most one part in 200 of what it could hold.

**What about the jitter of the edge?** By *jitter* the size is unsharp by its root at any moment. That is more than one crossing adds: 10 times and more (Gemini, turn 10). *But it is no change.* The size is as unsharp at one moment as at the next, and that does not grow with time. So it counts only once, when the clock is read. That is at the end, and then the room grows as fast as light crosses it. So the jitter makes the end unsharp by 1/(2√(what the room can hold)) crossings. For our sky that is less than one part in 1600 of the strength of the spots.

*This asks for something* (Gemini, turn 12). If the size of the room itself sets off the end, the room must grow fast by then. If it were set off while the room still grows as slowly as when our places parted, the jitter would be 111 times too strong, or more, at the smallest lengths.

**The other road.** In ordinary inflation the spots come from waves of empty space that get stretched. The script follows such waves, one by one, in two different rooms. It gets 2/*n* times 1.01 and 1.03. *Nothing about waves went into the counting, and nothing about counting into the waves.* That the two must agree is not so strange: ordinary inflation, too, comes to rest where all ways count alike (Starobinsky 1986, *from memory*).

> **Theorem (ratio).** Under the same premises the gravity waves of that room get weaker towards shorter lengths, by 1/8 of (their strength / the strength of the spots).

*Proof.* Their strength is 16/(what the room can hold) (`frozen_s5/6_first_rooms.md`, section 7). So per crossing it falls by the share *n*/(what it can hold). And their strength over that of the spots is 16/(what it can hold) × *n*/2, which is 8 times as much. ∎ *The script finds the same from waves, to 3 %.*

This is known for inflation with one ordinary field. **It is a test of this picture, and not of the laws.** If the waves are seen one day and do not obey it, then the room had another clock beside its size, or it was not as *drift* asks for: a push that it did not forget, pieces that were not small or that hung together, something that left and was not counted, new ways that came from none, or kinds or chances that change fast with the size. *(A single field whose ripples go slower than light makes such a room. It forgets a push as others do (script). But by the usual formula its growth is half the spread² times the speed of the ripples (Garriga and Mukhanov 1999,* from memory*). So its pieces cannot all be small and on their own.)*

## 4. What this explains, and what it does not

| Question | Sprint 5 | Now |
|---|---|---|
| Why everywhere together? | Needs a clock from somewhere | The size of the room, if it grew little by little and had no other clock |
| Why is the sky uneven at all? | The clock wobbles, by the usual formula | It must. Under the premises of *drift* a clock that goes on by *n* is wrong by √(2/*n*) |
| Why does the room grow? | There is more to come (*next*) | The same, and now with a number: half the spread² |
| Why *n* = 10⁹? | Open | **Open** |
| Was there such a room? | Assumed | **Assumed.** And that its size could change in small pieces is assumed, too |

**One thing more.** At the end the room grows about as fast as light crosses it. When our places parted it grew at most 1/400 as fast. This took some 57 crossings. So *n* had to grow, by a tenth per crossing in the mean. *So in the mean small spots are weaker than large ones.* That is seen at the large end: 0.026 to 0.035 per crossing, depending on who counts.

*A guess, and no row:* if no number of its own sets how *n* grows, then *n* goes like 1/(crossings left)². That gives 2/57 = 0.035.

*A slip in Sprint 5:* `frozen_s5/6_first_rooms.md` speaks of "ways" where it means natural units, that is, the logarithm of the number of ways.

## 5. Nobody finds the own room open between two sizes

*Your side* is all that you can reach and that can reach you, your clock with it. *An edge* is where nothing comes back, and what you never cross. If you cross it, or meet someone who has been behind it, your edge is another one. Then you can find out how open the old one was (Gemini, turn 12).

> **Theorem (size).** Whoever has only one side of an edge cannot tell "its size is open between two values" from "it has one of them, and nobody knows which".

*Proof.*
1. The size of the edge and the energy on your side make one number, for each alternative (G). So two sizes go with two energies on your side.
2. The energy on your side is what makes time pass there, for your clock as for all else (*flow*).
3. Shift all of your side along in time, your clock with it. No question of yours can tell (1a), since there is no clock outside to compare with (0b).
4. So each question of yours leaves the energy of your side alone. An answer can hang on a superposition of two energies only through a question that connects them (C). There is none. ∎

It rests on 0b, 1a, C, G and *flow*. *It is a child of row* relative (`2_space_in_two_ways.md`, section 5): *a superposition of totals shows only against something at hand that is open in the same total. For the size of your own edge there is no such thing.*

**One can say it in another way.** The edge is told on both sides. So the other side has a trace of its size. *What has a trace elsewhere is like dice for you* (`2_space_in_two_ways.md`, section 1).

**The second way reaches further** (Gemini, turn 12). Take two empty rooms with different dark energy. They have different sizes, but on your side the energy is the same. So step 1 has no grip. But by 7b dark energy that keeps to itself is the same everywhere. So it is told behind the edge as well.

## 6. Where the border runs

| Open between | Can it be seen? | Row |
|---|---|---|
| A mass at two places | **Yes.** It entangles | *pair* |
| An area that one can go round | **Yes** | *both* |
| The shape of an edge, which the tide of a mass stretches | Hardly. It takes ripples, and they are few | *both*, *16* |
| An edge at two places, with the same size | **Yes,** but for the blur that the edge takes | *16*, *both* |
| **An edge of two sizes** | **No.** Like dice | *size* |
| Who of several people was first | The odds are those of dice | *first* |

**So space can be seen open where one can get round it.** An edge is just where one cannot.

*What follows:*
- Your own light cone ends at your edge. You never find it open between two sizes.
- *For all that you can ask, a list of odds for the size of your room is enough.* You need not know how the sizes hang together.
- A star that has fallen in or not: as long as nothing has come back out of the hole, that is like dice for all outside. So are the ripples that it sent out while it fell (Gemini, turn 12).

## 7. How heavy must something be to show in the size?

By *jitter* the size of an edge is unsharp by its root. *From one side this is a list of odds, and nothing more.* What makes it more than that is how late one side is against the other. Only someone who has both sides could ask for that.

Something with energy *E* that leaves the room changes the size by 2π*RE*. The jitter is √π *R*. So it gets lost if it is lighter than

> **1/(2√π) = 0.28 Planck masses, or 6 millionths of a gram.**

*The size of the room drops out.* If the spread is the same at every edge, place by place, it is half as much for a hole, whatever its size. *That we have not shown* (`2_space_in_two_ways.md`, section 3). Then no edge, however small or large, shows *by its size* that a single atom has gone through.

*But the hole has a finer trace than its size* (Gemini, turn 12). Whatever is heavier than the warmth of its edge leaves it in another way to be. For a hole like the sun's that is 10⁻⁴⁷ kg, 38 powers of ten less. So an atom that has fallen in or not is like dice outside, too. Only a very soft and weak pulse of light keeps most of its superposition.

## 8. Where it can break

**The first room**
1. **All ways of a size are alike** (section 2). The first room had grown from within, so as a whole it was in order. What counts is that nothing at hand told its ways apart, and that a push is forgotten. *And larger rooms must not have been much rarer in kind, and no ways may have come forth from none.* A start does have ways that come from none (`3_beginning_and_old_holes.md`, section 2). So *spots* takes it that the start was over when our places parted.
2. **Small pieces.** This does not follow from "little by little" (0i): a jump into a much larger room can come little by little, too (Gemini, turn 10). **It is assumed, and** *n* **= 10⁹ hangs on it.** The sky fits a bell curve. But a bend that is still allowed there could change "growth = half the spread²" by far more than itself (script). *And* if the room could also end by a large jump, that must have been very rare. **It is assumed, too, that no piece hangs on an earlier one.** If a room keeps going the same way for a while, its growth is no longer half the spread², and that while must be far shorter than one natural unit of growth. *Forgetting a push within three crossings is not enough:* one crossing is 10⁹ units. In a room that goes the same way for 20 units, *n* would be a sixth of what we read off the sky (seventh fresh reader, script).
3. **What is it that changes?** By 7b a room grows only by what goes out through its edge. So there was something in it beside dark energy that stays the same. *Counting does not say what.* And the room is closed only if its edge counts all ways of what is behind it. What goes out never brings more openness than the edge gains (G, and Gemini, turn 28). So the two fit. *But that the edge counts all of it,* spots *takes for granted.*
4. **Spots from times** is the usual calculation with 7b.

**The size**

5. **An edge must be an edge.** If something comes back from behind, the odds on your side can tell afterwards whether the size was open (script). *A hole gives everything back in the end.* So for a hole the theorem holds only until then.
6. **Row G is exact only for little heat.** But for a mass at rest in the middle the edge has another size for each mass, up to the largest that fits (script).
7. **That the energy makes time pass on the whole side** is *flow*. It leans on S for boosts.
8. **It does not save *drift*.** There the sizes change, so something crosses the edge.

**Sources.** Strength of the spots: Planck 2018, [arXiv:1807.06209](https://arxiv.org/abs/1807.06209). All sources for the sky, and how they were read, are in `5_signs.md`, section 8. That a room with dark energy needs a clock in it, and that all questions must be unchanged when clock and room are shifted together, is known: Chandrasekaran, Longo, Penington and Witten, [arXiv:2206.10780](https://arxiv.org/abs/2206.10780), *from a search summary and from memory*. We found no paper that says of the size of the edge what is said here, in one quick search.

Checks: `s6_t009_spots.py`, `s6_t011_two_sizes.py`, `s6_t027_what_drift_needs.py`, `s5_t033_a_clock_in_the_first_room.py`, `s5_t027_how_large.py`. Gemini's: `s6_toe_t010`, `s6_toe_t012`, `s6_toe_t030`.
