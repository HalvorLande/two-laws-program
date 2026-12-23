# The three small conditions: (n), (a) and (p)

**Sprint 3, written in turn 17, frozen in turn 27. Opus 5.6.** With notes from turn 19. Attacked by Gemini in turn 18 and held.

Checks: `verification/probes_opus/s3_t017_small_conditions.py` (20/20) and `proofs/agda/Opus/S3_LooseWorlds.agda`. Names of steps are those of `1_chain.md`.

*Scores and lists of conditions on this page are those of its own turn. The final ones are in `1_chain.md`.*

| Condition | Carried | Now |
|---|---|---|
| **(n)** no closed world comes loose from a shrinking hole | 18b | **Falls.** Follows from contact, the settled whole and (E) |
| **(a)** a very long range looks like an endless one | 20 | **Falls,** at the same level of proof as step 7b (section 2, point 4) |
| **(p)** the charge has no far-reaching field | 9, 13, 20 | Says what the results are about, not how the world is. *Gemini agreed in turn 18* |

## 1. (n): a loose world has nothing to hide

> **Theorem.** A piece of the world that touches nothing takes no fact with it. As far as anyone in our room can ever ask, it has exactly one alternative.

**Proof.** Let a loose world *B* have *n* alternatives. A fact from a star that fell in can go with it in two ways only.

*Either B belongs to what can ever be asked in our room.* Look at the empty room.
1. Nothing is settled there but the room and the viewpoint **(E)**. So all *n* alternatives are alike, and the openness of *B* is log *n*.
2. The whole is settled *(0a)*. So whatever is open in *B* is shared with the rest.
3. *B* touches nothing, so it shares nothing *(2c)*.
4. So log *n* = 0. *(Agda: `one-state`)*

The number of alternatives does not depend on the state. **So it is one also after a star has fallen in.**

*Or B does not belong to it.* Then no fact that could be asked in our room has gone there, by "nothing is lost" (turn 5, *kept*).

In both cases the fact is still in the room *(Agda: `takes-none`)*. When the hole is gone, there is nothing else in the room with many hidden ways (turn 5, theorem 1). **So the fact is in the radiation.** ∎

**18b now has no condition of its own.**

### Why this did not work in turn 5
There I tried: "no viewpoint can compare us with the closed world, so the two share nothing". That proves too much, since no viewpoint can compare our room with what lies outside it either. **Now the reason is contact.** Our room touches what lies outside, along its edge. A loose world has no edge.

And there is a second trap. Things that do not touch *can* share a lot: a hole and its early radiation do. Contact is about the empty room. The proof uses it only there, and then carries over the *number* of alternatives, which is the same in every state.

### Countermodels
The script builds loose worlds with three alternatives in the only three ways there are. Each breaks exactly one thing.

| The loose world is | Breaks |
|---|---|
| paired with something outside the room | contact (2c) |
| open, with no partner | the settled whole (0a) |
| settled | (E) |

**Small errors do no harm.** In any settled whole, log *n* = (what *B* lacks from being open) + ½ (what it shares) *(Agda: `nearly`)*. If the two errors add up to less than one bit, then *n* is less than two. And *n* is a whole number, so it is one *(Agda: `whole-number`)*.

**It fits with the price of area.** A pocket that hangs by a neck shares no more than the links in the neck. In the script this is 2.8, 1.9, 1.0 and 0 bits for 3, 2, 1 and 0 links.

**Also for loose worlds that come and go.** If "no loose world" and "one loose world" are two alternatives, that is already one too many, and 2 bits would have to be shared without contact. So not even their number is a fact (Gemini, turn 18).

**What it would mean if it were wrong.** With two alternatives the radiation would stay open by one bit for ever. With 64, almost nothing about the star would be left (0.1 of 2 bits).

### What it says about closed worlds
Our own world as a whole is closed, and it is settled *(0a, 0b)*. That is the same statement: *what has no edge has one state.* A viewpoint inside sees plenty of openness all the same.

The same has been proposed on other grounds: McNamara and Vafa (2020) argue that closed worlds have only one state. How to square that with the rich world an inhabitant sees is debated right now. We take no side there. Our proof only speaks of what can be asked *here*.

## 2. (a): light with a finite range

Step 20 compares our world with one next door, where the electric force has a finite range *λ*. There a charge fits into a ball, and steps 9 and 13 apply. **(a)** said that nearby nothing changes when *λ* is large.

**1. The exact form.** Give light a finite range, and there is a third kind of wave. Let every charge carry its own field along. Then the world takes this form, for *any* matter with a conserved charge:

> world with range *λ* = usual world, with a slightly heavier light + free third waves + **(1/*λ*) × charge × third wave / *k***

"Slightly heavier" means *k*² + 1/*λ*² in place of *k*². The force between charges at rest is the usual one here, and the third wave does the rest.

There is a term like this for each wave length 1/*k*. Nothing is left out, and the electric force may be strong. The script checks it in a closed world with four places, six links and two moving charges: the energies agree to 13 digits.

**2. In a finite world the limit is smooth.** By 0c there are finitely many waves, and by 0b no wave of endless length. So the last term goes to zero with 1/*λ*. In the script the error is 3 × 10⁻², 8 × 10⁻³, 2 × 10⁻³, 5 × 10⁻⁴ for ranges 2, 4, 8, 16. It falls like 1/*λ*². *Nobody has constructed the usual theory in endless space.* That was the reason to keep (a) as a condition. In a finite world it is not needed.

**3. But that is not enough.** *Here is the countermodel.* Gravity with a mass also has a smooth limit in each finite room. Still, it jumps from ½ to ⅓ as soon as its range is shorter than the room. The limit is smooth only because the range is made longer than the room first. We need a range that is much *shorter* than the room, or the charge would not fit into it.

**4. So the size of the error counts, and it does not contain the room.** The coupling of the third wave is weaker than that of ordinary light by 1/(*kλ*), wave by wave. For a neutral pair the chance of making a third wave within a time *t* is

> 0.38 × *α* × (*t*/*λ*)²

The result is the same, within 0.2 %, for rooms from 30 to 30 000 and for finest scales from 1/30 to 1/300. For gravity with a mass the third wave couples *as strongly* as the others. That is the difference. **It comes from conserved charge:** a process that makes charge from nothing would die out when *λ* grows, and that would be a jump.

*This is the weak spot.* The formula is of first order in *α*. At every higher order the disturbance is also weaker by 1/(*kλ*)², as is well known, but I do not have a proof for all orders at once. Step 7b rests on the same kind of argument.

*Many faint waves at once* do not add up either. Gemini summed over all waves in turn 18. For an experiment of one metre and *λ* = 10¹³ metres, 9 × 10⁻²⁹ third waves are made. For a push that lasts for ever, their *number* does not fall with *λ*, but their total energy does. So (a) must speak of finite time, and it does.

**5. Our room is large enough.** With *λ* = 10¹³ metres and an experiment of one metre:

| Error | Size |
|---|---|
| Third wave | 7 × 10⁻²⁹ |
| Force between charges | 5 × 10⁻²⁷ |
| Curved room | 2 × 10⁻²⁷ |
| Price of an edge (the crude one from turn 11) | 1 × 10⁻¹³ |

A sign cannot change a little. So the Pauli principle carries over exactly. That matter and antimatter have equal masses carries over to about 10⁻¹³.

**The trick does not work for gravity itself,** as before. In a room with dark energy a tiny mass for gravity is not even allowed (Higuchi 1987, *from memory*).

## 3. (p): is it a condition?

**First I tried to break steps 9 and 13 without it.** What it costs to pack a charge into a ball of size *a* with *exactly* nothing outside, beyond the energy of the free charge:

> (*α*/2*λ*) (1 + *x*) e^(−*x*) / (*x* cosh *x* − sinh *x*), with *x* = *a*/*λ*

- For a ball as large as the range it is exactly *α*/*λ*. This is Gemini's value from Sprint 1.
- For a smaller ball it is 3*αλ*²/2*a*³.
- **For an endless range it is endless.** So the electron does not fit into any ball, at any cost *(Agda: `endless-only`)*. And in endless room it has endlessly many kinds of faint light around it. The proof of 9 and 13 really does fail there.

I found no world in which the *results* fail. So (p) is needed for the proof, not known to be needed for the truth.

**Together the three steps cover this:**

| What | Covered by |
|---|---|
| Things without a far-reaching field, apart from gravity (neutrons, atoms) | 9, 13 |
| Things with an electric field (electrons, protons) | 20, now without (a) |
| Things with a far-reaching field whose carriers are themselves charged | **Nothing.** The third wave does not fade there |

No thing of the last kind is known. Quarks and gluons are of that kind, but their field does not reach far.

**How I would count.** A condition says something about the world, and if it is false, a result is false. (p) is not like that. If it is false for some thing, steps 9 and 13 are still true, but say nothing about it. So it belongs in the statement: *"things whose far-reaching field, gravity aside, is at most electric".* This was not honest before, since electrons are the most important case and hung on (a). Now they are covered.

**But moving a sentence is not the same as proving it.** So I give both numbers. *Gemini's verdict in turn 18: the score is 17. Beside it stand 18, if (p) is counted, and 16, if (L) is read as an error bar.*

## 4. The new rows

| Id | Laws | Rests on | Conditions |
|---|---|---|---|
| 18b | 0a 2c | 18a hole kept C | (E) |
| 20 | 0b 0c | 9 13 P | |
| 9, 13 | | as before | (p), or in the statement |

| How one counts | Clauses | Conditions | Sum |
|---|---|---|---|
| (p) is a condition | 15 | 3: (E) (L) (p) | **18** |
| (p) belongs in the statement | 15 | 2: (E) (L) | **17** |

## 5. An independent route for the electron

D. Buchholz and J. Roberts (2013) look at electric charges from *inside the future of one viewpoint.* Faint light that was sent out before can never be caught there. So electrons that differ only in their faint light count as one kind. That is our 1a. They prove that each such charge has an opposite one, and that exchange gives a clear sign, + or −. **They need neither (p) nor (a).** But they do not prove which sign goes with which spin, nor that the masses are equal. *(A helper read most of the paper for me, but not all proofs.)* So this supports half of step 20 from another side.

## 6. Where it can break

1. **(n):** contact is taken to hold for what one can see, too, in the empty room. In a connected room, sharing falls off with distance. For something with no path to us I take it to be zero.
2. **(n):** *kept* holds as exactly as "all moments are alike" does.
3. **(a):** first order in *α*, see section 2, point 4.
4. **(a):** that the world next door holds together. In that world a hole could swallow a charge whose field nobody far away can see, and step 17 says that this cannot be exact. As in Sprint 1, we compare only nearby, without holes.
5. **(p):** the table in section 3 says nothing about forces that we do not know.

## References
- J. McNamara, C. Vafa, *Baby universes, holography, and the swampland*, [arXiv:2004.06738](https://arxiv.org/abs/2004.06738). From a search summary
- D. Buchholz, J. Roberts, *New light on infrared problems*, [arXiv:1304.2794](https://arxiv.org/abs/1304.2794). Read by a helper, except for some proofs and the conclusions
- On the third wave that fades: [arXiv:1902.06400](https://arxiv.org/abs/1902.06400). That it does not fade when the carriers are charged: [arXiv:1205.6095](https://arxiv.org/abs/1205.6095). From search summaries
- H. van Dam, M. Veltman (1970), V. Zakharov (1970), A. Higuchi (1987). **From memory**
