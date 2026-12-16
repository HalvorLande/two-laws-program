# One local Unit argument survives erasure

The [four-grant exercise](unary.rs) runs after the [function test](functional.md) and uses the original four-grant world only. It checks the ten earlier examples plus $S(*,*)$. The receiver gets one contextual expression per source, with one local variable. It can inspect the expression at a fresh neutral. This permission matters.

## Replay and results

Use the prerequisites in [the companion instructions](functional.md#replay). From the project root run

```powershell
./verification/paper1_two_regimes/companion/functional.ps1 -Repository 'C:/DEV/old atomic folders/atomic-m1-integrated'
```

The runner preserves the six earlier checks and pins four more SHA-256 hashes in the same fresh build directory.

| Output | SHA-256 |
|---|---|
| `unary-issuer.json` | `245445F5EA7948782F16C3F40D2DB10BE1CD9ABB13158AD31C71EBCCEFE630EB` |
| `unary/four.json` | `CEFCA9FE271840F841B801378D98D200F6C12CF321C270748172029FACED173A` |
| `unary/q.json` | `1560C28BD30631784DBE4BCB185FB2899674DF88FDC34DCC50EC029B43B7DD2F` |
| `unary/answers.json` | `B6BF2BE9BC2C8EB8BDB260A9B6A75E4372F5651B326DBC3FEC5F6020FF257E48` |

1. **Issue.** In $(z,S,x)$, encode the source mark as $w=R(*,x)$. Keep the point and $R$. Encode a call on already encoded arguments $a,b$ as $R(x,R(x,R(a,R(b,w))))$. The checker verifies the map sending $z$ to the point, $S$ to the constant point body and $x$ to the sole remaining variable. Only the resulting $q(x)$ expressions cross the cut as source-specific data.
2. **Read.** A fresh process reopens the four grants and the serialized expressions. Each read takes one expression with no source name, table number or expected result. It verifies stock typing at a fresh neutral and checks that stock normalization preserves the expression. The external reader normalizes and decodes it before choosing any late body. It verifies each of three backend substitutions with the old mark sent to the point. The late selector is either constant at a fresh $y$, plain or tagged as in [FixedNeutral](../../../proofs/agda/Wall1/FixedNeutral.agda), with $y$ as the new mark.
3. **Compare.** A separate process checks all 11 recovered expressions against the source normal forms, obtaining 10 distinct results. All 33 late answers agree with direct substitution modulo the external Unit conversion. Giving the reader only the point makes all encoded expressions contract to the point. For the mark code $R(*,*)$ the stock checker refuses equality to the point while the authenticated constructor transport succeeds.

Swapping the valid receipts for $*$ and $S(*,*)$ passes typing in each direction. With the late constant $y$, the former should answer $*$ and the latter $y$. Both exchanges fail the external comparison. This identifies a separate obligation to link a receipt to its source.

The driver supplies serialization, interpretation of the fresh parameter, the recursive contraction $R(a,*)\mapsto a$, decoding and the late assignments. The kernel checks the raw images and their types. It uses backend lambdas for contextual substitution. No public Functions or Sums grant is added to this world. The unrestricted theorem and its receiver assumptions are in [ContextualReceipt](../../../proofs/agda/Wall1/ContextualReceipt.agda) and [ReceiverCost](../../../proofs/agda/Wall1/ReceiverCost.md).
