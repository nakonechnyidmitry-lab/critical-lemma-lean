# Critical HLS and Stein–Weiss inequalities · Lean 4 verification

**Local snapshot of 26 December 2026** · Dmitry Nakonechnyi, Faculty of Computational Mathematics and Cybernetics, Lomonosov Moscow State University

**[PROVED]** [Theorem 3(ii)](HlsLean/Foundations/ParityStrengthenings.lean#L1630-L1701) now gives strong convergence of both normalized potentials in physical space, in addition to the cylindrical limits. For the same subsequence, centers and dilations, the new conclusions are

$$
\|\operatorname{radial}(a_i,u_i)-\operatorname{radial}(a_*,u_*)\|_{L^{P_i+1}(\mathbb R^n)}\longrightarrow 0,\qquad
\|\operatorname{radial}(b_i,v_i)-\operatorname{radial}(b_*,v_*)\|_{L^{Q_i+1}(\mathbb R^n)}\longrightarrow 0.
$$

Both limits use `eLpNorm` in `ℝ≥0∞`. In log radius the first difference becomes $u_i(t)-e^{(a_i-a_*)t}u_*(t)$, with the analogous correction for the second slot. The [proof](HlsLean/Foundations/ParityStrengthenings.lean#L1224-L1410) takes the singleton case of the spherical tail estimates underlying Proposition 2, bounds the correction by an integrable exponential after raising it to the moving power, and applies dominated convergence, the triangle inequality and polar integration. No extra hypotheses or further subsequence are needed.

**[COMPUTATIONALLY VERIFIED]** All 85 public theorem types passed both checks in [SpecCheck](HlsLean/SpecCheck.lean). The reference statements are explicit over the two PureBare dictionaries. The checks enforce 85 pairs, unique names on both sides, complete coverage of the public theorem inventory, explicit `@` elaboration, matching universe parameters and kernel definitional equality. Shared definitions still need mathematical review if edited.

## Environment and build

Lean `4.34.0-rc2` (`6a10ac8c22beadecabdbb0919c2b50214762f91d`), Lake `5.0.0-src+6a10ac8`, Mathlib `v4.34.0-rc2` (`85e3a25e006c35636f0e53b0e9296caca2685bc0`). All nine package HEADs matched `lake-manifest.json`. The project has 86 Lean files with 193,863 LF characters.

The [reproduction commands](README.md#independent-verification) run from the package root. This run used Ubuntu under WSL, 8.7 GiB of RAM, `LEAN_NUM_THREADS=2` and `taskset -c 0-3` for all Lean and Lake calls. The build was incremental with cached dependencies. The four stages below rebuilt the two edited foundation modules, their dependents and all five requested entry objects. The full target completed 3,920 jobs with zero warnings. Times are wall seconds from GNU time. Some kernel replays overlapped other checks.

| Command after the CPU prefix | Exit | Seconds |
|---|---:|---:|
| `lake build HlsLean.Foundations.FunkHeckeLiebCounterexample` | 0 | 42.17 |
| `lake build HlsLean.Foundations.ParityStrengthenings` | 0 | 46.60 |
| `lake build HlsLean.AxiomAuditAll` | 0 | 79.38 |
| `lake build HlsLean` | 0 | 28.36 |

## Strict entry checks

Each input ran separately under `taskset -c 0-3 lake env lean -DautoImplicit=false -DwarningAsError=true`. All seven passed with zero warnings in 86.86 seconds summed across the seven invocations.

| Input | Exit | Seconds |
|---|---:|---:|
| `HlsLean/PureBareDefinitions.lean` | 0 | 10.19 |
| `HlsLean/PureBareThm5Defs.lean` | 0 | 3.52 |
| `HlsLean/Main.lean` | 0 | 32.17 |
| `HlsLean/AxiomAuditAll.lean` | 0 | 7.01 |
| `HlsLean/SpecCheck.lean` | 0 | 22.27 |
| `HlsLean/Verify.lean` | 0 | 9.61 |
| `examples/UnequalPair.lean` | 0 | 2.09 |

The four additional import roots `Scout1.lean` through `Scout4.lean` also passed the same strict command with exit 0 in 1.70, 1.62, 1.70, 2.00 seconds respectively. The lexical and inventory cross-check took 0.54 seconds. It found zero code occurrences of `sorry`, `sorryAx`, `admit`, axiom declarations, `native_decide`, `unsafe`, `implemented_by`, `extern` or `partial` after excluding comments, string literals and `#print axioms` directives.

## Kernel replay

| Command after the CPU prefix | Exit | Seconds |
|---|---:|---:|
| `lake env leanchecker --fresh HlsLean.Main` | 0 | 720.27 |
| `lake env leanchecker --fresh HlsLean.AxiomAuditAll` | 0 | 711.34 |
| `lake env leanchecker --fresh HlsLean.SpecCheck` | 0 | 713.74 |

The replay targets retained the SHA-256 digests recorded below. The result for each replay is its process exit status. The first two entry objects were built in the `HlsLean.AxiomAuditAll` stage and retained their hashes through the final build.

## Type, dependency and axiom checks

`Verify` printed all 85 axiom lists and traversed types, bodies and recursor rules. A missing transitive dependency now raises an error naming the node.

```text
PASS Main theorems=85 exactCopies=67 conformalMatches=5 thm5=5 typeLeaks=0
baseImports=4537 thm5Imports=4538 baseProjectImports=0 thm5ProjectImports=1
headers=77 mainImports=5454 legacyEquiv=0
typeSymbols=1211 dictionaryUsed=209 fullSymbols=1996 dictionarySize=327
loadedHLS=58 otherProjectModules=19 importedDecls=17351 auditDecls=52
localAxioms=0 forbiddenAxioms=0 placeholders=0 allowedPostulates=[propext, Classical.choice, Quot.sound]
PASS SpecCheck kernelIsDefEq checked=85/85
PASS Verify independentRawWalk theorems=85 visited=76747 axioms=[propext, Classical.choice, Quot.sound] unsafe=0 sorry=0
'Reader.orbit' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Negative controls and comparison with the prior audit

Each mutation used an isolated copy in `/tmp/hls_fix_mut/`. Both altered `Main` files compiled under the strict flags and produced distinct `.olean` files. `lean --deps` confirmed the selected object. The unmodified `SpecCheck.lean` rejected each mutation twice, at the explicit application and at `Kernel.isDefEqGuarded`.

| Change to Theorem 3(ii) | Main exit / seconds | SpecCheck exit / seconds |
|---|---:|---:|
| Add `(_blocked : False)` to `theorem_3ii_strip_and_compactness` | 0 / 32.13 | 1 / 23.20 |
| Project out both physical norms from `pure_theorem_3ii_strong_varying_Lp` while keeping the cylindrical limits | 0 / 41.39 | 1 / 24.02 |

Four further controls exercised the guard conditions. Each failed for the intended reason.

| Isolated edit | Exit | Seconds |
|---|---:|---:|
| Delete a reference pair, leaving 84 | 1 | 22.96 |
| Duplicate a reference name only | 1 | 22.85 |
| Duplicate a target name only | 1 | 22.04 |
| Insert a missing name on the dependency stack in `Verify` | 1 | 2.41 |

The third audit’s `Compare.lean` was run against its previous `Main.olean` (SHA-256 `652aa0c7a3a0ab60c0b03c6538c22c50246388182b81b13ee3e2197fad0445f3`). With the expected difference set to the strengthened theorem, the comparison passed in 13.42 seconds. All 85 current proof terms checked in the current environment. Of the 85 types, 82 matched as raw expressions and 84 matched by universe parameters and kernel definitional equality. The sole type change was `pure_theorem_3ii_strong_varying_Lp`. For the mutation dropping the physical norms, the unchanged comparison passed for 85/85 types in 17.16 seconds. Thus the second mutation recovers the previous public signature.

## SHA-256 of rebuilt objects

These hashes identify local build products. They are outside the source manifest.

```text
8acf7e23712d6b9b233aa66154c32c1899d4f97c35fea7fb1f6dab27f398ad21  .lake/build/lib/lean/HlsLean/AxiomAuditAll.olean
25c45fa2677497378bc73a2773cfa30bf9b5cb521267cd62617dedb0c2237bde  .lake/build/lib/lean/HlsLean/Foundations/FinalPolishA.olean
52a5708e344d5ffd855d54f7590b538e949b37515c5be2168c1a36c6136e2c4a  .lake/build/lib/lean/HlsLean/Foundations/FinalPolishB.olean
83dad89d812cbe8cbe21e69c19e0cc1183138cc090d6909ccbce76f6a3924f10  .lake/build/lib/lean/HlsLean/Foundations/FunkHeckeLiebCounterexample.olean
bf53eb6dca6037a0697a2983829cbcca21c8d992f1a701518593a4a449885165  .lake/build/lib/lean/HlsLean/Foundations/ParityStrengthenings.olean
e65819947b4fff23bbbfc7c0550f48d141c9c78d02969e73d5caf15a9fc3ab83  .lake/build/lib/lean/HlsLean/Main.olean
0dc225660c4a75f9462343c53e6e9eb3e1183d746d7afe7c22f20dff174767c1  .lake/build/lib/lean/HlsLean/SpecCheck.olean
d4bb55c00618f4a00d35d19fb123c837cd980bd4330ebfeab73342a1938f3b53  .lake/build/lib/lean/HlsLean/Verify.olean
93f0a3d8773c8e22f75cd8fe9247d070c1943fc8e0b84433fbeb01041e4259cc  .lake/build/lib/lean/HlsLean.olean
```

## SHA-256 input manifest

The first block covers 86 Lean sources plus `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`. The SHA-256 of the 89 sorted lines in GNU format (two spaces, relative paths, LF including the final newline) is `e780af1fb4fae4dc053f6370894f100c86717eabf2402be8e128ac6e381719b7`. The second block covers the README and 11 notice files. This summary itself is excluded to avoid a self-reference.

Verify the 101 files from the package root with

```bash
awk '/^```sha256$/ { data=1; next } /^```$/ { data=0 } data' VERIFICATION_SUMMARY.md | sha256sum --check --strict -
```

```sha256
fd71336057109e662abdb41c93cc89cbfb15f4ebb48255ea370b29aab286d14c  HlsLean/AxiomAuditAll.lean
7f1a646a9db0a65e6dd999743304806e427044a59d08f40fa804d929228993f6  HlsLean/BareDefinitions.lean
2ea6a7a6f6246520c0b06bd3be673513e78f0b5e60d1256a13aa60db7c86ca65  HlsLean/Foundations/BareBridge.lean
1aef14964e49927a39fce104dd4075324ecaff968411a0960037b25b4fa26d3c  HlsLean/Foundations/BareSurfaceExtras.lean
d2874af8a449042d2881ea315b96d3c38e037a3c748bda73a63792223c68adf7  HlsLean/Foundations/ChartEstimates.lean
49d977ea37689aabb6c0202ba2bfd953850e7241ec85ddd305278460f86df2b2  HlsLean/Foundations/ComplexExtension.lean
6eb33a7d3244674aca1282268d787dcb94a7dc15051939954b8e996897688679  HlsLean/Foundations/ConformalAndEndpointLimit.lean
4c55fb5a8be1643a50c2f2526eebb2def0b081b5cbbfe0e903982de7e0498e80  HlsLean/Foundations/ConformalHessianFourSquares.lean
70e9c485e540c28e5c4cc4d324cf03997cec9b4b11bd6f6ee930792c509394bd  HlsLean/Foundations/ConformalPureSurface.lean
e3ee72470aa12bbdf49ccd7e4306f490c05d727404fe59730a7ecec4a4a5fb43  HlsLean/Foundations/EdgeExtraction.lean
9a5508e2d2250a0a89ee455dccc7aa9011a7ec871e3cf1fbfd976ef9bd3bf9da  HlsLean/Foundations/FinalPolishA.lean
e41cb15974f9879924ddfdd220d921f74ea44fdc59ee04221dcc934b13bcbe9e  HlsLean/Foundations/FinalPolishB.lean
1428ea31d98c515d55a11fcc612ea00df37f50fb1bf13d0727b14000dfc5d5ee  HlsLean/Foundations/FunkHeckeLiebCounterexample.lean
eda246e4c55323b52df17165412a6fa2b38d101673af519e7c91963290bfe901  HlsLean/Foundations/HLSBound.lean
2a0a1c503215efba98c816489a54f06603a56e49d3679e5a52e2eabd507a4170  HlsLean/Foundations/HighOrderGlobalUniqueness.lean
05a425cb1e0602c802426c7ad45e02923c92dc951b1140f071885783c162b179  HlsLean/Foundations/HighOrderTwoSlotStability.lean
5dc8cebd5402d184cfe7ad78dd6e5c17bf450eaf1de44deb5927657e769055ec  HlsLean/Foundations/LeftEdgeGap.lean
de7bc82668c311ebc6ac09c33aba1401aa8b5251edb23be8501f3602b9484340  HlsLean/Foundations/LiebExistence.lean
45cc0247f6e1f84ac87dac327a15ed26a4b9d87fd698f80ffdb7c18de346fd7a  HlsLean/Foundations/LocalBianchiEgnell.lean
2f3dbf28b7312914d099ea46e24dd55580ad89508728f22141a39b997e881165  HlsLean/Foundations/MainUpgrades.lean
e64551540d8e551c631a95b65ce58e3a8bb52c9f0161ce7877517b96fb064b55  HlsLean/Foundations/MorseCompactness.lean
fc3630e1c803e49524c64e1a54cc64f7972c8e8b1853580263867a4b7d49a4b4  HlsLean/Foundations/MovingPlanesReg.lean
8b6e55dc6653b788e842d4324e49a9055c41f7ffcfc37d16ae63747dfd2ecb0b  HlsLean/Foundations/OperatorCompactness.lean
f5d44b228cc99715c5949db05c3a71737357176e815dd646458ab02cd52439a7  HlsLean/Foundations/PaperPropositionsPart1.lean
f60e8a720f0417ed7bf5610c2026ad1ced97c5f54bfc1b748f7cef9848b6c5a4  HlsLean/Foundations/PaperPropositionsPart2.lean
5c40e5cf0e94f0af7ad84e1ceee1912b38f2336295f67e7bb84ced6791d8cb88  HlsLean/Foundations/ParityStrengthenings.lean
06d3ff100753ad4b3165bb282e8a17ef14b0eeb428a1c4ca15773c2564f7102b  HlsLean/Foundations/PowerSharpnessAllOrders.lean
1a105f45c3c725f333631bb4724e5afdf06d3891bd2a1cf58c79df41a7b42879  HlsLean/Foundations/PowerSharpnessHLS.lean
5544d9d5a4e81b6d1c9eb788919400eee8d9b167ccca5bf1a8bd672c85c9a733  HlsLean/Foundations/PureBareCoreEquiv.lean
6ee5a7ca4d184dbdf5197643960330ae69c629f6e33a30da0be74dbaf6ff5e78  HlsLean/Foundations/PureBareThm5Equiv.lean
a23f384aa6be06c5c2f165dd0d92643e7178311faf6d9b261c56c576a10cacd0  HlsLean/Foundations/RieszRearrangement.lean
26ca34c66f478adc29bfffaceadffe5c86b9e3dd16ee2dd4b66dceef149a2123  HlsLean/Foundations/SecantSpectrum.lean
6b90347e9648d4bec2e8839455a959b9c827920e338bfd522c8e1024ae75ff27  HlsLean/Foundations/SmallWeightAndStrip.lean
20f78354be7c35ec57ee23f23abc6cc50562286194528ed05c19dfa90b576d44  HlsLean/Foundations/SmoothAnalyticHessian.lean
ad49eff6c752aaf6f8c0ccd1cf3f7725a8be594f6b70d4c412c37e64bd11bf7e  HlsLean/Foundations/SmoothDependence.lean
f80596c5b2dc0ed42ef471d9acffc96fde3ba7cfac13e67042f2dc261a98d900  HlsLean/Foundations/StabilityFull.lean
2caff42bd0cbcc003fc763c193a4740e97e5cf77e0a543462e60069c6e8b4e76  HlsLean/Foundations/SublinearChartBridge.lean
080d628ab95ddaf9f15e66bbdb891725612325495645e6974474e84bb029a470  HlsLean/Foundations/TailsAndChart.lean
f9e16ade6f97527219f65d4901415fb23ab0d3790ab5e4b48bf9ae5317aac452  HlsLean/Foundations/Theorem2FullSpectrum.lean
b58badfc5f2e86e8392bb774d17ce97aa27ee68f1412eee46a5d0761388ed524  HlsLean/Foundations/Theorem3iiStripCompletion.lean
4b9d4067afe2e1f6fdd6f337a43f13722cfea40f418550a9d22c81288bc3fb96  HlsLean/Foundations/Theorem5LimitsCompletion.lean
ce6576712bb70636c62e83233e607db1e4284eb899b87545faf32ec883c50d3a  HlsLean/Foundations/Theorem6IFTCompletion.lean
2ec7b5c2cc46086780f0ecfb2441deabcdff289746d56502673215739492b8e3  HlsLean/Foundations/Thm5PureAngularRate.lean
77d3df984b2f2dd8d63f20411ebe9c905b63573446c0bffa7abfa5bef246f7e5  HlsLean/Foundations/Thm5PureConformal.lean
598a910f83bb958ed129814addb59c313d31848dafb9ad0a27a6950045a7f8cf  HlsLean/Foundations/Thm5PureGlobalSlope.lean
512cd3aaae735bf1f628ce96ae1fccdd30322b6191575762bc654990e284a7af  HlsLean/Foundations/Thm5PureLocalSlope.lean
39ee72b1071413036a36dcb8702077c0545d30b9aa693dc4f9f6e28bca8df36a  HlsLean/Foundations/Thm5PurePhysicalLimits.lean
57433f0df9c710bb01612ed96b4911c49363956dfbc2ae3a6dc740cb0c87ed5f  HlsLean/Foundations/TwoSlotStability.lean
4384c0c9aced05784b90d1dca6d183547af06db55c6e118c60e688b321ae134f  HlsLean/Foundations/UnconditionalPath.lean
a86d7a0e6bcf46f2152615a7a9973bf7b9f774a82c188c2895e653baa3f4eff8  HlsLean/Foundations/UnweightedCentering.lean
d4e56d72ad16711532840f341da905ba95280f685f5af309f7efb5dacc8902cc  HlsLean/GlobalUniqueness.lean
fea87e1340b69888be4b2bd64e0e9d044bbc62597552c2b1e7ddbdadaaa65058  HlsLean/HardyIsometry.lean
373acb0422199957a0ab44665a70278b1063f3bee5616489a53e1a19ee5f6ddb  HlsLean/Main.lean
22e6b1418c455c402c79287e3f2fc1573baeebe718ddf593d2058a2eb9217a2d  HlsLean/OddReflection.lean
04b81ec88f1947fd5559f08494482d960d722fbe39c134bb165051850fc79c3e  HlsLean/PureBareDefinitions.lean
942a827a8d4e2120bc2c1100206d58c5749b3a45121214d45d56b231bcaf2bed  HlsLean/PureBareThm5Defs.lean
8f5d138decfc0442958e9ed0963633b8cd44e5d74694ab1cd1efc80836e8b41a  HlsLean/RieszSubharmonic.lean
b91b30fd33e640abe9359b876c689c589261adc5fbbcc5236dc357f166c41704  HlsLean/SecantTheoremB.lean
f0d738b5a549ae9bbb72fb54ff50fd98b390bc6e7c61f38ddf3d87ee7e0e5d2a  HlsLean/SpecCheck.lean
6c0d27ba6fee3a5f867a6b3f3cf7797651574ae60c0daa6c3ca48dd5a0b0e7f6  HlsLean/StabilityAndSW.lean
301ae583701f899b7e35507a18928e8590774590d2737a6f40d6af2513697e31  HlsLean/Verify.lean
f9d01a677c29de52e88a1a78c035cec27706137cfa091b990efa484f88787d7d  HlsLean.lean
9cb0ba4ae4b589a61d0fbf9fe4ed4d05339e9765bc53a53f2c476224a7fd94b7  Scout1/Track1Ready.lean
52cd7a13515f2b6686ee1ffadeabf8fa7492e5207ca862f0813960eb003d7c55  Scout1.lean
bf6cbdcdd410f093f353d4f9eeebc1c0884d700f711b1b719960476eeec772d6  Scout2/ConcentrationCompactness.lean
7a7e9d4f76b8351bc9688eccb0ce0611b2189d121d16df9dc3a7f4adc1046691  Scout2/LiebExistence.lean
7853ac078e1a864998b69ee62decba4ea3d6b8f5ba5a673c904e760f1064c406  Scout2/RieszRearrangement.lean
7bdca57f6f9d26e333b923463c1fc70fa0398ee23b0710198fba68d0ac427327  Scout2.lean
5267f78cd58b1bd1909e192d112cac136bd0da5978081e249181df670fb32bf8  Scout3/Bridges.lean
0f6c0e80940a48dfec4bd30e57a27504e21322332e7d32795cbc805545a2e4ef  Scout3/Integration.lean
c2fb0f10dc97a3135736fab7e3a09ec060facf2561d95bf522004521001c3b8d  Scout3/MinMax.lean
62201274bfea935e24882122be7ebc43d57d07f66fc5cc766fea49abffd9ccfc  Scout3/NormPower.lean
598da32ebc222f844c215af0b41486a044fa423518b163252e556f6c14ddd9ca  Scout3/OrderedSVD.lean
4232599706625f0941fa534d375409e9e6b64b215ad0093c9593fc071765300c  Scout3/PdeAdjoint.lean
369cc53c154b933455a6643fd470a6e243eaeba0fc8fda0f4d6d50b7bc35339c  Scout3/PdeSpectral.lean
0bda9dd67e57efed9a33a8a26d0f1c0ab16f6e7d229dd1a3fc103753de106ab5  Scout3/PhysParam.lean
1a3246f4576208de5b397b850b836d7731c8ab519be9491ef6d9eea9ad05778a  Scout3/Plane.lean
b29a169d47d60c287fa8f6df7793a699a70cf6ad794eab7ed89280afd1c9c728  Scout3/RealKernel.lean
4caf394c3d1aba58237eb8a8a7b2c9f25f0fc3efa8a0c1d1252cc248fbbb5a75  Scout3/RieszKolmogorov.lean
cb0a3720933c0965840f419c8f6569b5acc1a4c9cb56d770b8a7993f78dc118d  Scout3.lean
6fba580cab3655c251ab69e76606a3c9f993f78948b3e6ea1b6cfcedad138337  Scout4/Scout4.lean
34f1c63572ea8f265b1e3684a8cea4e6a51f206c5b88d40146016f6bc88e624f  Scout4/Scout4Bridges.lean
bb50514efd4c5d120bc6dd0fe35de7e36c3e7ceba75228aa1f221ef43595a12f  Scout4/Scout4Clarkson.lean
11d884fa88faf51668b7d285f107d8344ca8ab79885d80140046dcc6dcbec759  Scout4/Scout4Fractional.lean
c3ad5b05cc0c83dda4d39dd8c166abd1f6054da9fac030a0b3946a2d789fc9a9  Scout4.lean
1f5c8908bd60f21f2c627d6343bb625c78c9d910dfe8644abbcf2e874ca14fb1  examples/UnequalPair.lean
2fb8c0343bc8765c5b8abe3d234ad625aeba0a5fbabfd7e5ed502d0681fdb05a  lake-manifest.json
825b714bbac0091a10a5c9d152c4225676432439f72dd424e67243874e929f0e  lakefile.toml
8190e75a201741065fe508b28955dd64dd72d090babe5f70ce6848879d68ae88  lean-toolchain
```

### Documentation and notices

```sha256
b6365b2ec288882005880c9f567b76118231ed4550045d58486ed0db5444b544  README.md
58d1e17ffe5109a7ae296caafcadfdbe6a7d176f0bc4ab01e12a689b0499d8bd  notices/Scout1-Apache-2.0.txt
7179683e8000e6bdc9bbc60d85edf0a4ac8e76f951857f54fcb775d5886f1309  notices/Scout2-CC0.txt
c6596eb7be8581c18be736c846fb9173b69eccf6ef94c5135893ec56bd92ba08  notices/Scout2-LICENSE
47a74e02a7b2de518fbbd232d2c1dcecdc564c1049ab59a25b5c8f516dc7d336  notices/Scout2-NOTICE
b40930bbcf80744c86c46a12bc9da056641d722716c378f5659b9e555ef833e1  notices/Scout3-LICENSE
47a74e02a7b2de518fbbd232d2c1dcecdc564c1049ab59a25b5c8f516dc7d336  notices/Scout3-PDEAtlas-NOTICE
d7794b1b3ae278b2ca2d4e2e92a611ac14f9c4caf3b01c46647c6c6c9225b932  notices/Scout3-autoip-NOTICE
bc469107140a2a952d15698de75f631d938bacd2c3dc05b39a4538f48c41a5a9  notices/Scout3-stratonovich-ham-second-moment-lean-NOTICE.md
0cbf6720e574b792097d1ffe5c9787a6670e63404aaed89017515e2717531578  notices/Scout3-tengoku-NOTICE
b40930bbcf80744c86c46a12bc9da056641d722716c378f5659b9e555ef833e1  notices/Scout4-LICENSE
80e8cd9c6151a5875f1690f7bd8fbb6d3eaba7b3680e93ee6c927083d4e62280  notices/Scout4-NOTICE
```
