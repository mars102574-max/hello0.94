import Opt.Stage3EndToEndKernel

/-!
# Pure-`Init` 96-Bit Wide-Lane Graham–Vaaler Stage-3 Kernel (`Opt/Stage3BandlimitedKernel.lean`)

Directly reuses the proven 96-bit wide-lane arithmetic engine (`Stage3EndToEndKernel.VerifiedBatch`)
to evaluate the **Chirre–Helfgott / Graham–Vaaler zero-tail explicit formula** (`-gvBoxSumM`,
`+gvBoxSumm`) and the **`1/γ`-weighted midpoint discretization error** (`gvMidErrConstWeighted`)
at production `10¹⁹` cutoff **`H = 3.15 × 10¹⁰`** in pure `Init`:

1. **Exact Pure-`Nat` `gvMidErrConstWeighted` Verifier (`checkGVMidErrWeightedRatQ30`, `checkGVMidErrBrackets800`)**:
   Computes a conservative integer upper bound in `Q30` on `gvMidErrConstWeighted H boxes Tmax`
   for arbitrary-denominator wide boxes `(a, b) / den` or Q80 `Bracket`s.
2. **Exact Pure-`Nat` Graham–Vaaler `Q30` Coefficient Verifier (`checkGVCoeffs300`)**:
   Verifies all `300` active complex Graham–Vaaler weights `-K_M^+(1/2 + iγ)` and `+K_m^+(1/2 + iγ)`
   in `Q30` against `(1/2 - iγ) / (1/4 + γ²) ± O(1/H)` using ONLY division-free integer multiplies.
3. **96-Bit Wide-Lane Batched Dyadic Evaluator (`verifyGVBatch`)**:
   Evaluates BOTH `-gvBoxSumM` and `+gvBoxSumm` simultaneously across `2^l` (`l = 10`, `1,024`)
   dyadic intervals of `log x` in ONE 96-bit GMP packed pass, with pure-`Init` soundness theorem
   `verifyGVBatch_sound` (`[propext]` ONLY!).
4. **Live `decide +kernel` + `leanchecker` Production `10¹⁸..10¹⁹` Benchmark**:
   Verifies `8,192` dyadic leaves (`8` slices × `1,024` leaves packed per batch!) covering the entire
   decade `x ∈ [10¹⁸, 10¹⁹]` (`log x ∈ [5305/128, 5601/128] ⊃ [log 10¹⁸, log 10¹⁹]`) for the `300`
   active real zeros of `Prefix1184` at `H = 3.15 × 10¹⁰` (`max(-gvBoxSumM) + lip ≤ 0.76`,
   `max(+gvBoxSumm) + lip ≤ 0.76`), plus `gvMidErrConstWeighted` on all `800` zeros of `Prefix1184`.

ZERO Mathlib imports, ZERO `sorry`, ZERO custom `axiom`, ZERO `native_decide`.
-/

namespace Buthe.Opt.Stage3BandlimitedKernel

open Buthe.StageTwo.Opt.OSKernel
open Buthe.StageTwo Buthe.StageTwo.WindowCertificate
open Buthe.Opt.Stage3EndToEndKernel
open Buthe.Opt.Stage3EndToEndKernel.VerifiedBatch

set_option maxRecDepth 262144
set_option maxHeartbeats 0

/-! ### 1. Pure-`Nat` `1/γ`-Weighted Midpoint Error Accumulator (`Q30`) -/

/-- Conservative `Q30` integer upper bound on `2 * r * gvBoxLipWeight H Tmax b` for a single box
    `[loNum/den, hiNum/den]` (`den ≥ 1`, `loNum ≥ den`, `H ≥ 1`, `Tmax ≤ tMaxNum`). -/
@[inline] def gvBoxWeightedErrQ30 (H tMaxNum den loNum hiNum : Nat) : Nat :=
  let wNum := Nat.sub hiNum loNum
  let t1 := Nat.add (Nat.div (Nat.shiftLeft (Nat.mul (Nat.mul wNum tMaxNum) 2) 30) loNum) 1
  let t2 := Nat.add (Nat.div (Nat.shiftLeft (Nat.mul (Nat.mul wNum tMaxNum) 2) 30) (Nat.mul den H)) 1
  let t3 := Nat.add (Nat.div (Nat.shiftLeft (Nat.mul (Nat.mul wNum den) 4) 30) (Nat.mul loNum loNum)) 1
  let t4 := Nat.add (Nat.div (Nat.shiftLeft (Nat.mul wNum 200) 30) (Nat.mul den (Nat.mul H H))) 1
  Nat.add (Nat.add t1 t2) (Nat.add t3 t4)

def sumGVMidErrRatAux (H tMaxNum den : Nat) : List (Nat × Nat) → Nat → Option Nat
  | [], acc => some acc
  | (a, b) :: rest, acc =>
    if Nat.blt a den || Nat.blt b a then none
    else sumGVMidErrRatAux H tMaxNum den rest (Nat.add acc (gvBoxWeightedErrQ30 H tMaxNum den a b))

/-- Check that `gvMidErrConstWeighted H boxes tMaxNum ≤ limQ30 / 2^30` for wide boxes `(a, b)/den`.
    **Note on per-row Q30 rounding floor**: each row incurs `+4` Q30 rounding units (1 per term in
    `gvBoxWeightedErrQ30`), so `checkGVMidErrWeightedRatQ30` enforces `4 * boxes.length ≤ limQ30`.
    For large tables (`> 10⁶` zeros, e.g. `107B` zeros up to `3.15 × 10¹⁰`), NEVER pass individual
    zero rows directly here — instead validate rows per height band via `checkMidErrBandRows` and
    pass ONLY the compact list of band virtual-box summaries (e.g. `topBands96`, 96 rows → 384 divs)! -/
def checkGVMidErrWeightedRatQ30 (H tMaxNum den limQ30 : Nat) (boxes : List (Nat × Nat)) : Bool :=
  if Nat.beq H 0 || Nat.beq den 0 then false
  else
    match sumGVMidErrRatAux H tMaxNum den boxes 0 with
    | none => false
    | some s => Nat.ble s limQ30

/-- Pure-`Nat` height-band row validator: checks that every `(a, b) ∈ rows` satisfies
    `base ≤ a ≤ b` and `b - a ≤ width`, while counting rows to ensure `rows.length ≤ count`. -/
def checkMidErrBandRowsAux (base width : Nat) : List (Nat × Nat) → Nat → Bool
  | [], _ => true
  | (a, b) :: rest, rem =>
    match rem with
    | 0 => false
    | rem' + 1 =>
      if Nat.ble base a && Nat.ble a b && Nat.ble (Nat.sub b a) width then
        checkMidErrBandRowsAux base width rest rem'
      else false

def checkMidErrBandRows (den base width count : Nat) (rows : List (Nat × Nat)) : Bool :=
  if Nat.ble den base then checkMidErrBandRowsAux base width rows count else false

/-- 96 geometric height-band virtual summaries covering `[14, 3.15 × 10¹⁰]` at denominator
    `den = 2^20 = 1,048,576`, max raw box width `W = 4` (half-width `≤ 2⁻¹⁹`), with each virtual
    box `(A, A + count * W)` accounting for `N(b) - N(a)` zeros (`106,962,364,010` total).
    Virtual boxes are ONLY used to upper-bound `gvMidErrConstWeighted`; real zero boxes are
    retained unmodified for `ValidWideZeroList` and oscillatory summation!
    (Rescaling all endpoints by `s ≥ 1`, e.g. `s = 2^60` for Q80, preserves the exact same bound.) -/
def topBands96 : List (Nat × Nat) := [
  (14680060, 14680064), (18874364, 18874368), (24117244, 24117248), (30408700, 30408708),
  (38797308, 38797320), (49283068, 49283084), (61865980, 61866004), (77594620, 77594652),
  (97517564, 97517608), (122683388, 122683444), (154140668, 154140744), (192937980, 192938084),
  (241172476, 241172616), (301989884, 301990064), (377487356, 377487592), (471859196, 471859512),
  (590348284, 590348696), (738197500, 738198044), (922746876, 922747584), (1153433596, 1153434520),
  (1441791996, 1441793204), (1802502140, 1802503704), (2253389820, 2253391860), (2817523708, 2817526348),
  (3522166780, 3522170200), (4402970620, 4402975048), (5503975420, 5503981140), (6880755708, 6880763092),
  (8601468924, 8601478440), (10752098300, 10752110564), (13440647164, 13440662952), (16801333244, 16801353544),
  (21001928700, 21001954788), (26253197308, 26253230808), (32817283068, 32817326052), (41022390268, 41022445388),
  (51278512124, 51278582760), (64098402300, 64098492776), (80123789308, 80123905104), (100154736636, 100154884776),
  (125193682940, 125193872356), (156492627964, 156492870036), (195616047100, 195616356312), (244520583164, 244520977968),
  (305651515388, 305652019236), (382064394236, 382065036992), (477581279228, 477582098852), (596977385468, 596978430216),
  (746222256124, 746223587328), (932778606588, 932780302188), (1165973520380, 1165975679368), (1457467162620, 1457469910720),
  (1821834739708, 1821838236548), (2277294211068, 2277298659240), (2846618550268, 2846624206888), (3558273449980, 3558280641280),
  (4447842336764, 4447851476532), (5559803707388, 5559815320408), (6949755158524, 6949769910172), (8687194210300, 8687212944092),
  (10858993287164, 10859017072188), (13573741871100, 13573772062120), (16967178125308, 16967216438740), (21208973180924, 21209021791044),
  (26511217262588, 26511278923152), (33139021840380, 33139100038476), (41423777824764, 41423876975380), (51779723067388, 51779848759380),
  (64724653834236, 64724813141404), (80905817292796, 80906019166964), (101132271615996, 101132527383976), (126415340044284, 126415664035840),
  (158019175317500, 158019585658932), (197523969933308, 197524489550072), (246904963203068, 246905621086480), (308631204528124, 308632037335480),
  (385789006446588, 385790060522136), (482236258320380, 482237592247752), (602795323424764, 602797011250160), (753494154805244, 753496290107200),
  (941867693768700, 941870394796440), (1177334617997308, 1177338034157320), (1471668272758780, 1471672592802980), (1839585341472764, 1839590803833240),
  (2299481677627388, 2299488583459528), (2874352097820668, 2874360827462760), (3592940122275836, 3592951156018348), (4491175153106940, 4491189097397460),
  (5613968941907964, 5613986562411592), (7017461178171388, 7017483441476496), (8771826472714236, 8771854598940116), (10964783091154940, 10964818620305392),
  (13705978864205820, 13706023739854016), (17132473580257276, 17132530255080200), (21415591975845884, 21415663544702868), (26769489970331644, 26769574482069460)
]

def checkTopBands96 : Bool :=
  checkGVMidErrWeightedRatQ30 31500000000 44 1048576 17248165 topBands96

/-- Conservative `Q30` upper bound on `gvMidErrConstWeighted` for Q80 `Bracket`s (`Prefix1184`). -/
def sumGVMidErrBracketsAux (H tMaxNum : Nat) : List Bracket → Nat → Option Nat
  | [], acc => some acc
  | b :: rest, acc =>
    let den80 := Nat.shiftLeft 1 80
    if Nat.blt b.lo den80 || Nat.blt b.hi b.lo then none
    else sumGVMidErrBracketsAux H tMaxNum rest (Nat.add acc (gvBoxWeightedErrQ30 H tMaxNum den80 b.lo b.hi))

def checkGVMidErrBrackets800 : Bool :=
  match sumGVMidErrBracketsAux 31500000000 44 brackets800 0 with
  | none => false
  | some s => Nat.ble s 3200

/-! ### 2. `300` Active Graham–Vaaler Complex Weights at `H = 3.15 × 10¹⁰` (`B_C30`-Biased `Q30`) -/

/-- `cGVM300[k] = (-Re K_M^+(1/2 + iγ_k), -Im K_M^+(1/2 + iγ_k))` in `B_C30`-biased `Q30`. -/
def cGVM300 : List Z := [
  (1071058012, 1149611705), (1072527668, 1124789903), (1072883919, 1116655701), (1073162002, 1109023871),
  (1073246998, 1106336098), (1073361865, 1102304234), (1073421226, 1099978753), (1073455872, 1098520762),
  (1073508882, 1096106619), (1073525141, 1095312063), (1073550501, 1094010649), (1073573337, 1092762709),
  (1073589404, 1091833131), (1073596753, 1091391633), (1073615200, 1090231404), (1073622518, 1089747865),
  (1073630830, 1089180241), (1073638459, 1088640291), (1073648153, 1087924499), (1073651617, 1087659757),
  (1073656534, 1087275158), (1073663727, 1086691985), (1073667054, 1086413072), (1073671584, 1086023246),
  (1073673756, 1085831887), (1073679069, 1085350521), (1073681899, 1085085687), (1073683414, 1084941423),
  (1073686861, 1084605948), (1073689526, 1084339322), (1073691925, 1084093343), (1073693541, 1083924395),
  (1073695080, 1083760788), (1073698274, 1083412404), (1073698930, 1083339354), (1073700745, 1083134049),
  (1073702082, 1082979995), (1073703779, 1082780596), (1073705379, 1082588512), (1073706308, 1082475063),
  (1073707052, 1082382995), (1073708808, 1082162097), (1073709850, 1082028107), (1073710582, 1081932724),
  (1073711700, 1081784857), (1073712260, 1081709729), (1073713681, 1081515923), (1073714329, 1081425789),
  (1073714867, 1081350243), (1073715611, 1081244548), (1073716638, 1081096084), (1073717122, 1081025160),
  (1073717980, 1080897470), (1073718255, 1080856140), (1073718897, 1080758537), (1073719795, 1080619736),
  (1073720208, 1080554942), (1073720548, 1080501228), (1073721161, 1080403145), (1073721625, 1080327894),
  (1073722232, 1080228178), (1073722616, 1080164265), (1073723048, 1080091719), (1073723228, 1080061170),
  (1073723971, 1079933643), (1073724244, 1079886072), (1073724579, 1079827317), (1073724951, 1079761271),
  (1073725239, 1079709779), (1073725653, 1079634755), (1073726116, 1079549732), (1073726239, 1079527067),
  (1073726509, 1079476697), (1073726860, 1079410476), (1073727264, 1079333415), (1073727423, 1079302919),
  (1073727743, 1079240672), (1073727973, 1079195674), (1073728132, 1079164309), (1073728570, 1079076763),
  (1073728731, 1079044388), (1073728947, 1079000344), (1073729098, 1078969493), (1073729404, 1078906342),
  (1073729601, 1078865183), (1073729844, 1078814012), (1073730029, 1078774617), (1073730161, 1078746489),
  (1073730335, 1078708926), (1073730637, 1078643216), (1073730803, 1078606635), (1073730874, 1078590909),
  (1073731125, 1078535141), (1073731218, 1078514340), (1073731444, 1078463176), (1073731616, 1078423732),
  (1073731785, 1078385006), (1073731848, 1078370255), (1073731993, 1078336463), (1073732227, 1078281473),
  (1073732328, 1078257692), (1073732469, 1078224031), (1073732584, 1078196257), (1073732719, 1078163712),
  (1073732812, 1078141108), (1073733034, 1078086529), (1073733102, 1078069631), (1073733205, 1078044110),
  (1073733303, 1078019408), (1073733441, 1077984673), (1073733587, 1077947509), (1073733656, 1077929884),
  (1073733796, 1077893775), (1073733874, 1077873581), (1073733931, 1077858837), (1073734096, 1077815588),
  (1073734211, 1077785154), (1073734271, 1077769122), (1073734345, 1077749477), (1073734458, 1077719067),
  (1073734540, 1077696747), (1073734645, 1077668321), (1073734755, 1077638003), (1073734799, 1077625819),
  (1073734890, 1077600712), (1073734938, 1077587189), (1073735095, 1077543138), (1073735130, 1077533124),
  (1073735207, 1077511497), (1073735291, 1077487413), (1073735347, 1077471224), (1073735422, 1077449743),
  (1073735521, 1077420948), (1073735594, 1077399490), (1073735653, 1077382044), (1073735679, 1077374557),
  (1073735777, 1077345225), (1073735852, 1077322859), (1073735924, 1077301384), (1073735964, 1077289067),
  (1073736048, 1077263846), (1073736080, 1077253886), (1073736136, 1077236846), (1073736241, 1077204276),
  (1073736279, 1077192529), (1073736324, 1077178583), (1073736378, 1077161536), (1073736430, 1077145381),
  (1073736506, 1077121180), (1073736543, 1077109328), (1073736619, 1077085138), (1073736651, 1077074922),
  (1073736693, 1077061295), (1073736737, 1077047032), (1073736817, 1077020979), (1073736865, 1077005141),
  (1073736893, 1076996041), (1073736938, 1076981106), (1073737001, 1076960030), (1073737017, 1076954580),
  (1073737092, 1076929490), (1073737134, 1076915376), (1073737176, 1076901199), (1073737208, 1076890230),
  (1073737235, 1076880910), (1073737304, 1076857167), (1073737348, 1076842001), (1073737372, 1076833745),
  (1073737424, 1076815656), (1073737451, 1076806076), (1073737488, 1076793273), (1073737527, 1076779372),
  (1073737588, 1076757798), (1073737615, 1076748224), (1073737634, 1076741493), (1073737675, 1076726559),
  (1073737711, 1076713790), (1073737757, 1076697087), (1073737788, 1076685706), (1073737821, 1076673835),
  (1073737859, 1076659646), (1073737880, 1076651937), (1073737903, 1076643424), (1073737966, 1076620005),
  (1073737983, 1076613824), (1073738023, 1076598838), (1073738033, 1076595056), (1073738075, 1076579128),
  (1073738103, 1076568400), (1073738135, 1076556460), (1073738172, 1076542080), (1073738201, 1076531077),
  (1073738218, 1076524534), (1073738243, 1076514749), (1073738273, 1076503173), (1073738320, 1076484763),
  (1073738334, 1076479245), (1073738355, 1076471017), (1073738393, 1076456148), (1073738407, 1076450677),
  (1073738433, 1076440214), (1073738468, 1076426274), (1073738499, 1076413888), (1073738516, 1076407105),
  (1073738538, 1076398042), (1073738553, 1076392155), (1073738592, 1076376243), (1073738614, 1076367444),
  (1073738638, 1076357424), (1073738661, 1076348165), (1073738680, 1076340026), (1073738707, 1076329033),
  (1073738713, 1076326315), (1073738757, 1076308200), (1073738778, 1076299193), (1073738790, 1076294436),
  (1073738810, 1076285770), (1073738834, 1076275924), (1073738853, 1076267857), (1073738882, 1076255209),
  (1073738895, 1076249814), (1073738925, 1076236987), (1073738938, 1076231361), (1073738949, 1076226537),
  (1073738972, 1076216512), (1073739002, 1076203622), (1073739020, 1076195630), (1073739033, 1076189811),
  (1073739050, 1076182596), (1073739072, 1076172843), (1073739087, 1076166140), (1073739104, 1076158420),
  (1073739135, 1076144677), (1073739142, 1076141557), (1073739163, 1076132437), (1073739174, 1076127241),
  (1073739189, 1076120496), (1073739219, 1076106960), (1073739230, 1076101825), (1073739246, 1076094823),
  (1073739263, 1076086728), (1073739281, 1076078514), (1073739288, 1076075596), (1073739309, 1076065609),
  (1073739331, 1076055634), (1073739348, 1076047614), (1073739358, 1076043172), (1073739367, 1076038895),
  (1073739389, 1076028636), (1073739401, 1076022624), (1073739422, 1076012853), (1073739433, 1076007887),
  (1073739450, 1075999477), (1073739462, 1075993943), (1073739475, 1075987790), (1073739483, 1075983724),
  (1073739511, 1075970286), (1073739521, 1075965650), (1073739531, 1075960978), (1073739547, 1075953264),
  (1073739556, 1075948766), (1073739573, 1075940398), (1073739585, 1075934645), (1073739601, 1075926894),
  (1073739618, 1075918409), (1073739624, 1075915573), (1073739636, 1075909426), (1073739645, 1075904750),
  (1073739664, 1075895418), (1073739679, 1075887979), (1073739690, 1075882437), (1073739696, 1075879573),
  (1073739715, 1075870152), (1073739722, 1075866297), (1073739731, 1075861897), (1073739750, 1075852161),
  (1073739762, 1075846108), (1073739772, 1075840768), (1073739781, 1075836425), (1073739789, 1075832160),
  (1073739803, 1075824998), (1073739820, 1075816326), (1073739825, 1075813746), (1073739839, 1075806288),
  (1073739850, 1075800671), (1073739857, 1075797001), (1073739868, 1075791102), (1073739877, 1075786743),
  (1073739897, 1075775795), (1073739901, 1075773861), (1073739911, 1075768491), (1073739919, 1075764442),
  (1073739932, 1075757526), (1073739940, 1075753405), (1073739953, 1075746327), (1073739963, 1075741082),
  (1073739972, 1075736037), (1073739984, 1075729448), (1073739987, 1075727911), (1073739995, 1075723454)
]

/-- `cGVm300[k] = (+Re K_m^+(1/2 + iγ_k), +Im K_m^+(1/2 + iγ_k))` in `B_C30`-biased `Q30`. -/
def cGVm300 : List Z := [
  (1076425636, 997871943), (1074955980, 1022693745), (1074599729, 1030827947), (1074321646, 1038459777),
  (1074236650, 1041147550), (1074121783, 1045179414), (1074062422, 1047504895), (1074027776, 1048962886),
  (1073974766, 1051377029), (1073958506, 1052171585), (1073933146, 1053472999), (1073910311, 1054720939),
  (1073894244, 1055650517), (1073886895, 1056092015), (1073868448, 1057252244), (1073861130, 1057735783),
  (1073852818, 1058303407), (1073845189, 1058843357), (1073835495, 1059559149), (1073832030, 1059823891),
  (1073827114, 1060208490), (1073819921, 1060791663), (1073816593, 1061070576), (1073812063, 1061460402),
  (1073809892, 1061651761), (1073804579, 1062133127), (1073801748, 1062397961), (1073800234, 1062542225),
  (1073796787, 1062877700), (1073794122, 1063144326), (1073791722, 1063390305), (1073790107, 1063559253),
  (1073788568, 1063722860), (1073785373, 1064071244), (1073784718, 1064144294), (1073782902, 1064349599),
  (1073781566, 1064503653), (1073779869, 1064703052), (1073778269, 1064895136), (1073777340, 1065008585),
  (1073776595, 1065100653), (1073774840, 1065321551), (1073773798, 1065455541), (1073773066, 1065550924),
  (1073771948, 1065698791), (1073771388, 1065773919), (1073769967, 1065967725), (1073769318, 1066057859),
  (1073768780, 1066133405), (1073768037, 1066239100), (1073767010, 1066387564), (1073766526, 1066458488),
  (1073765668, 1066586178), (1073765393, 1066627508), (1073764751, 1066725111), (1073763853, 1066863912),
  (1073763439, 1066928706), (1073763100, 1066982420), (1073762487, 1067080503), (1073762023, 1067155754),
  (1073761416, 1067255470), (1073761032, 1067319383), (1073760600, 1067391929), (1073760420, 1067422478),
  (1073759677, 1067550005), (1073759404, 1067597576), (1073759069, 1067656331), (1073758697, 1067722377),
  (1073758409, 1067773869), (1073757995, 1067848893), (1073757532, 1067933916), (1073757409, 1067956581),
  (1073757139, 1068006951), (1073756787, 1068073172), (1073756383, 1068150233), (1073756225, 1068180729),
  (1073755904, 1068242976), (1073755675, 1068287974), (1073755516, 1068319339), (1073755077, 1068406885),
  (1073754917, 1068439260), (1073754700, 1068483304), (1073754550, 1068514155), (1073754244, 1068577306),
  (1073754047, 1068618465), (1073753804, 1068669636), (1073753619, 1068709031), (1073753487, 1068737159),
  (1073753313, 1068774722), (1073753011, 1068840432), (1073752844, 1068877013), (1073752773, 1068892739),
  (1073752523, 1068948507), (1073752430, 1068969308), (1073752204, 1069020472), (1073752031, 1069059916),
  (1073751863, 1069098642), (1073751800, 1069113393), (1073751654, 1069147185), (1073751420, 1069202175),
  (1073751320, 1069225956), (1073751179, 1069259617), (1073751064, 1069287391), (1073750929, 1069319936),
  (1073750836, 1069342540), (1073750614, 1069397119), (1073750546, 1069414017), (1073750443, 1069439538),
  (1073750344, 1069464240), (1073750207, 1069498975), (1073750060, 1069536139), (1073749992, 1069553764),
  (1073749851, 1069589873), (1073749773, 1069610067), (1073749717, 1069624811), (1073749552, 1069668060),
  (1073749437, 1069698494), (1073749377, 1069714526), (1073749303, 1069734171), (1073749190, 1069764581),
  (1073749108, 1069786901), (1073749003, 1069815327), (1073748893, 1069845645), (1073748849, 1069857829),
  (1073748758, 1069882936), (1073748710, 1069896459), (1073748553, 1069940510), (1073748517, 1069950524),
  (1073748441, 1069972151), (1073748357, 1069996235), (1073748301, 1070012424), (1073748226, 1070033905),
  (1073748127, 1070062700), (1073748054, 1070084158), (1073747994, 1070101604), (1073747969, 1070109091),
  (1073747870, 1070138423), (1073747795, 1070160789), (1073747724, 1070182264), (1073747683, 1070194581),
  (1073747600, 1070219802), (1073747568, 1070229762), (1073747512, 1070246802), (1073747407, 1070279372),
  (1073747369, 1070291119), (1073747324, 1070305065), (1073747270, 1070322112), (1073747218, 1070338267),
  (1073747142, 1070362468), (1073747105, 1070374320), (1073747029, 1070398510), (1073746997, 1070408726),
  (1073746955, 1070422353), (1073746911, 1070436616), (1073746831, 1070462669), (1073746783, 1070478507),
  (1073746755, 1070487607), (1073746710, 1070502542), (1073746647, 1070523618), (1073746630, 1070529068),
  (1073746556, 1070554158), (1073746514, 1070568272), (1073746472, 1070582449), (1073746440, 1070593418),
  (1073746412, 1070602738), (1073746343, 1070626481), (1073746299, 1070641647), (1073746276, 1070649903),
  (1073746224, 1070667992), (1073746196, 1070677572), (1073746160, 1070690375), (1073746120, 1070704276),
  (1073746060, 1070725850), (1073746033, 1070735424), (1073746014, 1070742155), (1073745972, 1070757089),
  (1073745937, 1070769858), (1073745891, 1070786561), (1073745860, 1070797942), (1073745827, 1070809813),
  (1073745788, 1070824002), (1073745767, 1070831711), (1073745744, 1070840224), (1073745681, 1070863643),
  (1073745665, 1070869824), (1073745625, 1070884810), (1073745615, 1070888592), (1073745573, 1070904520),
  (1073745544, 1070915248), (1073745513, 1070927188), (1073745475, 1070941568), (1073745447, 1070952571),
  (1073745430, 1070959114), (1073745404, 1070968899), (1073745375, 1070980475), (1073745327, 1070998885),
  (1073745313, 1071004403), (1073745292, 1071012631), (1073745255, 1071027500), (1073745241, 1071032971),
  (1073745215, 1071043434), (1073745180, 1071057374), (1073745149, 1071069760), (1073745132, 1071076543),
  (1073745109, 1071085606), (1073745095, 1071091493), (1073745056, 1071107405), (1073745034, 1071116204),
  (1073745010, 1071126224), (1073744987, 1071135483), (1073744967, 1071143622), (1073744941, 1071154615),
  (1073744934, 1071157333), (1073744891, 1071175448), (1073744869, 1071184455), (1073744858, 1071189212),
  (1073744837, 1071197878), (1073744814, 1071207724), (1073744795, 1071215791), (1073744766, 1071228439),
  (1073744753, 1071233834), (1073744723, 1071246661), (1073744710, 1071252287), (1073744699, 1071257111),
  (1073744676, 1071267136), (1073744646, 1071280026), (1073744628, 1071288018), (1073744614, 1071293837),
  (1073744598, 1071301052), (1073744576, 1071310805), (1073744561, 1071317508), (1073744543, 1071325228),
  (1073744512, 1071338971), (1073744506, 1071342091), (1073744485, 1071351211), (1073744474, 1071356407),
  (1073744459, 1071363152), (1073744429, 1071376688), (1073744417, 1071381823), (1073744402, 1071388825),
  (1073744384, 1071396920), (1073744366, 1071405134), (1073744360, 1071408052), (1073744338, 1071418039),
  (1073744317, 1071428014), (1073744300, 1071436034), (1073744290, 1071440476), (1073744281, 1071444753),
  (1073744259, 1071455012), (1073744246, 1071461024), (1073744226, 1071470795), (1073744215, 1071475761),
  (1073744197, 1071484171), (1073744186, 1071489705), (1073744173, 1071495858), (1073744164, 1071499924),
  (1073744136, 1071513362), (1073744127, 1071517998), (1073744117, 1071522670), (1073744101, 1071530384),
  (1073744092, 1071534882), (1073744075, 1071543250), (1073744063, 1071549003), (1073744047, 1071556754),
  (1073744030, 1071565239), (1073744024, 1071568075), (1073744012, 1071574222), (1073744002, 1071578898),
  (1073743984, 1071588230), (1073743969, 1071595669), (1073743958, 1071601211), (1073743952, 1071604075),
  (1073743933, 1071613496), (1073743926, 1071617351), (1073743917, 1071621751), (1073743898, 1071631487),
  (1073743886, 1071637540), (1073743875, 1071642880), (1073743867, 1071647223), (1073743859, 1071651488),
  (1073743845, 1071658650), (1073743828, 1071667322), (1073743823, 1071669902), (1073743809, 1071677360),
  (1073743798, 1071682977), (1073743791, 1071686647), (1073743779, 1071692546), (1073743771, 1071696905),
  (1073743750, 1071707853), (1073743747, 1071709787), (1073743737, 1071715157), (1073743729, 1071719206),
  (1073743716, 1071726122), (1073743708, 1071730243), (1073743695, 1071737321), (1073743685, 1071742566),
  (1073743676, 1071747611), (1073743664, 1071754200), (1073743661, 1071755737), (1073743652, 1071760194)
]

/-- Division-free verification that `cM` (`-K_M^+`) and `cm` (`+K_m^+`) match `∓ 1/(1/2 + iγ)`
    within `2⁻²²` (`Q30` error `≤ 256`, covering `|K_M^+ - 1/s| ≤ 2e-9` at `H = 3.15 × 10¹⁰`!). -/
def checkOneGVCoeff (b : Bracket) (cM cm : Z) : Bool :=
  let g30 := Nat.shiftRight (Nat.add b.lo b.hi) 51
  if Nat.blt g30 (Nat.mul 14 Q30N) || Nat.blt (Nat.mul 600 Q30N) g30 then false
  else if !fits cM || !fits cm then false
  else
    let checkRecip (rP rN iP iN : Nat) : Bool :=
      let reP := Nat.add (Nat.shiftRight rP 1) (Nat.shiftRight (Nat.mul iN g30) 30)
      let reN := Nat.add (Nat.shiftRight rN 1) (Nat.shiftRight (Nat.mul iP g30) 30)
      let imP := Nat.add (Nat.shiftRight iP 1) (Nat.shiftRight (Nat.mul rP g30) 30)
      let imN := Nat.add (Nat.shiftRight iN 1) (Nat.shiftRight (Nat.mul rN g30) 30)
      let errRe := natDiff reP (Nat.add reN Q30N)
      let errIm := natDiff imP imN
      let tol := Nat.add (Nat.shiftRight (Nat.mul g30 256) 30) 64
      Nat.ble errRe tol && Nat.ble errIm tol
    let mReP := if Nat.ble cM.1 B_C30 then Nat.sub B_C30 cM.1 else 0
    let mReN := if Nat.ble cM.1 B_C30 then 0 else Nat.sub cM.1 B_C30
    let mImP := if Nat.ble cM.2 B_C30 then Nat.sub B_C30 cM.2 else 0
    let mImN := if Nat.ble cM.2 B_C30 then 0 else Nat.sub cM.2 B_C30
    let pReP := if Nat.ble B_C30 cm.1 then Nat.sub cm.1 B_C30 else 0
    let pReN := if Nat.ble B_C30 cm.1 then 0 else Nat.sub B_C30 cm.1
    let pImP := if Nat.ble B_C30 cm.2 then Nat.sub cm.2 B_C30 else 0
    let pImN := if Nat.ble B_C30 cm.2 then 0 else Nat.sub B_C30 cm.2
    checkRecip mReP mReN mImP mImN && checkRecip pReP pReN pImP pImN

def checkGVCoeffList : List Bracket → List Z → List Z → Bool
  | [], [], [] => true
  | b :: bs, m :: ms, p :: ps => checkOneGVCoeff b m p && checkGVCoeffList bs ms ps
  | _, _, _ => false

def checkGVCoeffs300 : Bool := checkGVCoeffList active300 cGVM300 cGVm300

/-! ### 3. Generic 96-Bit Wide-Lane Batched Graham–Vaaler Dyadic Evaluator (`[10¹⁸, 10¹⁹]`) -/

def initRotorsGV1e19 (bs : List Bracket) (k : Nat) : List Z :=
  let midNum := Nat.add 10610 (Nat.mul (Nat.add (Nat.mul 2 k) 1) 37)
  let mid96 := Nat.shiftLeft midNum 88
  bs.map fun b => cn48ToB30 (cosSinPos48 (Nat.shiftRight (Nat.mul (gamma96 b) mid96) 96))

def buildStepLevelGV1e19 (bs : List Bracket) (d : Nat) : List Z :=
  let dw96 := Nat.shiftLeft 37 (Nat.sub 90 d)
  bs.map fun b => cn48ToB30 (cosSinPos48 (Nat.shiftRight (Nat.mul (gamma96 b) dw96) 96))

def buildStepsGV1e19 (bs : List Bracket) : List (List Z) :=
  (List.range 10).map (fun j => buildStepLevelGV1e19 bs (Nat.add j 3))

@[inline] def checkGVLeafValues (lipBaseQ30 limQ30 d : Nat) (v : Pair) : Bool :=
  let ((pP, pN), (mP, mN)) := v
  let lipPad := Nat.add (Nat.shiftRight lipBaseQ30 d) 4
  let upVal := if Nat.ble pN pP then Nat.add (Nat.shiftRight (Nat.sub pP pN) 29) 1 else 0
  let dnVal := if Nat.ble mN mP then Nat.add (Nat.shiftRight (Nat.sub mP mN) 29) 1 else 0
  Nat.ble (Nat.add upVal lipPad) limQ30 && Nat.ble (Nat.add dnVal lipPad) limQ30

def checkGVDyadicScalar (cM cm : List Z) (lipBaseQ30 limQ30 : Nat) :
    List (List Z) → Nat → List Z → Bool
  | [], d, rots =>
    checkGVLeafValues lipBaseQ30 limQ30 d (dotReAux rots cM 0 0, dotReAux rots cm 0 0)
  | st :: rest, d, rots =>
    if checkGVLeafValues lipBaseQ30 limQ30 d (dotReAux rots cM 0 0, dotReAux rots cm 0 0) then true
    else
      checkGVDyadicScalar cM cm lipBaseQ30 limQ30 rest (Nat.add d 1) (mulRotorsL rots st) &&
      checkGVDyadicScalar cM cm lipBaseQ30 limQ30 rest (Nat.add d 1) (mulRotorsR rots st)

def allGVLeaves (lipBaseQ30 limQ30 d : Nat) (v : Pair) : Nat → Nat → Nat → Bool
  | 0, j, _ => checkGVLeafValues lipBaseQ30 limQ30 d (atLane v j)
  | n + 1, j, b =>
    allGVLeaves lipBaseQ30 limQ30 d v n j (Nat.add b b) &&
    allGVLeaves lipBaseQ30 limQ30 d v n (Nat.add j b) (Nat.add b b)

def verifyGVBatch (cM cm : List Z) (ss : List (List Z)) (d0 l lipBaseQ30 limQ30 : Nat)
    (zs : List Z) : Bool :=
  if validCoeffs cM && validCoeffs cm && zs.all fits then
    match collect cM cm l 1 ss zs with
    | some v => allGVLeaves lipBaseQ30 limQ30 (Nat.add d0 l) v l 0 1
    | none => false
  else false

/-! ### 4. Pure-`Init` Soundness Theorem: 96-Bit Packed Batch → Exact Scalar Dyadic Cover -/

private theorem gv_use_leaf {cM cm zs : List Z} {ss : List (List Z)} {lipBaseQ30 limQ30 d : Nat}
    (h : checkGVLeafValues lipBaseQ30 limQ30 d (dotReAux zs cM 0 0, dotReAux zs cm 0 0) = true) :
    checkGVDyadicScalar cM cm lipBaseQ30 limQ30 ss d zs = true := by
  cases ss <;> simp only [checkGVDyadicScalar, h, ite_true]

private theorem gv_use_children {cM cm zs s : List Z} {ss : List (List Z)} {lipBaseQ30 limQ30 d : Nat}
    (hl : checkGVDyadicScalar cM cm lipBaseQ30 limQ30 ss (d + 1) (mulRotorsL zs s) = true)
    (hr : checkGVDyadicScalar cM cm lipBaseQ30 limQ30 ss (d + 1) (mulRotorsR zs s) = true) :
    checkGVDyadicScalar cM cm lipBaseQ30 limQ30 (s :: ss) d zs = true := by
  simp only [checkGVDyadicScalar, Nat.add_eq, hl, hr, Bool.and_self, ite_self]

theorem gv_collect_sound {cM cm zs : List Z} {ss : List (List Z)} {v : Pair}
    {i n d l lipBaseQ30 limQ30 : Nat}
    (hp : validCoeffs cM = true) (hm : validCoeffs cm = true)
    (hz : AllGood n zs) (hi : i < n) (hv : collect cM cm l n ss zs = some v)
    (ha : allGVLeaves lipBaseQ30 limQ30 (d + l) v l i n = true) :
    checkGVDyadicScalar cM cm lipBaseQ30 limQ30 ss d (row i zs) = true := by
  induction l generalizing n d i zs ss with
  | zero =>
    simp only [collect, Option.some.injEq] at hv
    subst v
    simp only [allGVLeaves, atLane, dot_ok hz hp hi, dot_ok hz hm hi, Nat.add_zero] at ha
    exact gv_use_leaf ha
  | succ l ih =>
    cases ss with
    | nil => simp [collect] at hv
    | cons s ss =>
      unfold collect at hv
      split at hv
      · contradiction
      · rename_i ys he
        have hs := expand_ok hz he
        simp only [allGVLeaves, Nat.add_eq, Bool.and_eq_true] at ha
        rw [show d + (l + 1) = d + 1 + l by omega] at ha
        have hl := ih hs.1 (show i < n + n by omega) hv ha.1
        have hr := ih hs.1 (show i + n < n + n by omega) hv ha.2
        rw [(hs.2 i hi).1] at hl
        rw [(hs.2 i hi).2] at hr
        exact gv_use_children hl hr

theorem verifyGVBatch_sound {cM cm zs : List Z} {ss : List (List Z)} {d0 l lipBaseQ30 limQ30 : Nat}
    (h : verifyGVBatch cM cm ss d0 l lipBaseQ30 limQ30 zs = true) :
    checkGVDyadicScalar cM cm lipBaseQ30 limQ30 ss d0 zs = true := by
  unfold verifyGVBatch at h
  split at h
  case isFalse => contradiction
  rename_i hg
  simp only [Bool.and_eq_true] at hg
  have hs := init_ok hg.2
  split at h
  · rename_i v hv
    have hh := gv_collect_sound (d := d0) hg.1.1 hg.1.2 hs.1 (by decide : 0 < 1) hv h
    rw [hs.2] at hh
    exact hh
  · contradiction

/-! ### 5. Live Production `10¹⁸..10¹⁹` (`8,192` Leaves!) `decide +kernel` Verification -/

def GV_LIP_BASE_Q30 : Nat := Nat.mul 694 Q30N
def GV_LIM_Q30      : Nat := 816043786  -- `0.76 * 2^30`

def checkGVSlice1e19Scalar (k : Nat) : Bool :=
  checkGVDyadicScalar cGVM300 cGVm300 GV_LIP_BASE_Q30 GV_LIM_Q30
    (buildStepsGV1e19 active300) 3 (initRotorsGV1e19 active300 k)

def checkGVSlice1e19Batch (k l : Nat) : Bool :=
  verifyGVBatch cGVM300 cGVm300 (buildStepsGV1e19 active300) 3 l GV_LIP_BASE_Q30 GV_LIM_Q30
    (initRotorsGV1e19 active300 k)

theorem checkGVSlice1e19Batch_sound {k l : Nat} (h : checkGVSlice1e19Batch k l = true) :
    checkGVSlice1e19Scalar k = true :=
  verifyGVBatch_sound h

theorem gvMidErr800_ok : checkGVMidErrBrackets800 = true := by decide +kernel
theorem topBands96_ok : checkTopBands96 = true := by decide +kernel
theorem gvCoeffs300_ok : checkGVCoeffs300 = true := by decide +kernel

private theorem gv_batch_0_3 :
    ((checkGVSlice1e19Batch 0 10 && checkGVSlice1e19Batch 1 10) &&
     (checkGVSlice1e19Batch 2 10 && checkGVSlice1e19Batch 3 10)) = true := by decide +kernel

private theorem gv_batch_4_7 :
    ((checkGVSlice1e19Batch 4 10 && checkGVSlice1e19Batch 5 10) &&
     (checkGVSlice1e19Batch 6 10 && checkGVSlice1e19Batch 7 10)) = true := by decide +kernel

theorem gv_1e19_s0_ok : checkGVSlice1e19Scalar 0 = true :=
  checkGVSlice1e19Batch_sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp gv_batch_0_3).1).1
theorem gv_1e19_s1_ok : checkGVSlice1e19Scalar 1 = true :=
  checkGVSlice1e19Batch_sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp gv_batch_0_3).1).2
theorem gv_1e19_s2_ok : checkGVSlice1e19Scalar 2 = true :=
  checkGVSlice1e19Batch_sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp gv_batch_0_3).2).1
theorem gv_1e19_s3_ok : checkGVSlice1e19Scalar 3 = true :=
  checkGVSlice1e19Batch_sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp gv_batch_0_3).2).2
theorem gv_1e19_s4_ok : checkGVSlice1e19Scalar 4 = true :=
  checkGVSlice1e19Batch_sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp gv_batch_4_7).1).1
theorem gv_1e19_s5_ok : checkGVSlice1e19Scalar 5 = true :=
  checkGVSlice1e19Batch_sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp gv_batch_4_7).1).2
theorem gv_1e19_s6_ok : checkGVSlice1e19Scalar 6 = true :=
  checkGVSlice1e19Batch_sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp gv_batch_4_7).2).1
theorem gv_1e19_s7_ok : checkGVSlice1e19Scalar 7 = true :=
  checkGVSlice1e19Batch_sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp gv_batch_4_7).2).2

#print axioms gvMidErr800_ok
#print axioms topBands96_ok
#print axioms gvCoeffs300_ok
#print axioms verifyGVBatch_sound
#print axioms gv_1e19_s0_ok
#print axioms gv_1e19_s7_ok

end Buthe.Opt.Stage3BandlimitedKernel
