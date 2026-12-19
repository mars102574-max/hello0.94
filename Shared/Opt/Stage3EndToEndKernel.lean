import Opt.OSFFTKernel
import PackedTable.W000001.P0000

/-!
# 100% Pure-`Nat` Stage 3 End-to-End Adaptive Dyadic Verifier (`Prefix1184`, `[300, 1200]`, `δ = 1/125`)

Uses ONLY C++ GMP-accelerated `Nat` primitives (`Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.div`,
`Nat.shiftLeft`, `Nat.shiftRight`, `Nat.ble`) — ZERO `Int`, ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`!
-/

namespace Buthe.Opt.Stage3EndToEndKernel

open Buthe.StageTwo.Opt.OSKernel
open Buthe.StageTwo Buthe.StageTwo.WindowCertificate

set_option maxRecDepth 262144
set_option maxHeartbeats 0

def brackets800 : List Bracket := PackedTable.W000001.P0000.boxes.take 800
def active300 : List Bracket := brackets800.take 300
def high500 : List Bracket := brackets800.drop 300

def Q30N : Nat := 1073741824
def B_C32 : Nat := 2147483648
def B_ROT : Nat := 4294967296
def B_C30 : Nat := 1073741824
def B48_SHIFT18_DIFF : Nat := Nat.sub (Nat.shiftLeft 1 42) B_ROT
def TAIL_Q30 : Nat := 136500000
def LIM_Q30 : Nat := 1009317314

@[inline] def gamma96 (b : Bracket) : Nat := Nat.shiftLeft (Nat.add b.lo b.hi) 15
@[inline] def gammaLo16 (b : Bracket) : Nat := Nat.shiftRight (Nat.add b.lo b.hi) 65
@[inline] def gammaLo32 (b : Bracket) : Nat := Nat.shiftRight (Nat.add b.lo b.hi) 49
@[inline] def natDiff (a b : Nat) : Nat := if Nat.ble b a then Nat.sub a b else Nat.sub b a

@[inline] def cn48ToB30 (c : CN48) : Nat × Nat :=
  (Nat.sub (Nat.shiftRight c.re 18) B48_SHIFT18_DIFF, Nat.sub (Nat.shiftRight c.im 18) B48_SHIFT18_DIFF)

/-! ### 1. High-500 Decay Tail Check (`zeros 300..799`) -/

def high500SumAux : List Bracket → Nat → Option Nat
  | [], acc => some acc
  | b :: bs, acc =>
    let g16 := gammaLo16 b
    if Nat.blt g16 (Nat.mul 540 65536) then none
    else
      let gSq := Nat.shiftRight (Nat.mul g16 g16) 32
      let q10 := Nat.div (Nat.mul gSq 1024) 15625
      if Nat.ble q10 10108 then none
      else
        let gapQ10 := Nat.sub q10 10108
        let termQ30 := Nat.add (Nat.div (Nat.shiftLeft 2478 40) (Nat.mul gSq gapQ10)) 1
        high500SumAux bs (Nat.add acc termQ30)

def checkHigh500 : Bool :=
  match high500SumAux high500 0 with
  | none => false
  | some s => Nat.ble s 92000000

/-! ### 2. Pure-`Nat` Division-Free Coefficient Table Check (`zeros 0..299`, `Q32`, err `< 2⁻¹⁹`) -/

def pi2_32 : Nat := 42389628127
def ash32 : Nat := 339117929
def ach32 : Nat := 84779934489

def cTable300 : List (Nat × Nat) := [
  (2158227867, 1844257927), (2152349234, 1943668650), (2150924221, 1976276914), (2149811877, 2006901105),
  (2149471886, 2017697059), (2149012401, 2033907534), (2148774946, 2043268855), (2148636353, 2049143694),
  (2148424292, 2058883414), (2148359248, 2062093024), (2148257793, 2067355339), (2148166433, 2072408597),
  (2148102149, 2076178137), (2148072745, 2077970316), (2147998933, 2082686599), (2147969651, 2084655321),
  (2147936387, 2086969089), (2147905857, 2089173034), (2147867056, 2092099760), (2147853189, 2093183841),
  (2147833506, 2094760418), (2147804711, 2097155184), (2147791386, 2098302473), (2147773246, 2099908309),
  (2147764548, 2100697641), (2147743268, 2102686556), (2147731928, 2103782995), (2147725859, 2104380967),
  (2147712046, 2105773544), (2147701366, 2106882499), (2147691745, 2107907410), (2147685267, 2108612445),
  (2147679095, 2109296074), (2147666281, 2110754880), (2147663651, 2111061332), (2147656365, 2111923705),
  (2147650999, 2112571924), (2147644185, 2113412444), (2147637759, 2114223824), (2147634027, 2114703862),
  (2147631033, 2115093897), (2147623978, 2116031487), (2147619786, 2116601484), (2147616841, 2117007863),
  (2147612343, 2117638910), (2147610088, 2117960044), (2147604366, 2118790121), (2147601751, 2119177017),
  (2147599583, 2119501721), (2147596584, 2119956695), (2147592440, 2120597163), (2147590488, 2120903725),
  (2147587021, 2121456654), (2147585911, 2121635908), (2147583315, 2122059804), (2147579683, 2122664053),
  (2147578011, 2122946717), (2147576637, 2123181345), (2147574154, 2123610485), (2147572272, 2123940370),
  (2147569810, 2124378392), (2147568250, 2124659686), (2147566498, 2124979507), (2147565765, 2125114358),
  (2147562744, 2125678418), (2147561631, 2125889313), (2147560269, 2126150153), (2147558751, 2126443867),
  (2147557579, 2126673232), (2147555888, 2127008022), (2147553995, 2127388316), (2147553495, 2127489858),
  (2147552389, 2127715765), (2147550949, 2128013300), (2147549293, 2128360323), (2147548643, 2128497892),
  (2147547327, 2128779111), (2147546383, 2128982766), (2147545730, 2129124908), (2147543924, 2129522452),
  (2147543263, 2129669774), (2147542369, 2129870473), (2147541747, 2130011240), (2147540483, 2130299882),
  (2147539667, 2130488370), (2147538660, 2130723117), (2147537891, 2130904153), (2147537345, 2131033585),
  (2147536620, 2131206649), (2147535363, 2131510014), (2147534670, 2131679249), (2147534373, 2131752077),
  (2147533327, 2132010730), (2147532939, 2132107356), (2147531992, 2132345389), (2147531268, 2132529246),
  (2147530561, 2132710060), (2147530294, 2132779017), (2147529683, 2132937141), (2147528697, 2133194965),
  (2147528273, 2133306660), (2147527677, 2133464961), (2147527188, 2133595758), (2147526617, 2133749230),
  (2147526223, 2133855955), (2147525278, 2134114117), (2147524987, 2134194181), (2147524550, 2134315212),
  (2147524128, 2134432502), (2147523539, 2134597662), (2147522912, 2134774666), (2147522616, 2134858722),
  (2147522013, 2135031147), (2147521678, 2135127706), (2147521433, 2135198265), (2147520721, 2135405523),
  (2147520223, 2135551632), (2147519961, 2135628683), (2147519642, 2135723183), (2147519150, 2135869642),
  (2147518791, 2135977275), (2147518335, 2136114527), (2147517852, 2136261116), (2147517659, 2136320091),
  (2147517261, 2136441723), (2147517048, 2136507295), (2147516357, 2136721201), (2147516200, 2136769890),
  (2147515863, 2136875121), (2147515490, 2136992438), (2147515239, 2137071378), (2147514909, 2137176209),
  (2147514467, 2137316903), (2147514139, 2137421873), (2147513874, 2137507296), (2147513760, 2137543974),
  (2147513316, 2137687801), (2147512979, 2137797597), (2147512656, 2137903130), (2147512472, 2137963704),
  (2147512095, 2138087844), (2147511947, 2138136903), (2147511694, 2138220889), (2147511213, 2138381596),
  (2147511040, 2138439612), (2147510835, 2138508525), (2147510585, 2138592820), (2147510349, 2138672756),
  (2147509996, 2138792599), (2147509824, 2138851336), (2147509473, 2138971301), (2147509326, 2139022001),
  (2147509129, 2139089653), (2147508924, 2139160504), (2147508550, 2139290012), (2147508324, 2139368800),
  (2147508194, 2139414092), (2147507982, 2139488449), (2147507682, 2139593449), (2147507605, 2139620611),
  (2147507250, 2139745713), (2147507052, 2139816133), (2147506852, 2139886894), (2147506698, 2139941660),
  (2147506568, 2139988210), (2147506236, 2140106836), (2147506024, 2140182652), (2147505909, 2140223933),
  (2147505658, 2140314404), (2147505525, 2140362335), (2147505348, 2140426404), (2147505156, 2140495979),
  (2147504859, 2140603999), (2147504727, 2140651944), (2147504635, 2140685655), (2147504430, 2140760465),
  (2147504255, 2140824436), (2147504027, 2140908128), (2147503872, 2140965162), (2147503710, 2141024652),
  (2147503518, 2141095765), (2147503413, 2141134404), (2147503298, 2141177069), (2147502981, 2141294443),
  (2147502898, 2141325423), (2147502696, 2141400524), (2147502645, 2141419477), (2147502430, 2141499287),
  (2147502286, 2141553034), (2147502126, 2141612847), (2147501934, 2141684869), (2147501787, 2141739964),
  (2147501700, 2141772723), (2147501569, 2141821703), (2147501415, 2141879632), (2147501170, 2141971733),
  (2147501097, 2141999325), (2147500988, 2142040467), (2147500791, 2142114780), (2147500718, 2142142115),
  (2147500580, 2142194372), (2147500396, 2142263967), (2147500233, 2142325768), (2147500143, 2142359599),
  (2147500024, 2142404781), (2147499947, 2142434121), (2147499738, 2142513376), (2147499622, 2142557168),
  (2147499491, 2142607013), (2147499370, 2142653047), (2147499263, 2142693487), (2147499120, 2142748078),
  (2147499084, 2142761566), (2147498848, 2142851405), (2147498731, 2142896032), (2147498669, 2142919587),
  (2147498556, 2142962472), (2147498428, 2143011157), (2147498324, 2143051020), (2147498160, 2143113449),
  (2147498090, 2143140060), (2147497924, 2143203261), (2147497851, 2143230958), (2147497789, 2143254691),
  (2147497659, 2143303973), (2147497493, 2143367255), (2147497390, 2143406447), (2147497315, 2143434953),
  (2147497222, 2143470277), (2147497097, 2143517965), (2147497010, 2143550710), (2147496911, 2143588380),
  (2147496735, 2143655342), (2147496695, 2143670528), (2147496578, 2143714867), (2147496512, 2143740103),
  (2147496425, 2143772830), (2147496252, 2143838400), (2147496187, 2143863240), (2147496097, 2143897067),
  (2147495994, 2143936131), (2147495889, 2143975704), (2147495852, 2143989748), (2147495725, 2144037762),
  (2147495598, 2144085621), (2147495496, 2144124036), (2147495440, 2144145282), (2147495385, 2144165723),
  (2147495255, 2144214675), (2147495179, 2144243311), (2147495055, 2144289772), (2147494992, 2144313343),
  (2147494886, 2144353202), (2147494816, 2144379386), (2147494738, 2144408460), (2147494687, 2144427644),
  (2147494517, 2144490915), (2147494458, 2144512690), (2147494400, 2144534611), (2147494302, 2144570738),
  (2147494246, 2144591769), (2147494140, 2144630824), (2147494068, 2144657617), (2147493971, 2144693648),
  (2147493864, 2144732993), (2147493829, 2144746119), (2147493752, 2144774533), (2147493693, 2144796110),
  (2147493576, 2144839073), (2147493483, 2144873229), (2147493414, 2144898618), (2147493378, 2144911716),
  (2147493260, 2144954722), (2147493212, 2144972277), (2147493157, 2144992283), (2147493036, 2145036436),
  (2147492960, 2145063804), (2147492894, 2145087894), (2147492840, 2145107453), (2147492787, 2145126624),
  (2147492698, 2145158747), (2147492590, 2145197512), (2147492558, 2145209019), (2147492466, 2145242207),
  (2147492396, 2145267131), (2147492351, 2145283387), (2147492278, 2145309452), (2147492224, 2145328669),
  (2147492089, 2145376761), (2147492065, 2145385234), (2147491999, 2145408708), (2147491949, 2145426370),
  (2147491864, 2145456451), (2147491813, 2145474330), (2147491726, 2145504942), (2147491662, 2145527558),
  (2147491600, 2145549251), (2147491519, 2145577488), (2147491500, 2145584064), (2147491445, 2145603094)
]

def checkOneCoeff (b : Bracket) (c : Nat × Nat) : Bool :=
  let g32 := gammaLo32 b
  if Nat.blt g32 (Nat.mul 14 4294967296) || Nat.blt (Nat.mul 550 4294967296) g32 then false
  else if Nat.blt c.1 Q30N || Nat.blt (Nat.mul 3 Q30N) c.1 ||
          Nat.blt c.2 Q30N || Nat.blt (Nat.mul 3 Q30N) c.2 then false
  else
    let cReP := if Nat.ble B_C32 c.1 then Nat.sub c.1 B_C32 else 0
    let cReN := if Nat.ble B_C32 c.1 then 0 else Nat.sub B_C32 c.1
    let cImP := if Nat.ble B_C32 c.2 then Nat.sub c.2 B_C32 else 0
    let cImN := if Nat.ble B_C32 c.2 then 0 else Nat.sub B_C32 c.2
    let cs := cosSinPos48 (Nat.div (gamma96 b) 125)
    let cCosP := if Nat.ble B48 cs.re then Nat.shiftRight (Nat.sub cs.re B48) 16 else 0
    let cCosN := if Nat.ble B48 cs.re then 0 else Nat.shiftRight (Nat.sub B48 cs.re) 16
    let cSinP := if Nat.ble B48 cs.im then Nat.shiftRight (Nat.sub cs.im B48) 16 else 0
    let cSinN := if Nat.ble B48 cs.im then 0 else Nat.shiftRight (Nat.sub B48 cs.im) 16
    let numReP := Nat.shiftRight (Nat.mul ash32 cCosP) 32
    let numReN := Nat.shiftRight (Nat.mul ash32 cCosN) 32
    let numImP := Nat.shiftRight (Nat.mul ach32 cSinP) 32
    let numImN := Nat.shiftRight (Nat.mul ach32 cSinN) 32
    let gSq32 := Nat.shiftRight (Nat.mul g32 g32) 32
    let uNeg32 := Nat.sub gSq32 Q30N
    let uDiv := Nat.div uNeg32 15625
    let pP := if Nat.ble uDiv pi2_32 then Nat.sub pi2_32 uDiv else 0
    let pN := if Nat.ble uDiv pi2_32 then 0 else Nat.sub uDiv pi2_32
    let q32 := Nat.div g32 15625
    let denReP := Nat.div (Nat.mul 2 (Nat.shiftRight (Nat.mul uNeg32 pN) 32)) 125
    let denReN := Nat.div (Nat.mul 2 (Nat.add (Nat.shiftRight (Nat.mul uNeg32 pP) 32) (Nat.shiftRight (Nat.mul g32 q32) 32))) 125
    let denImP := Nat.div (Nat.mul 2 (Nat.shiftRight (Nat.mul g32 pP) 32)) 125
    let denImN := Nat.div (Nat.mul 2 (Nat.add (Nat.shiftRight (Nat.mul g32 pN) 32) (Nat.shiftRight (Nat.mul uNeg32 q32) 32))) 125
    let prodReP := Nat.shiftRight (Nat.add (Nat.add (Nat.mul cReP denReP) (Nat.mul cReN denReN)) (Nat.add (Nat.mul cImP denImN) (Nat.mul cImN denImP))) 32
    let prodReN := Nat.shiftRight (Nat.add (Nat.add (Nat.mul cReP denReN) (Nat.mul cReN denReP)) (Nat.add (Nat.mul cImP denImP) (Nat.mul cImN denImN))) 32
    let prodImP := Nat.shiftRight (Nat.add (Nat.add (Nat.mul cReP denImP) (Nat.mul cReN denImN)) (Nat.add (Nat.mul cImP denReP) (Nat.mul cImN denReN))) 32
    let prodImN := Nat.shiftRight (Nat.add (Nat.add (Nat.mul cReP denImN) (Nat.mul cReN denImP)) (Nat.add (Nat.mul cImP denReN) (Nat.mul cImN denReP))) 32
    let resRe := natDiff (Nat.add numReP prodReN) (Nat.add numReN prodReP)
    let resIm := natDiff (Nat.add numImP prodImN) (Nat.add numImN prodImP)
    let denMag := max (natDiff denReP denReN) (natDiff denImP denImN)
    Nat.ble (Nat.add (Nat.add resRe resIm) 16000) (Nat.shiftRight denMag 19)

def checkCoeffList : List Bracket → List (Nat × Nat) → Bool
  | [], [] => true
  | b :: bs, c :: cs => checkOneCoeff b c && checkCoeffList bs cs
  | _, _ => false

def checkCoeffTable300 : Bool := checkCoeffList active300 cTable300

/-! ### 3. Pure-`Nat` Adaptive Dyadic Bisection (`1,717` leaves, depth `≤ 13`) -/

def buildCPlusMinus : List Bracket → List (Nat × Nat) → List (Nat × Nat) × List (Nat × Nat)
  | [], _ => ([], [])
  | _, [] => ([], [])
  | b :: bs, c :: cs =>
    let cReP := if Nat.ble B_C32 c.1 then Nat.sub c.1 B_C32 else 0
    let cReN := if Nat.ble B_C32 c.1 then 0 else Nat.sub B_C32 c.1
    let cImP := if Nat.ble B_C32 c.2 then Nat.sub c.2 B_C32 else 0
    let cImN := if Nat.ble B_C32 c.2 then 0 else Nat.sub B_C32 c.2
    let trig := cosSinPos48 (Nat.div (gamma96 b) 125)
    let csReP := if Nat.ble B48 trig.re then Nat.shiftRight (Nat.sub trig.re B48) 18 else 0
    let csReN := if Nat.ble B48 trig.re then 0 else Nat.shiftRight (Nat.sub B48 trig.re) 18
    let csImP := if Nat.ble B48 trig.im then Nat.shiftRight (Nat.sub trig.im B48) 18 else 0
    let csImN := if Nat.ble B48 trig.im then 0 else Nat.shiftRight (Nat.sub B48 trig.im) 18
    let cpRe := Nat.shiftRight (Nat.sub (Nat.add (Nat.add (Nat.add (Nat.mul cReP csReP) (Nat.mul cReN csReN)) (Nat.add (Nat.mul cImP csImN) (Nat.mul cImN csImP))) (Nat.shiftLeft 1 62)) (Nat.add (Nat.add (Nat.mul cReP csReN) (Nat.mul cReN csReP)) (Nat.add (Nat.mul cImP csImP) (Nat.mul cImN csImN)))) 32
    let cpIm := Nat.shiftRight (Nat.sub (Nat.add (Nat.add (Nat.add (Nat.mul cReP csImP) (Nat.mul cReN csImN)) (Nat.add (Nat.mul cImP csReP) (Nat.mul cImN csReN))) (Nat.shiftLeft 1 62)) (Nat.add (Nat.add (Nat.mul cReP csImN) (Nat.mul cReN csImP)) (Nat.add (Nat.mul cImP csReN) (Nat.mul cImN csReP)))) 32
    let cmRe := Nat.shiftRight (Nat.sub (Nat.add (Nat.add (Nat.add (Nat.mul cReP csReP) (Nat.mul cReN csReN)) (Nat.add (Nat.mul cImP csImP) (Nat.mul cImN csImN))) (Nat.shiftLeft 1 62)) (Nat.add (Nat.add (Nat.mul cReP csReN) (Nat.mul cReN csReP)) (Nat.add (Nat.mul cImP csImN) (Nat.mul cImN csImP)))) 32
    let cmIm := Nat.shiftRight (Nat.sub (Nat.add (Nat.add (Nat.add (Nat.mul cImP csReP) (Nat.mul cImN csReN)) (Nat.add (Nat.mul cReP csImN) (Nat.mul cReN csImP))) (Nat.shiftLeft 1 62)) (Nat.add (Nat.add (Nat.mul cImP csReN) (Nat.mul cImN csReP)) (Nat.add (Nat.mul cReP csImP) (Nat.mul cReN csImN)))) 32
    let (ps, ms) := buildCPlusMinus bs cs
    ((cpRe, cpIm) :: ps, (cmRe, cmIm) :: ms)

def initRotorsSlice (bs : List Bracket) (k : Nat) : List (Nat × Nat) :=
  let midNum := Nat.add 373760 (Nat.mul (Nat.add (Nat.mul 2 k) 1) 5684)
  let mid96 := Nat.shiftLeft midNum 80
  bs.map fun b => cn48ToB30 (cosSinPos48 (Nat.shiftRight (Nat.mul (gamma96 b) mid96) 96))

def buildStepLevel (bs : List Bracket) (d : Nat) : List (Nat × Nat) :=
  let dw96 := Nat.shiftLeft 1421 (Nat.sub 84 d)
  bs.map fun b => cn48ToB30 (cosSinPos48 (Nat.shiftRight (Nat.mul (gamma96 b) dw96) 96))

def buildStepsFrom3 (bs : List Bracket) : List (List (Nat × Nat)) :=
  (List.range 10).map (fun j => buildStepLevel bs (Nat.add j 3))

@[inline] def dotReAux : List (Nat × Nat) → List (Nat × Nat) → Nat → Nat → Nat × Nat
  | [], _, accP, accN => (accP, accN)
  | _, [], accP, accN => (accP, accN)
  | z :: zs, c :: cs, accP, accN =>
    let accP' := Nat.add accP (Nat.add (Nat.mul z.1 c.1) (Nat.add (Nat.shiftLeft c.2 32) (Nat.shiftLeft z.2 30)))
    let accN' := Nat.add accN (Nat.add (Nat.mul z.2 c.2) (Nat.add (Nat.shiftLeft c.1 32) (Nat.shiftLeft z.1 30)))
    dotReAux zs cs accP' accN'

@[inline] def rotMulR (z w : Nat × Nat) : Nat × Nat :=
  let re := Nat.shiftRight (Nat.sub (Nat.add (Nat.add (Nat.mul z.1 w.1) (Nat.shiftLeft (Nat.add z.2 w.2) 32)) (Nat.shiftLeft 1 62)) (Nat.add (Nat.mul z.2 w.2) (Nat.shiftLeft (Nat.add z.1 w.1) 32))) 30
  let im := Nat.shiftRight (Nat.sub (Nat.add (Nat.add (Nat.add (Nat.mul z.1 w.2) (Nat.mul z.2 w.1)) (Nat.shiftLeft 1 65)) (Nat.shiftLeft 1 62)) (Nat.shiftLeft (Nat.add (Nat.add z.1 w.1) (Nat.add z.2 w.2)) 32)) 30
  (re, im)

@[inline] def rotMulL (z w : Nat × Nat) : Nat × Nat :=
  let re := Nat.shiftRight (Nat.sub (Nat.add (Nat.add (Nat.add (Nat.mul z.1 w.1) (Nat.mul z.2 w.2)) (Nat.shiftLeft 1 65)) (Nat.shiftLeft 1 62)) (Nat.shiftLeft (Nat.add (Nat.add z.1 w.1) (Nat.add z.2 w.2)) 32)) 30
  let im := Nat.shiftRight (Nat.sub (Nat.add (Nat.add (Nat.mul z.2 w.1) (Nat.shiftLeft (Nat.add z.1 w.2) 32)) (Nat.shiftLeft 1 62)) (Nat.add (Nat.mul z.1 w.2) (Nat.shiftLeft (Nat.add z.2 w.1) 32))) 30
  (re, im)

def mulRotorsR : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | [], _ => []
  | _, [] => []
  | z :: zs, w :: ws => rotMulR z w :: mulRotorsR zs ws

def mulRotorsL : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | [], _ => []
  | _, [] => []
  | z :: zs, w :: ws => rotMulL z w :: mulRotorsL zs ws

def sqLoQ30 (d aIdx : Nat) : Nat :=
  let y := Nat.shiftRight (Nat.shiftLeft (Nat.mul aIdx 5684) 17) d
  let y2 := Nat.shiftRight (Nat.mul y y) 30
  let y3 := Nat.shiftRight (Nat.mul y2 y) 30
  let y4 := Nat.shiftRight (Nat.mul y3 y) 30
  let poly := Nat.add (Nat.add (Nat.add (Nat.add Q30N y) (Nat.shiftRight y2 1)) (Nat.div y3 6)) (Nat.div y4 24)
  Nat.div (Nat.mul 17314 poly) 1000

def sqHiQ30 (d bIdx : Nat) : Nat :=
  let y := Nat.add (Nat.shiftRight (Nat.shiftLeft (Nat.mul bIdx 5684) 17) d) 1
  let y2 := Nat.add (Nat.shiftRight (Nat.mul y y) 30) 1
  let y3 := Nat.add (Nat.shiftRight (Nat.mul y2 y) 30) 1
  let y4 := Nat.add (Nat.shiftRight (Nat.mul y3 y) 30) 1
  let y5 := Nat.add (Nat.shiftRight (Nat.mul y4 y) 30) 1
  let poly := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add Q30N y) (Nat.shiftRight y2 1)) (Nat.div y3 6)) (Nat.div y4 24)) (Nat.div y5 40)) 5
  Nat.add (Nat.div (Nat.mul 17315 poly) 1000) 1

def checkLeaf (cPlus cMinus : List (Nat × Nat)) (d aIdx : Nat) (rots : List (Nat × Nat)) : Bool :=
  let (pP, pN) := dotReAux rots cPlus 0 0
  let (mP, mN) := dotReAux rots cMinus 0 0
  let sqL := sqLoQ30 d aIdx
  let sqH := sqHiQ30 d (Nat.add aIdx 1)
  let lipHalf := Nat.add (Nat.shiftRight (Nat.shiftLeft (Nat.mul 603 5684) 17) d) 2
  let invSq := Nat.add (Nat.div (Nat.shiftLeft 2 60) sqL) 1
  let xLInt := Nat.shiftRight (Nat.mul sqL sqL) 60
  let leftTerm := Nat.add (Nat.div (Nat.shiftLeft 153 30) (Nat.mul xLInt xLInt)) 1
  let upBase := Nat.add (Nat.add (Nat.add (Nat.add (Nat.div (Nat.mul sqH 808) 100000) 1) (Nat.add (Nat.div (Nat.mul 100401 (Nat.add TAIL_Q30 lipHalf)) 100000) 1)) invSq) leftTerm
  let dnBase := Nat.add (Nat.add (Nat.add (Nat.add (Nat.div (Nat.mul sqH 800) 100000) 1) (Nat.add TAIL_Q30 lipHalf)) invSq) leftTerm
  let upOk :=
    if Nat.ble pN pP then Nat.ble upBase (Nat.add LIM_Q30 (Nat.shiftRight (Nat.sub pP pN) 29))
    else
      let spNeg := Nat.add (Nat.shiftRight (Nat.sub pN pP) 29) 1
      Nat.ble (Nat.add upBase (Nat.add (Nat.div (Nat.mul 100401 spNeg) 100000) 1)) LIM_Q30
  let dnOk :=
    if Nat.ble mN mP then
      let smPos := Nat.add (Nat.shiftRight (Nat.sub mP mN) 29) 1
      Nat.ble (Nat.add dnBase smPos) LIM_Q30
    else
      let smNeg := Nat.shiftRight (Nat.sub mN mP) 29
      Nat.ble dnBase (Nat.add LIM_Q30 (Nat.div (Nat.mul 996 smNeg) 1000))
  upOk && dnOk

def checkDyadicAux (cPlus cMinus : List (Nat × Nat)) : List (List (Nat × Nat)) → Nat → Nat → List (Nat × Nat) → Bool
  | [], d, aIdx, rots => checkLeaf cPlus cMinus d aIdx rots
  | st :: rest, d, aIdx, rots =>
    if checkLeaf cPlus cMinus d aIdx rots then true
    else
      checkDyadicAux cPlus cMinus rest (Nat.add d 1) (Nat.mul 2 aIdx) (mulRotorsL rots st) &&
      checkDyadicAux cPlus cMinus rest (Nat.add d 1) (Nat.add (Nat.mul 2 aIdx) 1) (mulRotorsR rots st)

def checkSlice300 (k : Nat) : Bool :=
  let (cPlus, cMinus) := buildCPlusMinus active300 cTable300
  checkDyadicAux cPlus cMinus (buildStepsFrom3 active300) 3 k (initRotorsSlice active300 k)

end Buthe.Opt.Stage3EndToEndKernel

/-!
## Checked batch evaluation of dyadic intervals

The scalar definitions and the statements of all ten public theorems are unchanged.
A 96-bit lane stores the contribution of one dyadic descendant. The generic proof
below gives a one-way implication, so passing a finer cover suffices for the
original adaptive checker. No external computation supplies the answer.
-/

/-! Arithmetic of fixed-width lanes. The representation used in proofs is a
    finite base-2^96 expansion. The executable code never enumerates its digits. -/
namespace Buthe.Opt.Stage3EndToEndKernel.VerifiedBatch

abbrev Z := Nat × Nat
abbrev Pair := Z × Z
abbrev R : Nat := 2^96
abbrev cap : Nat := 2^40

def get (x i : Nat) : Nat :=
  Nat.land (Nat.shiftRight x (Nat.mul i 96)) (Nat.sub R 1)
def getZ (i : Nat) (z : Z) : Z := (get z.1 i, get z.2 i)

def units (n : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul n 96)) 1) (Nat.sub R 1)
def cut (n k x : Nat) : Nat :=
  Nat.land x (Nat.mul (units n) (Nat.sub (Nat.shiftLeft 1 k) 1))

def pack : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 + R * pack n (fun i => f (i+1))

variable {n k y : Nat} {f g : Nat → Nat}
theorem pack_congr (h : ∀ i, i < n → f i = g i) : pack n f = pack n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [pack, pack, h 0 (by omega), ih (f := fun i => f (i+1)) (g := fun i => g (i+1))
        (fun i hi => h (i+1) (by omega))]

theorem pack_zero (n : Nat) : pack n (fun _ => 0) = 0 := by
  induction n <;> simp_all [pack]

theorem pack_add (n : Nat) (f g : Nat → Nat) :
    pack n f + pack n g = pack n (fun i => f i + g i) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [pack,pack,pack,← ih (fun i => f (i+1)) (fun i => g (i+1)), Nat.mul_add]
    omega

theorem pack_mul (n : Nat) (f : Nat → Nat) (c : Nat) :
    pack n f * c = pack n (fun i => f i * c) := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, pack, Nat.add_mul, Nat.mul_assoc, ih]

theorem pack_join (n k : Nat) (f g : Nat → Nat) :
    pack n f + pack k g * 2 ^ (n * 96) =
    pack (n + k) (fun i => if i < n then f i else g (i-n)) := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    rw [Nat.succ_add, pack, pack, Nat.succ_mul n 96, Nat.pow_add, ← Nat.mul_assoc,
        Nat.mul_comm (pack k g * _), Nat.add_assoc, ← Nat.mul_add, ih]
    simp only [Nat.zero_lt_succ, ite_true, Nat.succ_lt_succ_iff, Nat.succ_sub_succ_eq_sub]

theorem units_pack (n : Nat) : units n = pack n (fun _ => 1) := by
  unfold units
  simp only [Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.one_mul, Nat.mul_eq, Nat.sub_eq]
  apply Nat.div_eq_of_eq_mul_left (by decide : 0 < R-1)
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have hp : 0 < 2 ^ (n * 96) := Nat.pow_pos (by decide)
    rw [pack, Nat.add_mul 1 (R * _) (R-1), Nat.mul_assoc R, ← ih, Nat.succ_mul n 96, Nat.pow_add,
        Nat.mul_comm (2 ^ (n * 96))]
    unfold R
    omega

-- A constructive mask identity keeps Classical.choice out of this module.
theorem mask_bit (n i : Nat) : Nat.testBit (2^n-1) i = decide (i < n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    have h : 0 < 2^n := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]
    cases i with
    | zero =>
      rw [Nat.testBit_eq_decide_div_mod_eq]
      simp only [Nat.pow_zero, Nat.div_one, Nat.zero_lt_succ, decide_true]
      exact decide_eq_true (by omega)
    | succ i =>
      rw [Nat.testBit_succ, show (2^n * 2 - 1) / 2 = 2^n - 1 by omega, ih]
      simp only [Nat.succ_lt_succ_iff]

theorem and_mod (x n : Nat) : x &&& (2^n - 1) = x % 2^n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, mask_bit, Nat.testBit_mod_two_pow, Bool.and_comm]

theorem get_eq (x i : Nat) : get x i = (x >>> (i*96)) % R := by
  simp only [get, Nat.land_eq, Nat.sub_eq, Nat.mul_eq, Nat.shiftRight_eq',
    R, and_mod]

theorem get_pack (h : ∀ i, i < n → f i < R) (i : Nat) (hi : i < n) :
    get (pack n f) i = f i := by
  rw [get_eq, Nat.shiftRight_eq_div_pow]
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    rw [pack]
    have h0 := h 0 (by omega)
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt h0]
    | succ i =>
      rw [Nat.succ_mul i 96, Nat.pow_add, Nat.mul_comm (2 ^ (i * 96)), ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ (by decide : 0 < R), Nat.div_eq_of_lt h0, Nat.zero_add]
      exact ih (f := fun j => f (j+1)) (fun j hj => h (j+1) (by omega)) i (by omega)

theorem cut_pack (hk : k ≤ 96) (n x : Nat) :
    cut n k x = pack n (fun i => (x >>> (i*96)) % 2^k) := by
  have ht : 2^k-1 < R := Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide))
      (Nat.pow_le_pow_right (by decide) hk)
  have hd : 2^k ∣ R := Nat.pow_dvd_pow 2 hk
  have aux : ∀ m v, v &&& pack m (fun _ => 2^k-1) = pack m (fun i => (v >>> (i*96)) % 2^k) := by
    intro m
    induction m with
    | zero =>
      intro v
      simp [pack]
    | succ m ih =>
      intro v
      rw [pack, pack, ← Nat.mod_add_div (v &&& _) R]
      have h1 : (v &&& (2^k-1 + R * pack m (fun _ => 2^k-1))) % R = v % 2^k := by
        rw [Nat.and_mod_two_pow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht,
            and_mod, Nat.mod_mod_of_dvd _ hd]
      have h2 : (2^k-1 + R * pack m (fun _ => 2^k-1)) >>> 96 =
          pack m (fun _ => 2^k-1) := by
        rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (by decide : 0 < R),
            Nat.div_eq_of_lt ht, Nat.zero_add]
      rw [h1, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib, h2, ih]
      simp only [Nat.zero_mul, Nat.shiftRight_zero]
      congr 2
      apply pack_congr
      intro i _
      rw [Nat.succ_mul, Nat.add_comm (i*96), Nat.shiftRight_add]
  simpa only [cut, Nat.land_eq, Nat.mul_eq, Nat.sub_eq, Nat.shiftLeft_eq',
    Nat.shiftLeft_eq, Nat.one_mul, units_pack, pack_mul] using aux n x

/-- Verify a lane-wise subtraction before dropping 30 low bits.
The low part plus the subtrahend must reconstruct the original word exactly.
The no-carry bound used to isolate each lane is proved in clip_sound. -/
def clip (n : Nat) (v : Z) : Option Nat :=
  let low := cut n 70 (Nat.sub v.1 v.2)
  if Nat.beq (Nat.add low v.2) v.1 then some (cut n 40 (Nat.shiftRight low 30))
  else none

def shiftSub (v : Z) := Nat.shiftRight (Nat.sub v.1 v.2) 30

theorem clip_sound {v : Nat → Z}
    (ha : ∀ i, i < n → (v i).1 < 2^84 ∧ (v i).2 < 2^84)
    (h : clip n (pack n (fun i => (v i).1), pack n (fun i => (v i).2)) = some y) :
    y = pack n (fun i => shiftSub (v i)) ∧ ∀ i, i < n → shiftSub (v i) < cap := by
  let a := pack n (fun i => (v i).1)
  let b := pack n (fun i => (v i).2)
  let l := cut n 70 (a - b)
  let t := fun i => ((a-b) >>> (i*96)) % 2^70
  have hl : l = pack n t := cut_pack (by decide : 70 ≤ 96) n (a-b)
  have ht : ∀ i, t i < 2^70 := fun i => Nat.mod_lt _ (by decide)
  change (if Nat.beq (l + b) a then some (cut n 40 (l >>> 30)) else none) = some y at h
  split at h
  · rename_i he
    have hv := Nat.eq_of_beq_eq_true he
    rw [hl] at hv
    unfold b a at hv
    rw [pack_add] at hv
    have heq (i : Nat) (hi : i < n) : t i = (v i).1 - (v i).2 := by
      have hc := congrArg (fun x => get x i) hv
      have hb (j : Nat) (hj : j < n) : t j + (v j).2 < R := by
        have hjt := ht j
        have hjv := (ha j hj).2
        unfold R
        omega
      have hA (j : Nat) (hj : j < n) : (v j).1 < R :=
        Nat.lt_trans (ha j hj).1 (by decide)
      simp only [get_pack (f := fun j => t j + (v j).2) hb i hi,
                 get_pack (f := fun j => (v j).1) hA i hi] at hc
      omega
    have bound (i : Nat) (hi : i < n) : shiftSub (v i) < cap := by
      unfold shiftSub
      rw [Nat.shiftRight_eq', Nat.sub_eq, ← heq i hi, Nat.shiftRight_eq_div_pow]
      have := ht i
      unfold cap
      omega
    refine ⟨?_, bound⟩
    rw [← Option.some.inj h, cut_pack (by decide : 40 ≤ 96)]
    apply pack_congr
    intro i hi
    have hget : (l >>> (i*96)) % R = t i := by
      rw [← get_eq, hl]
      exact get_pack (fun j _ => Nat.lt_trans (ht j) (by decide)) i hi
    rw [← Nat.shiftRight_add, Nat.add_comm, Nat.shiftRight_add,
        Nat.shiftRight_eq_div_pow _ 30]
    rw [← Nat.mod_mod_of_dvd ((l >>> (i*96)) / 2^30) (by decide : 2^40 ∣ 2^66),
        show (l >>> (i*96)) / 2^30 % 2^66 = (l >>> (i*96)) % R / 2^30 by
          unfold R
          omega, hget,
        heq i hi]
    rw [Nat.mod_eq_of_lt (show ((v i).1 - (v i).2) / 2^30 < 2^40 by
      simpa only [shiftSub, Nat.shiftRight_eq', Nat.sub_eq, Nat.shiftRight_eq_div_pow] using bound i hi)]
    simp only [shiftSub, Nat.shiftRight_eq', Nat.sub_eq, Nat.shiftRight_eq_div_pow]
  · contradiction
end Buthe.Opt.Stage3EndToEndKernel.VerifiedBatch

/-! Simultaneous left/right rotations of every lane. A guard on each subtraction
    checks the exact identity rebuilt from the low 70 bits of every difference. -/
namespace Buthe.Opt.Stage3EndToEndKernel.VerifiedBatch
open Buthe.Opt.Stage3EndToEndKernel
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def small (z : Z) : Prop := z.1 < cap ∧ z.2 < cap
def fits (z : Z) : Bool := Nat.blt z.1 cap && Nat.blt z.2 cap
theorem fitsOk {z : Z} (h : fits z = true) : small z := by
  simpa only [fits, Bool.and_eq_true, Nat.blt_eq, small] using h

def packZ (n : Nat) (f : Nat → Z) : Z :=
  (pack n (fun i => (f i).1), pack n (fun i => (f i).2))
def Good (n : Nat) (z : Z) : Prop :=
  ∃ f : Nat → Z, z = packZ n f ∧ ∀ i, i < n → small (f i)

variable {n : Nat} {z w y : Z} {f : Nat → Z}
theorem getZ_pack (h : ∀ i, i < n → small (f i)) (i : Nat) (hi : i < n) :
    getZ i (packZ n f) = f i := by
  unfold getZ packZ
  exact Prod.ext (get_pack (f := fun j => (f j).1)
      (fun j hj => Nat.lt_trans (h j hj).1 (by decide)) i hi)
    (get_pack (f := fun j => (f j).2)
      (fun j hj => Nat.lt_trans (h j hj).2 (by decide)) i hi)

/-- The two numerators and subtrahends of each biased Q30 rotation.
The left and right results share the four products. -/
def raw (u : Nat) (v w : Z) : Pair × Pair :=
  let c := u * 2^62
  let cc := u * 2^65 + c
  let X := u * w.1
  let Y := u * w.2
  let xx := v.1 * w.1
  let xy := v.1 * w.2
  let yx := v.2 * w.1
  let yy := v.2 * w.2
  let t := (v.1 + X + (v.2 + Y)) * 2^32
  let rr := (xx + (v.2 + Y) * 2^32 + c, yy + (v.1 + X) * 2^32)
  let ri := (xy + yx + cc, t)
  let lr := (xx + yy + cc, t)
  let li := (yx + (v.1 + Y) * 2^32 + c, xy + (v.2 + X) * 2^32)
  ((lr,li),(rr,ri))

def rawOK (v : Z) : Prop := v.1 < 2^84 ∧ v.2 < 2^84
theorem raw_bounds (hz : small z) (hw : small w) :
    rawOK (raw 1 z w).1.1 ∧ rawOK (raw 1 z w).1.2 ∧
    rawOK (raw 1 z w).2.1 ∧ rawOK (raw 1 z w).2.2 := by
  have xx := Nat.mul_le_mul (Nat.le_of_lt hz.1) (Nat.le_of_lt hw.1)
  have xy := Nat.mul_le_mul (Nat.le_of_lt hz.1) (Nat.le_of_lt hw.2)
  have yx := Nat.mul_le_mul (Nat.le_of_lt hz.2) (Nat.le_of_lt hw.1)
  have yy := Nat.mul_le_mul (Nat.le_of_lt hz.2) (Nat.le_of_lt hw.2)
  simp only [rawOK, raw,
    Nat.one_mul, small, cap] at *
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  all_goals omega

theorem raw_pack (n : Nat) (f : Nat → Z) (w : Z) :
    raw (units n) (packZ n f) w =
      ((packZ n (fun i => (raw 1 (f i) w).1.1), packZ n (fun i => (raw 1 (f i) w).1.2)),
       (packZ n (fun i => (raw 1 (f i) w).2.1), packZ n (fun i => (raw 1 (f i) w).2.2))) := by
  simp only [raw, packZ,
     units_pack, pack_mul, pack_add]

theorem rawL (z w : Z) :
    (shiftSub (raw 1 z w).1.1, shiftSub (raw 1 z w).1.2) = rotMulL z w := by
  simp only [raw, shiftSub, rotMulL, Nat.mul_eq, Nat.add_eq, Nat.one_mul, Nat.add_assoc, Nat.shiftLeft_eq', Nat.shiftLeft_eq]

theorem rawR (z w : Z) :
    (shiftSub (raw 1 z w).2.1, shiftSub (raw 1 z w).2.2) = rotMulR z w := by
  simp only [raw, shiftSub, rotMulR, Nat.mul_eq, Nat.add_eq, Nat.one_mul, Nat.add_assoc, Nat.shiftLeft_eq', Nat.shiftLeft_eq]

def join (n : Nat) (x y : Nat) : Nat :=
  Nat.add x (Nat.shiftLeft y (Nat.mul n 96))

def next (n : Nat) (z w : Z) : Option Z :=
  if fits w then
    let t := raw (units n) z w
    match clip n t.1.1, clip n t.1.2, clip n t.2.1, clip n t.2.2 with
    | some lr, some li, some rr, some ri => some (join n lr rr, join n li ri)
    | _, _, _, _ => none
  else none

theorem next_ok (hz : Good n z) (h : next n z w = some y) :
    Good (n+n) y ∧ ∀ i, i < n →
      getZ i y = rotMulL (getZ i z) w ∧ getZ (i+n) y = rotMulR (getZ i z) w := by
  obtain ⟨f, rfl, hf⟩ := hz
  unfold next at h
  split at h
  case isFalse => contradiction
  rename_i hw
  have hb := fun i hi => raw_bounds (hf i hi) (fitsOk hw)
  simp only [raw_pack] at h
  split at h
  case _ =>
    rename_i lr li rr ri h1 h2 h3 h4
    obtain ⟨e1,b1⟩ := clip_sound (v := fun i => (raw 1 (f i) w).1.1)
        (fun i hi => (hb i hi).1) h1
    obtain ⟨e2,b2⟩ := clip_sound (v := fun i => (raw 1 (f i) w).1.2)
        (fun i hi => (hb i hi).2.1) h2
    obtain ⟨e3,b3⟩ := clip_sound (v := fun i => (raw 1 (f i) w).2.1)
        (fun i hi => (hb i hi).2.2.1) h3
    obtain ⟨e4,b4⟩ := clip_sound (v := fun i => (raw 1 (f i) w).2.2)
        (fun i hi => (hb i hi).2.2.2) h4
    let g := fun i => if i < n then rotMulL (f i) w else rotMulR (f (i-n)) w
    have hg : ∀ i, i < n+n → small (g i) := by
      intro i hi
      dsimp only [g]
      split
      · rename_i il
        rw [← rawL]
        exact ⟨b1 i il, b2 i il⟩
      · have ir : i-n < n := by omega
        rw [← rawR]
        exact ⟨b3 _ ir, b4 _ ir⟩
    have ey : y = packZ (n+n) g := by
      rw [← Option.some.inj h, e1, e2, e3, e4]
      simp only [join, Nat.add_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.mul_eq, pack_join]
      apply Prod.ext
      · apply pack_congr
        intro i _
        dsimp [g]
        split <;> simp only [← rawL, ← rawR]
      · apply pack_congr
        intro i _
        dsimp [g]
        split <;> simp only [← rawL, ← rawR]
    refine ⟨⟨g, ey, hg⟩, fun i hi => ?_⟩
    rw [ey, getZ_pack hg i (by omega), getZ_pack hg (i+n) (by omega), getZ_pack hf i hi]
    simp [g, hi, show ¬ i+n < n by omega]
  all_goals contradiction
end Buthe.Opt.Stage3EndToEndKernel.VerifiedBatch

/-! The exact scalar dot-product sums are preserved by packing. -/
namespace Buthe.Opt.Stage3EndToEndKernel.VerifiedBatch
open Buthe.Opt.Stage3EndToEndKernel
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def AllGood (n : Nat) (zs : List Z) := ∀ z ∈ zs, Good n z
def AllSmall (zs : List Z) := ∀ z ∈ zs, small z
def row (i : Nat) (zs : List Z) : List Z := zs.map (getZ i)

variable {n i : Nat} {zs ws vs cs : List Z}
theorem init_ok (h : zs.all fits = true) : AllGood 1 zs ∧ row 0 zs = zs := by
  have hg : AllGood 1 zs := by
    intro z hz
    have hs := fitsOk (List.all_eq_true.mp h z hz)
    exact ⟨fun _ => z, by simp [packZ, pack], fun _ _ => hs⟩
  refine ⟨hg, ?_⟩
  unfold row
  refine Eq.trans ?_ (List.map_id' zs)
  apply List.map_congr_left
  intro z hz
  have hs := fitsOk (List.all_eq_true.mp h z hz)
  have h1 := Nat.lt_trans hs.1 (by decide : cap < R)
  have h2 := Nat.lt_trans hs.2 (by decide : cap < R)
  simp only [getZ, get_eq, Nat.zero_mul, Nat.shiftRight_zero, Nat.mod_eq_of_lt h1,
    Nat.mod_eq_of_lt h2]

theorem row_small (h : AllGood n zs) (hi : i < n) : AllSmall (row i zs) := by
  intro v hv
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
  obtain ⟨f,rfl,hf⟩ := h z hz
  rw [getZ_pack hf _ hi]
  exact hf _ hi

def expand (n : Nat) : List Z → List Z → Option (List Z)
  | z :: more, w :: rest =>
    match next n z w, expand n more rest with
    | some a, some as => some (a :: as)
    | _, _ => none
  | _, _ => some []

theorem expand_ok (hz : AllGood n zs) (he : expand n zs ws = some vs) :
    AllGood (n+n) vs ∧ ∀ i, i < n →
      row i vs = mulRotorsL (row i zs) ws ∧ row (i+n) vs = mulRotorsR (row i zs) ws := by
  induction zs generalizing ws vs with
  | nil =>
    cases ws <;> simp [expand] at he <;> subst vs <;>
      simp [AllGood, row, mulRotorsL, mulRotorsR]
  | cons z zs ih =>
    cases ws with
    | nil =>
      simp [expand] at he
      subst vs
      simp [AllGood, row, mulRotorsL, mulRotorsR]
    | cons w ws =>
      rw [expand] at he
      split at he
      · rename_i a as ha has
        cases he
        have h1 := next_ok (hz z (by simp)) ha
        have h2 := ih (fun v hv => hz v (List.mem_cons_of_mem z hv)) has
        constructor
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hmem
          · exact h1.1
          · exact h2.1 u hmem
        · intro j hj
          have hl := (h2.2 j hj).1
          have hr := (h2.2 j hj).2
          unfold row at hl hr
          simp only [row, List.map_cons, mulRotorsL, mulRotorsR, hl, hr,
            (h1.2 j hj).1, (h1.2 j hj).2, and_self]
      · contradiction

def packedDot (n : Nat) : List Z → List Z → Nat → Nat → Z
  | z :: more, c :: rest, p, q =>
    let pp := p + (z.1 * c.1 + (units n * c.2 * 2^32 + z.2 * 2^30))
    let qq := q + (z.2 * c.2 + (units n * c.1 * 2^32 + z.1 * 2^30))
    packedDot n more rest pp qq
  | _, _, p, q => (p,q)

set_option maxHeartbeats 250000
set_option maxRecDepth 512
theorem packedDot_eq (hz : AllGood n zs) (a b : Nat → Nat) :
    packedDot n zs cs (pack n a) (pack n b) =
      packZ n (fun j => dotReAux (row j zs) cs (a j) (b j)) := by
  induction zs generalizing a b cs with
  | nil => cases cs <;> rfl
  | cons z zs ih =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      have htail : AllGood n zs := fun u hu => hz u (List.mem_cons_of_mem z hu)
      obtain ⟨f, ez, hf⟩ := hz z (by simp)
      subst z
      unfold packedDot
      simp only [packZ, pack_mul, pack_add, units_pack, Nat.one_mul]
      rw [ih htail]
      apply Prod.ext <;> apply pack_congr <;> intro j hj <;>
        simp only [row, List.map_cons, (show getZ j (pack n (fun i => (f i).1), pack n (fun i => (f i).2)) = f j from getZ_pack hf j hj), dotReAux,
          Nat.add_eq, Nat.mul_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq]

theorem dot_bound (hz : AllSmall zs) (hcs : AllSmall cs) (p q : Nat) :
    (dotReAux zs cs p q).1 ≤ p + cs.length * 2^82 ∧
    (dotReAux zs cs p q).2 ≤ q + cs.length * 2^82 := by
  induction zs generalizing cs p q with
  | nil => cases cs <;> exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  | cons z zs ih =>
    cases cs with
    | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    | cons c cs =>
      have sz := hz z (by simp)
      have sc := hcs c (by simp)
      have xx := Nat.mul_le_mul (Nat.le_of_lt sz.1) (Nat.le_of_lt sc.1)
      have yy := Nat.mul_le_mul (Nat.le_of_lt sz.2) (Nat.le_of_lt sc.2)
      have hi := ih (fun u hu => hz u (List.mem_cons_of_mem z hu))
                    (cs := cs) (fun u hu => hcs u (List.mem_cons_of_mem c hu))
                    (p + (z.1 * c.1 + (c.2 * 2^32 + z.2 * 2^30)))
                    (q + (z.2 * c.2 + (c.1 * 2^32 + z.1 * 2^30)))
      simp only [dotReAux, Nat.add_eq, Nat.mul_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq,
        List.length_cons]
      simp only [small, cap] at sz sc xx yy
      constructor <;> omega

def validCoeffs (cs : List Z) : Bool := Nat.ble cs.length 300 && cs.all fits

theorem dot_ok (hz : AllGood n zs) (hc : validCoeffs cs = true) (hi : i < n) :
    getZ i (packedDot n zs cs 0 0) = dotReAux (row i zs) cs 0 0 := by
  obtain ⟨hl,ha⟩ := Bool.and_eq_true_iff.mp hc
  have hlen := Nat.le_of_ble_eq_true hl
  have hcs : AllSmall cs := fun c h => fitsOk (List.all_eq_true.mp ha c h)
  have h := packedDot_eq (cs := cs) hz (fun _ => 0) (fun _ => 0)
  rw [pack_zero] at h
  rw [h]
  apply Prod.ext <;> apply get_pack _ _ hi <;> intro j hj <;>
    have hh := dot_bound (row_small hz hj) hcs 0 0 <;> dsimp only [R] <;> omega

end Buthe.Opt.Stage3EndToEndKernel.VerifiedBatch

/-! Verified replacement of a single dyadic slice. Only the strategy for
    producing the two dot products and traversing the tree changes. -/
namespace Buthe.Opt.Stage3EndToEndKernel.VerifiedBatch
open Buthe.Opt.Stage3EndToEndKernel
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

def atLane (a : Pair) (j : Nat) : Pair :=
  (getZ j a.1, getZ j a.2)

-- The final scalar tests are definitionally the same as checkLeaf.
-- The base case of collect_sound below checks that correspondence by conversion.
def checkValues (d aIdx : Nat) (v : Pair) : Bool :=
  let ((pP,pN),(mP,mN)) := v
  let sqL := sqLoQ30 d aIdx
  let sqH := sqHiQ30 d (Nat.add aIdx 1)
  let lipHalf := Nat.add (Nat.shiftRight (Nat.shiftLeft (Nat.mul 603 5684) 17) d) 2
  let invSq := Nat.add (Nat.div (Nat.shiftLeft 2 60) sqL) 1
  let xLInt := Nat.shiftRight (Nat.mul sqL sqL) 60
  let leftTerm := Nat.add (Nat.div (Nat.shiftLeft 153 30) (Nat.mul xLInt xLInt)) 1
  let upBase := Nat.add (Nat.add (Nat.add (Nat.add (Nat.div (Nat.mul sqH 808) 100000) 1) (Nat.add (Nat.div (Nat.mul 100401 (Nat.add TAIL_Q30 lipHalf)) 100000) 1)) invSq) leftTerm
  let dnBase := Nat.add (Nat.add (Nat.add (Nat.add (Nat.div (Nat.mul sqH 800) 100000) 1) (Nat.add TAIL_Q30 lipHalf)) invSq) leftTerm
  let upOk :=
    if Nat.ble pN pP then Nat.ble upBase (Nat.add LIM_Q30 (Nat.shiftRight (Nat.sub pP pN) 29))
    else
      let spNeg := Nat.add (Nat.shiftRight (Nat.sub pN pP) 29) 1
      Nat.ble (Nat.add upBase (Nat.add (Nat.div (Nat.mul 100401 spNeg) 100000) 1)) LIM_Q30
  let dnOk :=
    if Nat.ble mN mP then
      let smPos := Nat.add (Nat.shiftRight (Nat.sub mP mN) 29) 1
      Nat.ble (Nat.add dnBase smPos) LIM_Q30
    else
      let smNeg := Nat.shiftRight (Nat.sub mN mP) 29
      Nat.ble dnBase (Nat.add LIM_Q30 (Nat.div (Nat.mul 996 smNeg) 1000))
  upOk && dnOk

-- Map dyadic path bits to the corresponding lane in the packed word.
def allLeaves (v : Pair) (d : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, a, j, _ => checkValues d a (atLane v j)
  | n + 1, a, j, b =>
    allLeaves v d n (Nat.mul 2 a) j (Nat.add b b) &&
    allLeaves v d n (Nat.add (Nat.mul 2 a) 1) (Nat.add j b) (Nat.add b b)

def collect (p m : List Z) : Nat → Nat → List (List Z) → List Z → Option Pair
  | 0, n, _, zs => some (packedDot n zs p 0 0, packedDot n zs m 0 0)
  | _+1, _, [], _ => none
  | l+1, n, s :: rest, zs =>
    match expand n zs s with
    | none => none
    | some ys => collect p m l (Nat.add n n) rest ys

def verify (p m : List Z) (ss : List (List Z)) (k l : Nat) (zs : List Z) : Bool :=
  if validCoeffs p && validCoeffs m && zs.all fits then
    match collect p m l 1 ss zs with
    | some v => allLeaves v (Nat.add 3 l) l k 0 1
    | none => false
  else false

def check (k l : Nat) : Bool :=
  let (p,m) := buildCPlusMinus active300 cTable300
  verify p m (buildStepsFrom3 active300) k l (initRotorsSlice active300 k)

theorem use_leaf {p m zs : List Z} {ss : List (List Z)} {d a : Nat}
    (h : checkLeaf p m d a zs = true) : checkDyadicAux p m ss d a zs = true := by
  cases ss <;> simp only [checkDyadicAux,h,ite_true]

theorem use_children {p m zs s : List Z} {ss : List (List Z)} {d a : Nat}
    (hl : checkDyadicAux p m ss (d+1) (2*a) (mulRotorsL zs s) = true)
    (hr : checkDyadicAux p m ss (d+1) (2*a+1) (mulRotorsR zs s) = true) :
    checkDyadicAux p m (s :: ss) d a zs = true := by
  simp only [checkDyadicAux, Nat.add_eq, Nat.mul_eq, hl, hr, Bool.and_self, ite_self]

theorem collect_sound {p m zs : List Z} {ss : List (List Z)}
    {v : Pair} {i n d a l : Nat} (hp : validCoeffs p = true) (hm : validCoeffs m = true)
    (hz : AllGood n zs) (hi : i < n) (hv : collect p m l n ss zs = some v)
    (ha : allLeaves v (d+l) l a i n = true) :
    checkDyadicAux p m ss d a (row i zs) = true := by
  induction l generalizing n d a i zs ss with
  | zero =>
    simp only [collect, Option.some.injEq] at hv
    subst v
    simp only [allLeaves, atLane, dot_ok hz hp hi, dot_ok hz hm hi, Nat.add_zero] at ha
    apply use_leaf
    exact ha
  | succ l ih =>
    cases ss with
    | nil => simp [collect] at hv
    | cons s ss =>
      unfold collect at hv
      split at hv
      · contradiction
      · rename_i ys he
        have hs := expand_ok hz he
        simp only [allLeaves, Nat.add_eq, Nat.mul_eq, Bool.and_eq_true] at ha
        rw [show d + (l+1) = d+1+l by omega] at ha
        have hl := ih hs.1 (show i < n+n by omega) hv ha.1
        have hr := ih hs.1 (show i+n < n+n by omega) hv ha.2
        rw [(hs.2 i hi).1] at hl
        rw [(hs.2 i hi).2] at hr
        exact use_children hl hr

theorem verify_sound {p m zs : List Z} {ss : List (List Z)} {k l : Nat}
    (h : verify p m ss k l zs = true) : checkDyadicAux p m ss 3 k zs = true := by
  unfold verify at h
  split at h
  case isFalse => contradiction
  rename_i hg
  simp only [Bool.and_eq_true] at hg
  have hs := init_ok hg.2
  split at h
  · rename_i v hv
    have hh := collect_sound (d := 3) hg.1.1 hg.1.2 hs.1 (by decide : 0 < 1) hv h
    rw [hs.2] at hh
    exact hh
  · contradiction

/-- A successful fixed-depth packed cover certifies the original adaptive checker. -/
theorem check_sound {k l : Nat} (h : check k l = true) : checkSlice300 k = true := by
  unfold check at h
  unfold checkSlice300
  exact verify_sound h

end Buthe.Opt.Stage3EndToEndKernel.VerifiedBatch

namespace Buthe.Opt.Stage3EndToEndKernel
set_option maxRecDepth 262144
set_option maxHeartbeats 0
theorem high500_ok : checkHigh500 = true := by decide +kernel
theorem coeffs300_ok : checkCoeffTable300 = true := by decide +kernel
#print axioms high500_ok
#print axioms coeffs300_ok

-- Groups of four amortize the common tables while bounding the reduction cache.
-- The last argument is a number of extra bisections from depth 3.
private theorem batch_0_3 :
    ((VerifiedBatch.check 0 9 && VerifiedBatch.check 1 8) &&
     (VerifiedBatch.check 2 9 && VerifiedBatch.check 3 9)) = true := by decide +kernel
#print axioms batch_0_3
theorem dyadic_s0_ok : checkSlice300 0 = true :=
  VerifiedBatch.check_sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batch_0_3).1).1
#print axioms dyadic_s0_ok
theorem dyadic_s1_ok : checkSlice300 1 = true :=
  VerifiedBatch.check_sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batch_0_3).1).2
#print axioms dyadic_s1_ok
theorem dyadic_s2_ok : checkSlice300 2 = true :=
  VerifiedBatch.check_sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batch_0_3).2).1
#print axioms dyadic_s2_ok
theorem dyadic_s3_ok : checkSlice300 3 = true :=
  VerifiedBatch.check_sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batch_0_3).2).2
#print axioms dyadic_s3_ok

private theorem batch_4_7 :
    ((VerifiedBatch.check 4 9 && VerifiedBatch.check 5 9) &&
     (VerifiedBatch.check 6 8 && VerifiedBatch.check 7 10)) = true := by decide +kernel
#print axioms batch_4_7
theorem dyadic_s4_ok : checkSlice300 4 = true :=
  VerifiedBatch.check_sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batch_4_7).1).1
#print axioms dyadic_s4_ok
theorem dyadic_s5_ok : checkSlice300 5 = true :=
  VerifiedBatch.check_sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batch_4_7).1).2
#print axioms dyadic_s5_ok
theorem dyadic_s6_ok : checkSlice300 6 = true :=
  VerifiedBatch.check_sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batch_4_7).2).1
#print axioms dyadic_s6_ok
theorem dyadic_s7_ok : checkSlice300 7 = true :=
  VerifiedBatch.check_sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batch_4_7).2).2
#print axioms dyadic_s7_ok

#print axioms VerifiedBatch.check_sound
end Buthe.Opt.Stage3EndToEndKernel
