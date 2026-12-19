import Joins.G01
import Joins.G02
import Joins.G03
import Joins.G04
import Joins.G05
import Joins.G06
import Joins.G07
import Joins.G08
import Joins.G09
import Joins.G10
import Joins.G11
import Joins.G12
import Joins.G13
import Joins.G14
import Joins.G15
import Joins.G16
import Joins.G17
import Joins.G18
import Joins.G19
import Joins.G20
import Joins.G21
import Joins.G22
import Joins.G23
import Joins.G24
import Joins.G25
import Joins.G26
import Joins.G27
import Joins.G28
import Joins.G29
import Joins.G30
import Joins.G31
import Joins.G32
import Joins.G33
import Joins.G34
import Joins.G35
import Joins.G36
import Joins.G37
import Joins.G38
import Joins.G39
import Joins.G40
import Joins.G41
import Joins.G42
import Joins.G43
import Joins.G44
import Joins.G45
import Joins.G46
import Joins.G47
import Joins.G48
import Joins.G49
import Joins.G50
import Joins.G51
import Joins.G52
import Joins.G53
import Joins.G54
import Joins.G55
import Joins.G56
import Joins.G57
import Joins.G58
import Joins.G59
import Joins.G60
import Joins.G61
import Joins.G62
import Joins.G63
import Joins.G64
import Joins.G65
import Joins.G66
import Joins.G67
import Joins.G68
import Joins.G69
import Joins.G70
import Joins.G71
import Joins.G72
import Joins.G73
import Joins.G74
import Joins.G75
import Joins.G76
import Joins.G77
import Joins.G78
import Joins.G79
import Joins.G80
import Joins.G81
import Joins.G82
import Joins.G83
import Joins.G84
import Joins.G85
import Joins.G86
import Joins.G87
import Joins.G88
import Joins.G89
import Joins.G90
import Joins.G91
import Joins.G92
import Joins.G93
import Joins.G94

namespace Direct300

-- S0001 through S0001
def band11 : Schedule 16384 5766770 17905 11683488 :=
  G01.b11

-- S0002 through S0003
def band12 : Schedule 5766770 16000000 11683488 35014654 :=
  G01.b12

-- S0004 through S0005
def band13 : Schedule 16000000 27000000 35014654 61335722 :=
  G01.b13

-- S0006 through S0056
def band15 : Schedule 27000000 250000000 61335722 656478109 :=
  G01.b15

-- S0057 through S0401
def band16 : Schedule 250000000 1600000000 656478109 4674162293 :=
  (.join
    (.join G01.b16 G02.b16)
    (.join
      G03.b16
      (.join G04.b16 G05.b16)))

-- S0402 through S1193
def band17 : Schedule 1600000000 4500000000 4674162293 13886682231 :=
  (.join
    (.join
      (.join G05.b17 G06.b17)
      (.join G07.b17 G08.b17))
    (.join
      (.join G09.b17 G10.b17)
      (.join G11.b17 G12.b17)))

-- S1194 through S4370
def band18 : Schedule 4500000000 15500000000 13886682231 50882877185 :=
  (.join
    (.join
      (.join
        (.join
          (.join G12.b18 G13.b18)
          (.join G14.b18 G15.b18))
        (.join
          (.join G16.b18 G17.b18)
          (.join G18.b18 G19.b18)))
      (.join
        (.join
          (.join G20.b18 G21.b18)
          (.join G22.b18 G23.b18))
        (.join
          (.join G24.b18 G25.b18)
          (.join G26.b18 G27.b18))))
    (.join
      (.join
        (.join
          (.join G28.b18 G29.b18)
          (.join G30.b18 G31.b18))
        (.join
          (.join G32.b18 G33.b18)
          (.join G34.b18 G35.b18)))
      (.join
        (.join
          (.join G36.b18 G37.b18)
          (.join G38.b18 G39.b18))
        (.join
          (.join G40.b18 G41.b18)
          (.join
            G42.b18
            (.join G43.b18 G44.b18))))))

-- S4371 through S9400
def band19 : Schedule 15500000000 32200000000 50882877185 109451942696 :=
  (.join
    (.join
      (.join
        (.join
          (.join
            G44.b19
            (.join G45.b19 G46.b19))
          (.join
            G47.b19
            (.join G48.b19 G49.b19)))
        (.join
          (.join
            G50.b19
            (.join G51.b19 G52.b19))
          (.join
            G53.b19
            (.join G54.b19 G55.b19))))
      (.join
        (.join
          (.join
            G56.b19
            (.join G57.b19 G58.b19))
          (.join
            G59.b19
            (.join G60.b19 G61.b19)))
        (.join
          (.join
            G62.b19
            (.join G63.b19 G64.b19))
          (.join
            (.join G65.b19 G66.b19)
            (.join G67.b19 G68.b19)))))
    (.join
      (.join
        (.join
          (.join
            G69.b19
            (.join G70.b19 G71.b19))
          (.join
            G72.b19
            (.join G73.b19 G74.b19)))
        (.join
          (.join
            G75.b19
            (.join G76.b19 G77.b19))
          (.join
            (.join G78.b19 G79.b19)
            (.join G80.b19 G81.b19))))
      (.join
        (.join
          (.join
            G82.b19
            (.join G83.b19 G84.b19))
          (.join
            G85.b19
            (.join G86.b19 G87.b19)))
        (.join
          (.join
            G88.b19
            (.join G89.b19 G90.b19))
          (.join
            (.join G91.b19 G92.b19)
            (.join G93.b19 G94.b19))))))

def full : Schedule 16384 32200000000 17905 109451942696 :=
  ((((((band11.join band12).join band13).join band15).join band16).join band17).join band18).join band19

end Direct300
