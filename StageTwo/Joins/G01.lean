import windows.«S0001-S0100».S0001
import windows.«S0001-S0100».S0002
import windows.«S0001-S0100».S0003
import windows.«S0001-S0100».S0004
import windows.«S0001-S0100».S0005
import windows.«S0001-S0100».S0006
import windows.«S0001-S0100».S0007
import windows.«S0001-S0100».S0008
import windows.«S0001-S0100».S0009
import windows.«S0001-S0100».S0010
import windows.«S0001-S0100».S0011
import windows.«S0001-S0100».S0012
import windows.«S0001-S0100».S0013
import windows.«S0001-S0100».S0014
import windows.«S0001-S0100».S0015
import windows.«S0001-S0100».S0016
import windows.«S0001-S0100».S0017
import windows.«S0001-S0100».S0018
import windows.«S0001-S0100».S0019
import windows.«S0001-S0100».S0020
import windows.«S0001-S0100».S0021
import windows.«S0001-S0100».S0022
import windows.«S0001-S0100».S0023
import windows.«S0001-S0100».S0024
import windows.«S0001-S0100».S0025
import windows.«S0001-S0100».S0026
import windows.«S0001-S0100».S0027
import windows.«S0001-S0100».S0028
import windows.«S0001-S0100».S0029
import windows.«S0001-S0100».S0030
import windows.«S0001-S0100».S0031
import windows.«S0001-S0100».S0032
import windows.«S0001-S0100».S0033
import windows.«S0001-S0100».S0034
import windows.«S0001-S0100».S0035
import windows.«S0001-S0100».S0036
import windows.«S0001-S0100».S0037
import windows.«S0001-S0100».S0038
import windows.«S0001-S0100».S0039
import windows.«S0001-S0100».S0040
import windows.«S0001-S0100».S0041
import windows.«S0001-S0100».S0042
import windows.«S0001-S0100».S0043
import windows.«S0001-S0100».S0044
import windows.«S0001-S0100».S0045
import windows.«S0001-S0100».S0046
import windows.«S0001-S0100».S0047
import windows.«S0001-S0100».S0048
import windows.«S0001-S0100».S0049
import windows.«S0001-S0100».S0050
import windows.«S0001-S0100».S0051
import windows.«S0001-S0100».S0052
import windows.«S0001-S0100».S0053
import windows.«S0001-S0100».S0054
import windows.«S0001-S0100».S0055
import windows.«S0001-S0100».S0056
import windows.«S0001-S0100».S0057
import windows.«S0001-S0100».S0058
import windows.«S0001-S0100».S0059
import windows.«S0001-S0100».S0060
import windows.«S0001-S0100».S0061
import windows.«S0001-S0100».S0062
import windows.«S0001-S0100».S0063
import windows.«S0001-S0100».S0064
import windows.«S0001-S0100».S0065
import windows.«S0001-S0100».S0066
import windows.«S0001-S0100».S0067
import windows.«S0001-S0100».S0068
import windows.«S0001-S0100».S0069
import windows.«S0001-S0100».S0070
import windows.«S0001-S0100».S0071
import windows.«S0001-S0100».S0072
import windows.«S0001-S0100».S0073
import windows.«S0001-S0100».S0074
import windows.«S0001-S0100».S0075
import windows.«S0001-S0100».S0076
import windows.«S0001-S0100».S0077
import windows.«S0001-S0100».S0078
import windows.«S0001-S0100».S0079
import windows.«S0001-S0100».S0080
import windows.«S0001-S0100».S0081
import windows.«S0001-S0100».S0082
import windows.«S0001-S0100».S0083
import windows.«S0001-S0100».S0084
import windows.«S0001-S0100».S0085
import windows.«S0001-S0100».S0086
import windows.«S0001-S0100».S0087
import windows.«S0001-S0100».S0088
import windows.«S0001-S0100».S0089
import windows.«S0001-S0100».S0090
import windows.«S0001-S0100».S0091
import windows.«S0001-S0100».S0092
import windows.«S0001-S0100».S0093
import windows.«S0001-S0100».S0094
import windows.«S0001-S0100».S0095
import windows.«S0001-S0100».S0096
import windows.«S0001-S0100».S0097
import windows.«S0001-S0100».S0098
import windows.«S0001-S0100».S0099
import windows.«S0001-S0100».S0100

namespace Direct300.G01

def b11 : Schedule 16384 5766770 17905 11683488 :=
  S0001.plan

def b12 : Schedule 5766770 16000000 11683488 35014654 :=
  (.join S0002.plan S0003.plan)

def b13 : Schedule 16000000 27000000 35014654 61335722 :=
  (.join S0004.plan S0005.plan)

def b15 : Schedule 27000000 250000000 61335722 656478109 :=
  (.join
    (.join
      (.join
        (.join
          (.join
            S0006.plan
            (.join S0007.plan S0008.plan))
          (.join
            S0009.plan
            (.join S0010.plan S0011.plan)))
        (.join
          (.join
            S0012.plan
            (.join S0013.plan S0014.plan))
          (.join
            S0015.plan
            (.join S0016.plan S0017.plan))))
      (.join
        (.join
          (.join
            S0018.plan
            (.join S0019.plan S0020.plan))
          (.join
            S0021.plan
            (.join S0022.plan S0023.plan)))
        (.join
          (.join
            S0024.plan
            (.join S0025.plan S0026.plan))
          (.join
            (.join S0027.plan S0028.plan)
            (.join S0029.plan S0030.plan)))))
    (.join
      (.join
        (.join
          (.join
            S0031.plan
            (.join S0032.plan S0033.plan))
          (.join
            S0034.plan
            (.join S0035.plan S0036.plan)))
        (.join
          (.join
            S0037.plan
            (.join S0038.plan S0039.plan))
          (.join
            (.join S0040.plan S0041.plan)
            (.join S0042.plan S0043.plan))))
      (.join
        (.join
          (.join
            S0044.plan
            (.join S0045.plan S0046.plan))
          (.join
            S0047.plan
            (.join S0048.plan S0049.plan)))
        (.join
          (.join
            S0050.plan
            (.join S0051.plan S0052.plan))
          (.join
            (.join S0053.plan S0054.plan)
            (.join S0055.plan S0056.plan))))))

def b16 : Schedule 250000000 429206189 656478109 1163977974 :=
  (.join
    (.join
      (.join
        (.join
          (.join S0057.plan S0058.plan)
          (.join
            S0059.plan
            (.join S0060.plan S0061.plan)))
        (.join
          (.join
            S0062.plan
            (.join S0063.plan S0064.plan))
          (.join
            S0065.plan
            (.join S0066.plan S0067.plan))))
      (.join
        (.join
          (.join S0068.plan S0069.plan)
          (.join
            S0070.plan
            (.join S0071.plan S0072.plan)))
        (.join
          (.join
            S0073.plan
            (.join S0074.plan S0075.plan))
          (.join
            S0076.plan
            (.join S0077.plan S0078.plan)))))
    (.join
      (.join
        (.join
          (.join S0079.plan S0080.plan)
          (.join
            S0081.plan
            (.join S0082.plan S0083.plan)))
        (.join
          (.join
            S0084.plan
            (.join S0085.plan S0086.plan))
          (.join
            S0087.plan
            (.join S0088.plan S0089.plan))))
      (.join
        (.join
          (.join S0090.plan S0091.plan)
          (.join
            S0092.plan
            (.join S0093.plan S0094.plan)))
        (.join
          (.join
            S0095.plan
            (.join S0096.plan S0097.plan))
          (.join
            S0098.plan
            (.join S0099.plan S0100.plan))))))

end Direct300.G01
