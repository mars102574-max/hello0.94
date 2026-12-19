import windows.«S7001-S7100».S7001
import windows.«S7001-S7100».S7002
import windows.«S7001-S7100».S7003
import windows.«S7001-S7100».S7004
import windows.«S7001-S7100».S7005
import windows.«S7001-S7100».S7006
import windows.«S7001-S7100».S7007
import windows.«S7001-S7100».S7008
import windows.«S7001-S7100».S7009
import windows.«S7001-S7100».S7010
import windows.«S7001-S7100».S7011
import windows.«S7001-S7100».S7012
import windows.«S7001-S7100».S7013
import windows.«S7001-S7100».S7014
import windows.«S7001-S7100».S7015
import windows.«S7001-S7100».S7016
import windows.«S7001-S7100».S7017
import windows.«S7001-S7100».S7018
import windows.«S7001-S7100».S7019
import windows.«S7001-S7100».S7020
import windows.«S7001-S7100».S7021
import windows.«S7001-S7100».S7022
import windows.«S7001-S7100».S7023
import windows.«S7001-S7100».S7024
import windows.«S7001-S7100».S7025
import windows.«S7001-S7100».S7026
import windows.«S7001-S7100».S7027
import windows.«S7001-S7100».S7028
import windows.«S7001-S7100».S7029
import windows.«S7001-S7100».S7030
import windows.«S7001-S7100».S7031
import windows.«S7001-S7100».S7032
import windows.«S7001-S7100».S7033
import windows.«S7001-S7100».S7034
import windows.«S7001-S7100».S7035
import windows.«S7001-S7100».S7036
import windows.«S7001-S7100».S7037
import windows.«S7001-S7100».S7038
import windows.«S7001-S7100».S7039
import windows.«S7001-S7100».S7040
import windows.«S7001-S7100».S7041
import windows.«S7001-S7100».S7042
import windows.«S7001-S7100».S7043
import windows.«S7001-S7100».S7044
import windows.«S7001-S7100».S7045
import windows.«S7001-S7100».S7046
import windows.«S7001-S7100».S7047
import windows.«S7001-S7100».S7048
import windows.«S7001-S7100».S7049
import windows.«S7001-S7100».S7050
import windows.«S7001-S7100».S7051
import windows.«S7001-S7100».S7052
import windows.«S7001-S7100».S7053
import windows.«S7001-S7100».S7054
import windows.«S7001-S7100».S7055
import windows.«S7001-S7100».S7056
import windows.«S7001-S7100».S7057
import windows.«S7001-S7100».S7058
import windows.«S7001-S7100».S7059
import windows.«S7001-S7100».S7060
import windows.«S7001-S7100».S7061
import windows.«S7001-S7100».S7062
import windows.«S7001-S7100».S7063
import windows.«S7001-S7100».S7064
import windows.«S7001-S7100».S7065
import windows.«S7001-S7100».S7066
import windows.«S7001-S7100».S7067
import windows.«S7001-S7100».S7068
import windows.«S7001-S7100».S7069
import windows.«S7001-S7100».S7070
import windows.«S7001-S7100».S7071
import windows.«S7001-S7100».S7072
import windows.«S7001-S7100».S7073
import windows.«S7001-S7100».S7074
import windows.«S7001-S7100».S7075
import windows.«S7001-S7100».S7076
import windows.«S7001-S7100».S7077
import windows.«S7001-S7100».S7078
import windows.«S7001-S7100».S7079
import windows.«S7001-S7100».S7080
import windows.«S7001-S7100».S7081
import windows.«S7001-S7100».S7082
import windows.«S7001-S7100».S7083
import windows.«S7001-S7100».S7084
import windows.«S7001-S7100».S7085
import windows.«S7001-S7100».S7086
import windows.«S7001-S7100».S7087
import windows.«S7001-S7100».S7088
import windows.«S7001-S7100».S7089
import windows.«S7001-S7100».S7090
import windows.«S7001-S7100».S7091
import windows.«S7001-S7100».S7092
import windows.«S7001-S7100».S7093
import windows.«S7001-S7100».S7094
import windows.«S7001-S7100».S7095
import windows.«S7001-S7100».S7096
import windows.«S7001-S7100».S7097
import windows.«S7001-S7100».S7098
import windows.«S7001-S7100».S7099
import windows.«S7001-S7100».S7100

namespace Direct300.G71

def b19 : Schedule 24298944338 24630250727 81506464123 82670859063 :=
  (.join
    (.join
      (.join
        (.join
          (.join
            (.join
              S7001.plan
              (.join S7002.plan S7003.plan))
            (.join
              S7004.plan
              (.join S7005.plan S7006.plan)))
          (.join
            (.join
              S7007.plan
              (.join S7008.plan S7009.plan))
            (.join
              S7010.plan
              (.join S7011.plan S7012.plan))))
        (.join
          (.join
            (.join
              S7013.plan
              (.join S7014.plan S7015.plan))
            (.join
              S7016.plan
              (.join S7017.plan S7018.plan)))
          (.join
            (.join
              S7019.plan
              (.join S7020.plan S7021.plan))
            (.join
              (.join S7022.plan S7023.plan)
              (.join S7024.plan S7025.plan)))))
      (.join
        (.join
          (.join
            (.join
              S7026.plan
              (.join S7027.plan S7028.plan))
            (.join
              S7029.plan
              (.join S7030.plan S7031.plan)))
          (.join
            (.join
              S7032.plan
              (.join S7033.plan S7034.plan))
            (.join
              S7035.plan
              (.join S7036.plan S7037.plan))))
        (.join
          (.join
            (.join
              S7038.plan
              (.join S7039.plan S7040.plan))
            (.join
              S7041.plan
              (.join S7042.plan S7043.plan)))
          (.join
            (.join
              S7044.plan
              (.join S7045.plan S7046.plan))
            (.join
              (.join S7047.plan S7048.plan)
              (.join S7049.plan S7050.plan))))))
    (.join
      (.join
        (.join
          (.join
            (.join
              S7051.plan
              (.join S7052.plan S7053.plan))
            (.join
              S7054.plan
              (.join S7055.plan S7056.plan)))
          (.join
            (.join
              S7057.plan
              (.join S7058.plan S7059.plan))
            (.join
              S7060.plan
              (.join S7061.plan S7062.plan))))
        (.join
          (.join
            (.join
              S7063.plan
              (.join S7064.plan S7065.plan))
            (.join
              S7066.plan
              (.join S7067.plan S7068.plan)))
          (.join
            (.join
              S7069.plan
              (.join S7070.plan S7071.plan))
            (.join
              (.join S7072.plan S7073.plan)
              (.join S7074.plan S7075.plan)))))
      (.join
        (.join
          (.join
            (.join
              S7076.plan
              (.join S7077.plan S7078.plan))
            (.join
              S7079.plan
              (.join S7080.plan S7081.plan)))
          (.join
            (.join
              S7082.plan
              (.join S7083.plan S7084.plan))
            (.join
              S7085.plan
              (.join S7086.plan S7087.plan))))
        (.join
          (.join
            (.join
              S7088.plan
              (.join S7089.plan S7090.plan))
            (.join
              S7091.plan
              (.join S7092.plan S7093.plan)))
          (.join
            (.join
              S7094.plan
              (.join S7095.plan S7096.plan))
            (.join
              (.join S7097.plan S7098.plan)
              (.join S7099.plan S7100.plan)))))))

end Direct300.G71
