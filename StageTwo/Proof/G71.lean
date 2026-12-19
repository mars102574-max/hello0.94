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

namespace Direct300.Proof.G71
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def block19 : Solved Direct300.G71.b19 :=
  (Solved.join
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S7001.solved
              (Solved.join S7002.solved S7003.solved))
            (Solved.join
              S7004.solved
              (Solved.join S7005.solved S7006.solved)))
          (Solved.join
            (Solved.join
              S7007.solved
              (Solved.join S7008.solved S7009.solved))
            (Solved.join
              S7010.solved
              (Solved.join S7011.solved S7012.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S7013.solved
              (Solved.join S7014.solved S7015.solved))
            (Solved.join
              S7016.solved
              (Solved.join S7017.solved S7018.solved)))
          (Solved.join
            (Solved.join
              S7019.solved
              (Solved.join S7020.solved S7021.solved))
            (Solved.join
              (Solved.join S7022.solved S7023.solved)
              (Solved.join S7024.solved S7025.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S7026.solved
              (Solved.join S7027.solved S7028.solved))
            (Solved.join
              S7029.solved
              (Solved.join S7030.solved S7031.solved)))
          (Solved.join
            (Solved.join
              S7032.solved
              (Solved.join S7033.solved S7034.solved))
            (Solved.join
              S7035.solved
              (Solved.join S7036.solved S7037.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S7038.solved
              (Solved.join S7039.solved S7040.solved))
            (Solved.join
              S7041.solved
              (Solved.join S7042.solved S7043.solved)))
          (Solved.join
            (Solved.join
              S7044.solved
              (Solved.join S7045.solved S7046.solved))
            (Solved.join
              (Solved.join S7047.solved S7048.solved)
              (Solved.join S7049.solved S7050.solved))))))
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S7051.solved
              (Solved.join S7052.solved S7053.solved))
            (Solved.join
              S7054.solved
              (Solved.join S7055.solved S7056.solved)))
          (Solved.join
            (Solved.join
              S7057.solved
              (Solved.join S7058.solved S7059.solved))
            (Solved.join
              S7060.solved
              (Solved.join S7061.solved S7062.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S7063.solved
              (Solved.join S7064.solved S7065.solved))
            (Solved.join
              S7066.solved
              (Solved.join S7067.solved S7068.solved)))
          (Solved.join
            (Solved.join
              S7069.solved
              (Solved.join S7070.solved S7071.solved))
            (Solved.join
              (Solved.join S7072.solved S7073.solved)
              (Solved.join S7074.solved S7075.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S7076.solved
              (Solved.join S7077.solved S7078.solved))
            (Solved.join
              S7079.solved
              (Solved.join S7080.solved S7081.solved)))
          (Solved.join
            (Solved.join
              S7082.solved
              (Solved.join S7083.solved S7084.solved))
            (Solved.join
              S7085.solved
              (Solved.join S7086.solved S7087.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S7088.solved
              (Solved.join S7089.solved S7090.solved))
            (Solved.join
              S7091.solved
              (Solved.join S7092.solved S7093.solved)))
          (Solved.join
            (Solved.join
              S7094.solved
              (Solved.join S7095.solved S7096.solved))
            (Solved.join
              (Solved.join S7097.solved S7098.solved)
              (Solved.join S7099.solved S7100.solved)))))))

end Direct300.Proof.G71
