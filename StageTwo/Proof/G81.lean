import windows.«S8001-S8100».S8001
import windows.«S8001-S8100».S8002
import windows.«S8001-S8100».S8003
import windows.«S8001-S8100».S8004
import windows.«S8001-S8100».S8005
import windows.«S8001-S8100».S8006
import windows.«S8001-S8100».S8007
import windows.«S8001-S8100».S8008
import windows.«S8001-S8100».S8009
import windows.«S8001-S8100».S8010
import windows.«S8001-S8100».S8011
import windows.«S8001-S8100».S8012
import windows.«S8001-S8100».S8013
import windows.«S8001-S8100».S8014
import windows.«S8001-S8100».S8015
import windows.«S8001-S8100».S8016
import windows.«S8001-S8100».S8017
import windows.«S8001-S8100».S8018
import windows.«S8001-S8100».S8019
import windows.«S8001-S8100».S8020
import windows.«S8001-S8100».S8021
import windows.«S8001-S8100».S8022
import windows.«S8001-S8100».S8023
import windows.«S8001-S8100».S8024
import windows.«S8001-S8100».S8025
import windows.«S8001-S8100».S8026
import windows.«S8001-S8100».S8027
import windows.«S8001-S8100».S8028
import windows.«S8001-S8100».S8029
import windows.«S8001-S8100».S8030
import windows.«S8001-S8100».S8031
import windows.«S8001-S8100».S8032
import windows.«S8001-S8100».S8033
import windows.«S8001-S8100».S8034
import windows.«S8001-S8100».S8035
import windows.«S8001-S8100».S8036
import windows.«S8001-S8100».S8037
import windows.«S8001-S8100».S8038
import windows.«S8001-S8100».S8039
import windows.«S8001-S8100».S8040
import windows.«S8001-S8100».S8041
import windows.«S8001-S8100».S8042
import windows.«S8001-S8100».S8043
import windows.«S8001-S8100».S8044
import windows.«S8001-S8100».S8045
import windows.«S8001-S8100».S8046
import windows.«S8001-S8100».S8047
import windows.«S8001-S8100».S8048
import windows.«S8001-S8100».S8049
import windows.«S8001-S8100».S8050
import windows.«S8001-S8100».S8051
import windows.«S8001-S8100».S8052
import windows.«S8001-S8100».S8053
import windows.«S8001-S8100».S8054
import windows.«S8001-S8100».S8055
import windows.«S8001-S8100».S8056
import windows.«S8001-S8100».S8057
import windows.«S8001-S8100».S8058
import windows.«S8001-S8100».S8059
import windows.«S8001-S8100».S8060
import windows.«S8001-S8100».S8061
import windows.«S8001-S8100».S8062
import windows.«S8001-S8100».S8063
import windows.«S8001-S8100».S8064
import windows.«S8001-S8100».S8065
import windows.«S8001-S8100».S8066
import windows.«S8001-S8100».S8067
import windows.«S8001-S8100».S8068
import windows.«S8001-S8100».S8069
import windows.«S8001-S8100».S8070
import windows.«S8001-S8100».S8071
import windows.«S8001-S8100».S8072
import windows.«S8001-S8100».S8073
import windows.«S8001-S8100».S8074
import windows.«S8001-S8100».S8075
import windows.«S8001-S8100».S8076
import windows.«S8001-S8100».S8077
import windows.«S8001-S8100».S8078
import windows.«S8001-S8100».S8079
import windows.«S8001-S8100».S8080
import windows.«S8001-S8100».S8081
import windows.«S8001-S8100».S8082
import windows.«S8001-S8100».S8083
import windows.«S8001-S8100».S8084
import windows.«S8001-S8100».S8085
import windows.«S8001-S8100».S8086
import windows.«S8001-S8100».S8087
import windows.«S8001-S8100».S8088
import windows.«S8001-S8100».S8089
import windows.«S8001-S8100».S8090
import windows.«S8001-S8100».S8091
import windows.«S8001-S8100».S8092
import windows.«S8001-S8100».S8093
import windows.«S8001-S8100».S8094
import windows.«S8001-S8100».S8095
import windows.«S8001-S8100».S8096
import windows.«S8001-S8100».S8097
import windows.«S8001-S8100».S8098
import windows.«S8001-S8100».S8099
import windows.«S8001-S8100».S8100

namespace Direct300.Proof.G81
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def block19 : Solved Direct300.G81.b19 :=
  (Solved.join
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S8001.solved
              (Solved.join S8002.solved S8003.solved))
            (Solved.join
              S8004.solved
              (Solved.join S8005.solved S8006.solved)))
          (Solved.join
            (Solved.join
              S8007.solved
              (Solved.join S8008.solved S8009.solved))
            (Solved.join
              S8010.solved
              (Solved.join S8011.solved S8012.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S8013.solved
              (Solved.join S8014.solved S8015.solved))
            (Solved.join
              S8016.solved
              (Solved.join S8017.solved S8018.solved)))
          (Solved.join
            (Solved.join
              S8019.solved
              (Solved.join S8020.solved S8021.solved))
            (Solved.join
              (Solved.join S8022.solved S8023.solved)
              (Solved.join S8024.solved S8025.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S8026.solved
              (Solved.join S8027.solved S8028.solved))
            (Solved.join
              S8029.solved
              (Solved.join S8030.solved S8031.solved)))
          (Solved.join
            (Solved.join
              S8032.solved
              (Solved.join S8033.solved S8034.solved))
            (Solved.join
              S8035.solved
              (Solved.join S8036.solved S8037.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S8038.solved
              (Solved.join S8039.solved S8040.solved))
            (Solved.join
              S8041.solved
              (Solved.join S8042.solved S8043.solved)))
          (Solved.join
            (Solved.join
              S8044.solved
              (Solved.join S8045.solved S8046.solved))
            (Solved.join
              (Solved.join S8047.solved S8048.solved)
              (Solved.join S8049.solved S8050.solved))))))
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S8051.solved
              (Solved.join S8052.solved S8053.solved))
            (Solved.join
              S8054.solved
              (Solved.join S8055.solved S8056.solved)))
          (Solved.join
            (Solved.join
              S8057.solved
              (Solved.join S8058.solved S8059.solved))
            (Solved.join
              S8060.solved
              (Solved.join S8061.solved S8062.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S8063.solved
              (Solved.join S8064.solved S8065.solved))
            (Solved.join
              S8066.solved
              (Solved.join S8067.solved S8068.solved)))
          (Solved.join
            (Solved.join
              S8069.solved
              (Solved.join S8070.solved S8071.solved))
            (Solved.join
              (Solved.join S8072.solved S8073.solved)
              (Solved.join S8074.solved S8075.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S8076.solved
              (Solved.join S8077.solved S8078.solved))
            (Solved.join
              S8079.solved
              (Solved.join S8080.solved S8081.solved)))
          (Solved.join
            (Solved.join
              S8082.solved
              (Solved.join S8083.solved S8084.solved))
            (Solved.join
              S8085.solved
              (Solved.join S8086.solved S8087.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S8088.solved
              (Solved.join S8089.solved S8090.solved))
            (Solved.join
              S8091.solved
              (Solved.join S8092.solved S8093.solved)))
          (Solved.join
            (Solved.join
              S8094.solved
              (Solved.join S8095.solved S8096.solved))
            (Solved.join
              (Solved.join S8097.solved S8098.solved)
              (Solved.join S8099.solved S8100.solved)))))))

end Direct300.Proof.G81
