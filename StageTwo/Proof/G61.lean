import windows.«S6001-S6100».S6001
import windows.«S6001-S6100».S6002
import windows.«S6001-S6100».S6003
import windows.«S6001-S6100».S6004
import windows.«S6001-S6100».S6005
import windows.«S6001-S6100».S6006
import windows.«S6001-S6100».S6007
import windows.«S6001-S6100».S6008
import windows.«S6001-S6100».S6009
import windows.«S6001-S6100».S6010
import windows.«S6001-S6100».S6011
import windows.«S6001-S6100».S6012
import windows.«S6001-S6100».S6013
import windows.«S6001-S6100».S6014
import windows.«S6001-S6100».S6015
import windows.«S6001-S6100».S6016
import windows.«S6001-S6100».S6017
import windows.«S6001-S6100».S6018
import windows.«S6001-S6100».S6019
import windows.«S6001-S6100».S6020
import windows.«S6001-S6100».S6021
import windows.«S6001-S6100».S6022
import windows.«S6001-S6100».S6023
import windows.«S6001-S6100».S6024
import windows.«S6001-S6100».S6025
import windows.«S6001-S6100».S6026
import windows.«S6001-S6100».S6027
import windows.«S6001-S6100».S6028
import windows.«S6001-S6100».S6029
import windows.«S6001-S6100».S6030
import windows.«S6001-S6100».S6031
import windows.«S6001-S6100».S6032
import windows.«S6001-S6100».S6033
import windows.«S6001-S6100».S6034
import windows.«S6001-S6100».S6035
import windows.«S6001-S6100».S6036
import windows.«S6001-S6100».S6037
import windows.«S6001-S6100».S6038
import windows.«S6001-S6100».S6039
import windows.«S6001-S6100».S6040
import windows.«S6001-S6100».S6041
import windows.«S6001-S6100».S6042
import windows.«S6001-S6100».S6043
import windows.«S6001-S6100».S6044
import windows.«S6001-S6100».S6045
import windows.«S6001-S6100».S6046
import windows.«S6001-S6100».S6047
import windows.«S6001-S6100».S6048
import windows.«S6001-S6100».S6049
import windows.«S6001-S6100».S6050
import windows.«S6001-S6100».S6051
import windows.«S6001-S6100».S6052
import windows.«S6001-S6100».S6053
import windows.«S6001-S6100».S6054
import windows.«S6001-S6100».S6055
import windows.«S6001-S6100».S6056
import windows.«S6001-S6100».S6057
import windows.«S6001-S6100».S6058
import windows.«S6001-S6100».S6059
import windows.«S6001-S6100».S6060
import windows.«S6001-S6100».S6061
import windows.«S6001-S6100».S6062
import windows.«S6001-S6100».S6063
import windows.«S6001-S6100».S6064
import windows.«S6001-S6100».S6065
import windows.«S6001-S6100».S6066
import windows.«S6001-S6100».S6067
import windows.«S6001-S6100».S6068
import windows.«S6001-S6100».S6069
import windows.«S6001-S6100».S6070
import windows.«S6001-S6100».S6071
import windows.«S6001-S6100».S6072
import windows.«S6001-S6100».S6073
import windows.«S6001-S6100».S6074
import windows.«S6001-S6100».S6075
import windows.«S6001-S6100».S6076
import windows.«S6001-S6100».S6077
import windows.«S6001-S6100».S6078
import windows.«S6001-S6100».S6079
import windows.«S6001-S6100».S6080
import windows.«S6001-S6100».S6081
import windows.«S6001-S6100».S6082
import windows.«S6001-S6100».S6083
import windows.«S6001-S6100».S6084
import windows.«S6001-S6100».S6085
import windows.«S6001-S6100».S6086
import windows.«S6001-S6100».S6087
import windows.«S6001-S6100».S6088
import windows.«S6001-S6100».S6089
import windows.«S6001-S6100».S6090
import windows.«S6001-S6100».S6091
import windows.«S6001-S6100».S6092
import windows.«S6001-S6100».S6093
import windows.«S6001-S6100».S6094
import windows.«S6001-S6100».S6095
import windows.«S6001-S6100».S6096
import windows.«S6001-S6100».S6097
import windows.«S6001-S6100».S6098
import windows.«S6001-S6100».S6099
import windows.«S6001-S6100».S6100

namespace Direct300.Proof.G61
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def block19 : Solved Direct300.G61.b19 :=
  (Solved.join
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S6001.solved
              (Solved.join S6002.solved S6003.solved))
            (Solved.join
              S6004.solved
              (Solved.join S6005.solved S6006.solved)))
          (Solved.join
            (Solved.join
              S6007.solved
              (Solved.join S6008.solved S6009.solved))
            (Solved.join
              S6010.solved
              (Solved.join S6011.solved S6012.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S6013.solved
              (Solved.join S6014.solved S6015.solved))
            (Solved.join
              S6016.solved
              (Solved.join S6017.solved S6018.solved)))
          (Solved.join
            (Solved.join
              S6019.solved
              (Solved.join S6020.solved S6021.solved))
            (Solved.join
              (Solved.join S6022.solved S6023.solved)
              (Solved.join S6024.solved S6025.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S6026.solved
              (Solved.join S6027.solved S6028.solved))
            (Solved.join
              S6029.solved
              (Solved.join S6030.solved S6031.solved)))
          (Solved.join
            (Solved.join
              S6032.solved
              (Solved.join S6033.solved S6034.solved))
            (Solved.join
              S6035.solved
              (Solved.join S6036.solved S6037.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S6038.solved
              (Solved.join S6039.solved S6040.solved))
            (Solved.join
              S6041.solved
              (Solved.join S6042.solved S6043.solved)))
          (Solved.join
            (Solved.join
              S6044.solved
              (Solved.join S6045.solved S6046.solved))
            (Solved.join
              (Solved.join S6047.solved S6048.solved)
              (Solved.join S6049.solved S6050.solved))))))
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S6051.solved
              (Solved.join S6052.solved S6053.solved))
            (Solved.join
              S6054.solved
              (Solved.join S6055.solved S6056.solved)))
          (Solved.join
            (Solved.join
              S6057.solved
              (Solved.join S6058.solved S6059.solved))
            (Solved.join
              S6060.solved
              (Solved.join S6061.solved S6062.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S6063.solved
              (Solved.join S6064.solved S6065.solved))
            (Solved.join
              S6066.solved
              (Solved.join S6067.solved S6068.solved)))
          (Solved.join
            (Solved.join
              S6069.solved
              (Solved.join S6070.solved S6071.solved))
            (Solved.join
              (Solved.join S6072.solved S6073.solved)
              (Solved.join S6074.solved S6075.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S6076.solved
              (Solved.join S6077.solved S6078.solved))
            (Solved.join
              S6079.solved
              (Solved.join S6080.solved S6081.solved)))
          (Solved.join
            (Solved.join
              S6082.solved
              (Solved.join S6083.solved S6084.solved))
            (Solved.join
              S6085.solved
              (Solved.join S6086.solved S6087.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S6088.solved
              (Solved.join S6089.solved S6090.solved))
            (Solved.join
              S6091.solved
              (Solved.join S6092.solved S6093.solved)))
          (Solved.join
            (Solved.join
              S6094.solved
              (Solved.join S6095.solved S6096.solved))
            (Solved.join
              (Solved.join S6097.solved S6098.solved)
              (Solved.join S6099.solved S6100.solved)))))))

end Direct300.Proof.G61
