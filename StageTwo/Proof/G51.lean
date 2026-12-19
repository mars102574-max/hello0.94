import windows.«S5001-S5100».S5001
import windows.«S5001-S5100».S5002
import windows.«S5001-S5100».S5003
import windows.«S5001-S5100».S5004
import windows.«S5001-S5100».S5005
import windows.«S5001-S5100».S5006
import windows.«S5001-S5100».S5007
import windows.«S5001-S5100».S5008
import windows.«S5001-S5100».S5009
import windows.«S5001-S5100».S5010
import windows.«S5001-S5100».S5011
import windows.«S5001-S5100».S5012
import windows.«S5001-S5100».S5013
import windows.«S5001-S5100».S5014
import windows.«S5001-S5100».S5015
import windows.«S5001-S5100».S5016
import windows.«S5001-S5100».S5017
import windows.«S5001-S5100».S5018
import windows.«S5001-S5100».S5019
import windows.«S5001-S5100».S5020
import windows.«S5001-S5100».S5021
import windows.«S5001-S5100».S5022
import windows.«S5001-S5100».S5023
import windows.«S5001-S5100».S5024
import windows.«S5001-S5100».S5025
import windows.«S5001-S5100».S5026
import windows.«S5001-S5100».S5027
import windows.«S5001-S5100».S5028
import windows.«S5001-S5100».S5029
import windows.«S5001-S5100».S5030
import windows.«S5001-S5100».S5031
import windows.«S5001-S5100».S5032
import windows.«S5001-S5100».S5033
import windows.«S5001-S5100».S5034
import windows.«S5001-S5100».S5035
import windows.«S5001-S5100».S5036
import windows.«S5001-S5100».S5037
import windows.«S5001-S5100».S5038
import windows.«S5001-S5100».S5039
import windows.«S5001-S5100».S5040
import windows.«S5001-S5100».S5041
import windows.«S5001-S5100».S5042
import windows.«S5001-S5100».S5043
import windows.«S5001-S5100».S5044
import windows.«S5001-S5100».S5045
import windows.«S5001-S5100».S5046
import windows.«S5001-S5100».S5047
import windows.«S5001-S5100».S5048
import windows.«S5001-S5100».S5049
import windows.«S5001-S5100».S5050
import windows.«S5001-S5100».S5051
import windows.«S5001-S5100».S5052
import windows.«S5001-S5100».S5053
import windows.«S5001-S5100».S5054
import windows.«S5001-S5100».S5055
import windows.«S5001-S5100».S5056
import windows.«S5001-S5100».S5057
import windows.«S5001-S5100».S5058
import windows.«S5001-S5100».S5059
import windows.«S5001-S5100».S5060
import windows.«S5001-S5100».S5061
import windows.«S5001-S5100».S5062
import windows.«S5001-S5100».S5063
import windows.«S5001-S5100».S5064
import windows.«S5001-S5100».S5065
import windows.«S5001-S5100».S5066
import windows.«S5001-S5100».S5067
import windows.«S5001-S5100».S5068
import windows.«S5001-S5100».S5069
import windows.«S5001-S5100».S5070
import windows.«S5001-S5100».S5071
import windows.«S5001-S5100».S5072
import windows.«S5001-S5100».S5073
import windows.«S5001-S5100».S5074
import windows.«S5001-S5100».S5075
import windows.«S5001-S5100».S5076
import windows.«S5001-S5100».S5077
import windows.«S5001-S5100».S5078
import windows.«S5001-S5100».S5079
import windows.«S5001-S5100».S5080
import windows.«S5001-S5100».S5081
import windows.«S5001-S5100».S5082
import windows.«S5001-S5100».S5083
import windows.«S5001-S5100».S5084
import windows.«S5001-S5100».S5085
import windows.«S5001-S5100».S5086
import windows.«S5001-S5100».S5087
import windows.«S5001-S5100».S5088
import windows.«S5001-S5100».S5089
import windows.«S5001-S5100».S5090
import windows.«S5001-S5100».S5091
import windows.«S5001-S5100».S5092
import windows.«S5001-S5100».S5093
import windows.«S5001-S5100».S5094
import windows.«S5001-S5100».S5095
import windows.«S5001-S5100».S5096
import windows.«S5001-S5100».S5097
import windows.«S5001-S5100».S5098
import windows.«S5001-S5100».S5099
import windows.«S5001-S5100».S5100

namespace Direct300.Proof.G51
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def block19 : Solved Direct300.G51.b19 :=
  (Solved.join
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S5001.solved
              (Solved.join S5002.solved S5003.solved))
            (Solved.join
              S5004.solved
              (Solved.join S5005.solved S5006.solved)))
          (Solved.join
            (Solved.join
              S5007.solved
              (Solved.join S5008.solved S5009.solved))
            (Solved.join
              S5010.solved
              (Solved.join S5011.solved S5012.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S5013.solved
              (Solved.join S5014.solved S5015.solved))
            (Solved.join
              S5016.solved
              (Solved.join S5017.solved S5018.solved)))
          (Solved.join
            (Solved.join
              S5019.solved
              (Solved.join S5020.solved S5021.solved))
            (Solved.join
              (Solved.join S5022.solved S5023.solved)
              (Solved.join S5024.solved S5025.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S5026.solved
              (Solved.join S5027.solved S5028.solved))
            (Solved.join
              S5029.solved
              (Solved.join S5030.solved S5031.solved)))
          (Solved.join
            (Solved.join
              S5032.solved
              (Solved.join S5033.solved S5034.solved))
            (Solved.join
              S5035.solved
              (Solved.join S5036.solved S5037.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S5038.solved
              (Solved.join S5039.solved S5040.solved))
            (Solved.join
              S5041.solved
              (Solved.join S5042.solved S5043.solved)))
          (Solved.join
            (Solved.join
              S5044.solved
              (Solved.join S5045.solved S5046.solved))
            (Solved.join
              (Solved.join S5047.solved S5048.solved)
              (Solved.join S5049.solved S5050.solved))))))
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S5051.solved
              (Solved.join S5052.solved S5053.solved))
            (Solved.join
              S5054.solved
              (Solved.join S5055.solved S5056.solved)))
          (Solved.join
            (Solved.join
              S5057.solved
              (Solved.join S5058.solved S5059.solved))
            (Solved.join
              S5060.solved
              (Solved.join S5061.solved S5062.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S5063.solved
              (Solved.join S5064.solved S5065.solved))
            (Solved.join
              S5066.solved
              (Solved.join S5067.solved S5068.solved)))
          (Solved.join
            (Solved.join
              S5069.solved
              (Solved.join S5070.solved S5071.solved))
            (Solved.join
              (Solved.join S5072.solved S5073.solved)
              (Solved.join S5074.solved S5075.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S5076.solved
              (Solved.join S5077.solved S5078.solved))
            (Solved.join
              S5079.solved
              (Solved.join S5080.solved S5081.solved)))
          (Solved.join
            (Solved.join
              S5082.solved
              (Solved.join S5083.solved S5084.solved))
            (Solved.join
              S5085.solved
              (Solved.join S5086.solved S5087.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S5088.solved
              (Solved.join S5089.solved S5090.solved))
            (Solved.join
              S5091.solved
              (Solved.join S5092.solved S5093.solved)))
          (Solved.join
            (Solved.join
              S5094.solved
              (Solved.join S5095.solved S5096.solved))
            (Solved.join
              (Solved.join S5097.solved S5098.solved)
              (Solved.join S5099.solved S5100.solved)))))))

def block19_pages : Pages block19.rows :=
  (Pages.join
    (Pages.join
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S5001.body_pages
              (Pages.join S5002.body_pages S5003.body_pages))
            (Pages.join
              S5004.body_pages
              (Pages.join S5005.body_pages S5006.body_pages)))
          (Pages.join
            (Pages.join
              S5007.body_pages
              (Pages.join S5008.body_pages S5009.body_pages))
            (Pages.join
              S5010.body_pages
              (Pages.join S5011.body_pages S5012.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S5013.body_pages
              (Pages.join S5014.body_pages S5015.body_pages))
            (Pages.join
              S5016.body_pages
              (Pages.join S5017.body_pages S5018.body_pages)))
          (Pages.join
            (Pages.join
              S5019.body_pages
              (Pages.join S5020.body_pages S5021.body_pages))
            (Pages.join
              (Pages.join S5022.body_pages S5023.body_pages)
              (Pages.join S5024.body_pages S5025.body_pages)))))
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S5026.body_pages
              (Pages.join S5027.body_pages S5028.body_pages))
            (Pages.join
              S5029.body_pages
              (Pages.join S5030.body_pages S5031.body_pages)))
          (Pages.join
            (Pages.join
              S5032.body_pages
              (Pages.join S5033.body_pages S5034.body_pages))
            (Pages.join
              S5035.body_pages
              (Pages.join S5036.body_pages S5037.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S5038.body_pages
              (Pages.join S5039.body_pages S5040.body_pages))
            (Pages.join
              S5041.body_pages
              (Pages.join S5042.body_pages S5043.body_pages)))
          (Pages.join
            (Pages.join
              S5044.body_pages
              (Pages.join S5045.body_pages S5046.body_pages))
            (Pages.join
              (Pages.join S5047.body_pages S5048.body_pages)
              (Pages.join S5049.body_pages S5050.body_pages))))))
    (Pages.join
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S5051.body_pages
              (Pages.join S5052.body_pages S5053.body_pages))
            (Pages.join
              S5054.body_pages
              (Pages.join S5055.body_pages S5056.body_pages)))
          (Pages.join
            (Pages.join
              S5057.body_pages
              (Pages.join S5058.body_pages S5059.body_pages))
            (Pages.join
              S5060.body_pages
              (Pages.join S5061.body_pages S5062.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S5063.body_pages
              (Pages.join S5064.body_pages S5065.body_pages))
            (Pages.join
              S5066.body_pages
              (Pages.join S5067.body_pages S5068.body_pages)))
          (Pages.join
            (Pages.join
              S5069.body_pages
              (Pages.join S5070.body_pages S5071.body_pages))
            (Pages.join
              (Pages.join S5072.body_pages S5073.body_pages)
              (Pages.join S5074.body_pages S5075.body_pages)))))
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S5076.body_pages
              (Pages.join S5077.body_pages S5078.body_pages))
            (Pages.join
              S5079.body_pages
              (Pages.join S5080.body_pages S5081.body_pages)))
          (Pages.join
            (Pages.join
              S5082.body_pages
              (Pages.join S5083.body_pages S5084.body_pages))
            (Pages.join
              S5085.body_pages
              (Pages.join S5086.body_pages S5087.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S5088.body_pages
              (Pages.join S5089.body_pages S5090.body_pages))
            (Pages.join
              S5091.body_pages
              (Pages.join S5092.body_pages S5093.body_pages)))
          (Pages.join
            (Pages.join
              S5094.body_pages
              (Pages.join S5095.body_pages S5096.body_pages))
            (Pages.join
              (Pages.join S5097.body_pages S5098.body_pages)
              (Pages.join S5099.body_pages S5100.body_pages)))))))

end Direct300.Proof.G51
