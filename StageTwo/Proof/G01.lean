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

namespace Direct300.Proof.G01
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def block11 : Solved Direct300.G01.b11 :=
  S0001.solved

def block11_pages : Pages block11.rows :=
  S0001.body_pages

def block12 : Solved Direct300.G01.b12 :=
  (Solved.join S0002.solved S0003.solved)

def block12_pages : Pages block12.rows :=
  (Pages.join S0002.body_pages S0003.body_pages)

def block13 : Solved Direct300.G01.b13 :=
  (Solved.join S0004.solved S0005.solved)

def block13_pages : Pages block13.rows :=
  (Pages.join S0004.body_pages S0005.body_pages)

def block15 : Solved Direct300.G01.b15 :=
  (Solved.join
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            S0006.solved
            (Solved.join S0007.solved S0008.solved))
          (Solved.join
            S0009.solved
            (Solved.join S0010.solved S0011.solved)))
        (Solved.join
          (Solved.join
            S0012.solved
            (Solved.join S0013.solved S0014.solved))
          (Solved.join
            S0015.solved
            (Solved.join S0016.solved S0017.solved))))
      (Solved.join
        (Solved.join
          (Solved.join
            S0018.solved
            (Solved.join S0019.solved S0020.solved))
          (Solved.join
            S0021.solved
            (Solved.join S0022.solved S0023.solved)))
        (Solved.join
          (Solved.join
            S0024.solved
            (Solved.join S0025.solved S0026.solved))
          (Solved.join
            (Solved.join S0027.solved S0028.solved)
            (Solved.join S0029.solved S0030.solved)))))
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            S0031.solved
            (Solved.join S0032.solved S0033.solved))
          (Solved.join
            S0034.solved
            (Solved.join S0035.solved S0036.solved)))
        (Solved.join
          (Solved.join
            S0037.solved
            (Solved.join S0038.solved S0039.solved))
          (Solved.join
            (Solved.join S0040.solved S0041.solved)
            (Solved.join S0042.solved S0043.solved))))
      (Solved.join
        (Solved.join
          (Solved.join
            S0044.solved
            (Solved.join S0045.solved S0046.solved))
          (Solved.join
            S0047.solved
            (Solved.join S0048.solved S0049.solved)))
        (Solved.join
          (Solved.join
            S0050.solved
            (Solved.join S0051.solved S0052.solved))
          (Solved.join
            (Solved.join S0053.solved S0054.solved)
            (Solved.join S0055.solved S0056.solved))))))

def block15_pages : Pages block15.rows :=
  (Pages.join
    (Pages.join
      (Pages.join
        (Pages.join
          (Pages.join
            S0006.body_pages
            (Pages.join S0007.body_pages S0008.body_pages))
          (Pages.join
            S0009.body_pages
            (Pages.join S0010.body_pages S0011.body_pages)))
        (Pages.join
          (Pages.join
            S0012.body_pages
            (Pages.join S0013.body_pages S0014.body_pages))
          (Pages.join
            S0015.body_pages
            (Pages.join S0016.body_pages S0017.body_pages))))
      (Pages.join
        (Pages.join
          (Pages.join
            S0018.body_pages
            (Pages.join S0019.body_pages S0020.body_pages))
          (Pages.join
            S0021.body_pages
            (Pages.join S0022.body_pages S0023.body_pages)))
        (Pages.join
          (Pages.join
            S0024.body_pages
            (Pages.join S0025.body_pages S0026.body_pages))
          (Pages.join
            (Pages.join S0027.body_pages S0028.body_pages)
            (Pages.join S0029.body_pages S0030.body_pages)))))
    (Pages.join
      (Pages.join
        (Pages.join
          (Pages.join
            S0031.body_pages
            (Pages.join S0032.body_pages S0033.body_pages))
          (Pages.join
            S0034.body_pages
            (Pages.join S0035.body_pages S0036.body_pages)))
        (Pages.join
          (Pages.join
            S0037.body_pages
            (Pages.join S0038.body_pages S0039.body_pages))
          (Pages.join
            (Pages.join S0040.body_pages S0041.body_pages)
            (Pages.join S0042.body_pages S0043.body_pages))))
      (Pages.join
        (Pages.join
          (Pages.join
            S0044.body_pages
            (Pages.join S0045.body_pages S0046.body_pages))
          (Pages.join
            S0047.body_pages
            (Pages.join S0048.body_pages S0049.body_pages)))
        (Pages.join
          (Pages.join
            S0050.body_pages
            (Pages.join S0051.body_pages S0052.body_pages))
          (Pages.join
            (Pages.join S0053.body_pages S0054.body_pages)
            (Pages.join S0055.body_pages S0056.body_pages))))))

def block16 : Solved Direct300.G01.b16 :=
  (Solved.join
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join S0057.solved S0058.solved)
          (Solved.join
            S0059.solved
            (Solved.join S0060.solved S0061.solved)))
        (Solved.join
          (Solved.join
            S0062.solved
            (Solved.join S0063.solved S0064.solved))
          (Solved.join
            S0065.solved
            (Solved.join S0066.solved S0067.solved))))
      (Solved.join
        (Solved.join
          (Solved.join S0068.solved S0069.solved)
          (Solved.join
            S0070.solved
            (Solved.join S0071.solved S0072.solved)))
        (Solved.join
          (Solved.join
            S0073.solved
            (Solved.join S0074.solved S0075.solved))
          (Solved.join
            S0076.solved
            (Solved.join S0077.solved S0078.solved)))))
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join S0079.solved S0080.solved)
          (Solved.join
            S0081.solved
            (Solved.join S0082.solved S0083.solved)))
        (Solved.join
          (Solved.join
            S0084.solved
            (Solved.join S0085.solved S0086.solved))
          (Solved.join
            S0087.solved
            (Solved.join S0088.solved S0089.solved))))
      (Solved.join
        (Solved.join
          (Solved.join S0090.solved S0091.solved)
          (Solved.join
            S0092.solved
            (Solved.join S0093.solved S0094.solved)))
        (Solved.join
          (Solved.join
            S0095.solved
            (Solved.join S0096.solved S0097.solved))
          (Solved.join
            S0098.solved
            (Solved.join S0099.solved S0100.solved))))))

def block16_pages : Pages block16.rows :=
  (Pages.join
    (Pages.join
      (Pages.join
        (Pages.join
          (Pages.join S0057.body_pages S0058.body_pages)
          (Pages.join
            S0059.body_pages
            (Pages.join S0060.body_pages S0061.body_pages)))
        (Pages.join
          (Pages.join
            S0062.body_pages
            (Pages.join S0063.body_pages S0064.body_pages))
          (Pages.join
            S0065.body_pages
            (Pages.join S0066.body_pages S0067.body_pages))))
      (Pages.join
        (Pages.join
          (Pages.join S0068.body_pages S0069.body_pages)
          (Pages.join
            S0070.body_pages
            (Pages.join S0071.body_pages S0072.body_pages)))
        (Pages.join
          (Pages.join
            S0073.body_pages
            (Pages.join S0074.body_pages S0075.body_pages))
          (Pages.join
            S0076.body_pages
            (Pages.join S0077.body_pages S0078.body_pages)))))
    (Pages.join
      (Pages.join
        (Pages.join
          (Pages.join S0079.body_pages S0080.body_pages)
          (Pages.join
            S0081.body_pages
            (Pages.join S0082.body_pages S0083.body_pages)))
        (Pages.join
          (Pages.join
            S0084.body_pages
            (Pages.join S0085.body_pages S0086.body_pages))
          (Pages.join
            S0087.body_pages
            (Pages.join S0088.body_pages S0089.body_pages))))
      (Pages.join
        (Pages.join
          (Pages.join S0090.body_pages S0091.body_pages)
          (Pages.join
            S0092.body_pages
            (Pages.join S0093.body_pages S0094.body_pages)))
        (Pages.join
          (Pages.join
            S0095.body_pages
            (Pages.join S0096.body_pages S0097.body_pages))
          (Pages.join
            S0098.body_pages
            (Pages.join S0099.body_pages S0100.body_pages))))))

end Direct300.Proof.G01
