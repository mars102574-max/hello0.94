import windows.«S0101-S0200».S0101
import windows.«S0101-S0200».S0102
import windows.«S0101-S0200».S0103
import windows.«S0101-S0200».S0104
import windows.«S0101-S0200».S0105
import windows.«S0101-S0200».S0106
import windows.«S0101-S0200».S0107
import windows.«S0101-S0200».S0108
import windows.«S0101-S0200».S0109
import windows.«S0101-S0200».S0110
import windows.«S0101-S0200».S0111
import windows.«S0101-S0200».S0112
import windows.«S0101-S0200».S0113
import windows.«S0101-S0200».S0114
import windows.«S0101-S0200».S0115
import windows.«S0101-S0200».S0116
import windows.«S0101-S0200».S0117
import windows.«S0101-S0200».S0118
import windows.«S0101-S0200».S0119
import windows.«S0101-S0200».S0120
import windows.«S0101-S0200».S0121
import windows.«S0101-S0200».S0122
import windows.«S0101-S0200».S0123
import windows.«S0101-S0200».S0124
import windows.«S0101-S0200».S0125
import windows.«S0101-S0200».S0126
import windows.«S0101-S0200».S0127
import windows.«S0101-S0200».S0128
import windows.«S0101-S0200».S0129
import windows.«S0101-S0200».S0130
import windows.«S0101-S0200».S0131
import windows.«S0101-S0200».S0132
import windows.«S0101-S0200».S0133
import windows.«S0101-S0200».S0134
import windows.«S0101-S0200».S0135
import windows.«S0101-S0200».S0136
import windows.«S0101-S0200».S0137
import windows.«S0101-S0200».S0138
import windows.«S0101-S0200».S0139
import windows.«S0101-S0200».S0140
import windows.«S0101-S0200».S0141
import windows.«S0101-S0200».S0142
import windows.«S0101-S0200».S0143
import windows.«S0101-S0200».S0144
import windows.«S0101-S0200».S0145
import windows.«S0101-S0200».S0146
import windows.«S0101-S0200».S0147
import windows.«S0101-S0200».S0148
import windows.«S0101-S0200».S0149
import windows.«S0101-S0200».S0150
import windows.«S0101-S0200».S0151
import windows.«S0101-S0200».S0152
import windows.«S0101-S0200».S0153
import windows.«S0101-S0200».S0154
import windows.«S0101-S0200».S0155
import windows.«S0101-S0200».S0156
import windows.«S0101-S0200».S0157
import windows.«S0101-S0200».S0158
import windows.«S0101-S0200».S0159
import windows.«S0101-S0200».S0160
import windows.«S0101-S0200».S0161
import windows.«S0101-S0200».S0162
import windows.«S0101-S0200».S0163
import windows.«S0101-S0200».S0164
import windows.«S0101-S0200».S0165
import windows.«S0101-S0200».S0166
import windows.«S0101-S0200».S0167
import windows.«S0101-S0200».S0168
import windows.«S0101-S0200».S0169
import windows.«S0101-S0200».S0170
import windows.«S0101-S0200».S0171
import windows.«S0101-S0200».S0172
import windows.«S0101-S0200».S0173
import windows.«S0101-S0200».S0174
import windows.«S0101-S0200».S0175
import windows.«S0101-S0200».S0176
import windows.«S0101-S0200».S0177
import windows.«S0101-S0200».S0178
import windows.«S0101-S0200».S0179
import windows.«S0101-S0200».S0180
import windows.«S0101-S0200».S0181
import windows.«S0101-S0200».S0182
import windows.«S0101-S0200».S0183
import windows.«S0101-S0200».S0184
import windows.«S0101-S0200».S0185
import windows.«S0101-S0200».S0186
import windows.«S0101-S0200».S0187
import windows.«S0101-S0200».S0188
import windows.«S0101-S0200».S0189
import windows.«S0101-S0200».S0190
import windows.«S0101-S0200».S0191
import windows.«S0101-S0200».S0192
import windows.«S0101-S0200».S0193
import windows.«S0101-S0200».S0194
import windows.«S0101-S0200».S0195
import windows.«S0101-S0200».S0196
import windows.«S0101-S0200».S0197
import windows.«S0101-S0200».S0198
import windows.«S0101-S0200».S0199
import windows.«S0101-S0200».S0200

namespace Direct300.Proof.G02
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def block16 : Solved Direct300.G02.b16 :=
  (Solved.join
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S0101.solved
              (Solved.join S0102.solved S0103.solved))
            (Solved.join
              S0104.solved
              (Solved.join S0105.solved S0106.solved)))
          (Solved.join
            (Solved.join
              S0107.solved
              (Solved.join S0108.solved S0109.solved))
            (Solved.join
              S0110.solved
              (Solved.join S0111.solved S0112.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S0113.solved
              (Solved.join S0114.solved S0115.solved))
            (Solved.join
              S0116.solved
              (Solved.join S0117.solved S0118.solved)))
          (Solved.join
            (Solved.join
              S0119.solved
              (Solved.join S0120.solved S0121.solved))
            (Solved.join
              (Solved.join S0122.solved S0123.solved)
              (Solved.join S0124.solved S0125.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S0126.solved
              (Solved.join S0127.solved S0128.solved))
            (Solved.join
              S0129.solved
              (Solved.join S0130.solved S0131.solved)))
          (Solved.join
            (Solved.join
              S0132.solved
              (Solved.join S0133.solved S0134.solved))
            (Solved.join
              S0135.solved
              (Solved.join S0136.solved S0137.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S0138.solved
              (Solved.join S0139.solved S0140.solved))
            (Solved.join
              S0141.solved
              (Solved.join S0142.solved S0143.solved)))
          (Solved.join
            (Solved.join
              S0144.solved
              (Solved.join S0145.solved S0146.solved))
            (Solved.join
              (Solved.join S0147.solved S0148.solved)
              (Solved.join S0149.solved S0150.solved))))))
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S0151.solved
              (Solved.join S0152.solved S0153.solved))
            (Solved.join
              S0154.solved
              (Solved.join S0155.solved S0156.solved)))
          (Solved.join
            (Solved.join
              S0157.solved
              (Solved.join S0158.solved S0159.solved))
            (Solved.join
              S0160.solved
              (Solved.join S0161.solved S0162.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S0163.solved
              (Solved.join S0164.solved S0165.solved))
            (Solved.join
              S0166.solved
              (Solved.join S0167.solved S0168.solved)))
          (Solved.join
            (Solved.join
              S0169.solved
              (Solved.join S0170.solved S0171.solved))
            (Solved.join
              (Solved.join S0172.solved S0173.solved)
              (Solved.join S0174.solved S0175.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S0176.solved
              (Solved.join S0177.solved S0178.solved))
            (Solved.join
              S0179.solved
              (Solved.join S0180.solved S0181.solved)))
          (Solved.join
            (Solved.join
              S0182.solved
              (Solved.join S0183.solved S0184.solved))
            (Solved.join
              S0185.solved
              (Solved.join S0186.solved S0187.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S0188.solved
              (Solved.join S0189.solved S0190.solved))
            (Solved.join
              S0191.solved
              (Solved.join S0192.solved S0193.solved)))
          (Solved.join
            (Solved.join
              S0194.solved
              (Solved.join S0195.solved S0196.solved))
            (Solved.join
              (Solved.join S0197.solved S0198.solved)
              (Solved.join S0199.solved S0200.solved)))))))

def block16_pages : Pages block16.rows :=
  (Pages.join
    (Pages.join
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S0101.body_pages
              (Pages.join S0102.body_pages S0103.body_pages))
            (Pages.join
              S0104.body_pages
              (Pages.join S0105.body_pages S0106.body_pages)))
          (Pages.join
            (Pages.join
              S0107.body_pages
              (Pages.join S0108.body_pages S0109.body_pages))
            (Pages.join
              S0110.body_pages
              (Pages.join S0111.body_pages S0112.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S0113.body_pages
              (Pages.join S0114.body_pages S0115.body_pages))
            (Pages.join
              S0116.body_pages
              (Pages.join S0117.body_pages S0118.body_pages)))
          (Pages.join
            (Pages.join
              S0119.body_pages
              (Pages.join S0120.body_pages S0121.body_pages))
            (Pages.join
              (Pages.join S0122.body_pages S0123.body_pages)
              (Pages.join S0124.body_pages S0125.body_pages)))))
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S0126.body_pages
              (Pages.join S0127.body_pages S0128.body_pages))
            (Pages.join
              S0129.body_pages
              (Pages.join S0130.body_pages S0131.body_pages)))
          (Pages.join
            (Pages.join
              S0132.body_pages
              (Pages.join S0133.body_pages S0134.body_pages))
            (Pages.join
              S0135.body_pages
              (Pages.join S0136.body_pages S0137.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S0138.body_pages
              (Pages.join S0139.body_pages S0140.body_pages))
            (Pages.join
              S0141.body_pages
              (Pages.join S0142.body_pages S0143.body_pages)))
          (Pages.join
            (Pages.join
              S0144.body_pages
              (Pages.join S0145.body_pages S0146.body_pages))
            (Pages.join
              (Pages.join S0147.body_pages S0148.body_pages)
              (Pages.join S0149.body_pages S0150.body_pages))))))
    (Pages.join
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S0151.body_pages
              (Pages.join S0152.body_pages S0153.body_pages))
            (Pages.join
              S0154.body_pages
              (Pages.join S0155.body_pages S0156.body_pages)))
          (Pages.join
            (Pages.join
              S0157.body_pages
              (Pages.join S0158.body_pages S0159.body_pages))
            (Pages.join
              S0160.body_pages
              (Pages.join S0161.body_pages S0162.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S0163.body_pages
              (Pages.join S0164.body_pages S0165.body_pages))
            (Pages.join
              S0166.body_pages
              (Pages.join S0167.body_pages S0168.body_pages)))
          (Pages.join
            (Pages.join
              S0169.body_pages
              (Pages.join S0170.body_pages S0171.body_pages))
            (Pages.join
              (Pages.join S0172.body_pages S0173.body_pages)
              (Pages.join S0174.body_pages S0175.body_pages)))))
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S0176.body_pages
              (Pages.join S0177.body_pages S0178.body_pages))
            (Pages.join
              S0179.body_pages
              (Pages.join S0180.body_pages S0181.body_pages)))
          (Pages.join
            (Pages.join
              S0182.body_pages
              (Pages.join S0183.body_pages S0184.body_pages))
            (Pages.join
              S0185.body_pages
              (Pages.join S0186.body_pages S0187.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S0188.body_pages
              (Pages.join S0189.body_pages S0190.body_pages))
            (Pages.join
              S0191.body_pages
              (Pages.join S0192.body_pages S0193.body_pages)))
          (Pages.join
            (Pages.join
              S0194.body_pages
              (Pages.join S0195.body_pages S0196.body_pages))
            (Pages.join
              (Pages.join S0197.body_pages S0198.body_pages)
              (Pages.join S0199.body_pages S0200.body_pages)))))))

end Direct300.Proof.G02
