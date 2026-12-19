import windows.«S9101-S9200».S9101
import windows.«S9101-S9200».S9102
import windows.«S9101-S9200».S9103
import windows.«S9101-S9200».S9104
import windows.«S9101-S9200».S9105
import windows.«S9101-S9200».S9106
import windows.«S9101-S9200».S9107
import windows.«S9101-S9200».S9108
import windows.«S9101-S9200».S9109
import windows.«S9101-S9200».S9110
import windows.«S9101-S9200».S9111
import windows.«S9101-S9200».S9112
import windows.«S9101-S9200».S9113
import windows.«S9101-S9200».S9114
import windows.«S9101-S9200».S9115
import windows.«S9101-S9200».S9116
import windows.«S9101-S9200».S9117
import windows.«S9101-S9200».S9118
import windows.«S9101-S9200».S9119
import windows.«S9101-S9200».S9120
import windows.«S9101-S9200».S9121
import windows.«S9101-S9200».S9122
import windows.«S9101-S9200».S9123
import windows.«S9101-S9200».S9124
import windows.«S9101-S9200».S9125
import windows.«S9101-S9200».S9126
import windows.«S9101-S9200».S9127
import windows.«S9101-S9200».S9128
import windows.«S9101-S9200».S9129
import windows.«S9101-S9200».S9130
import windows.«S9101-S9200».S9131
import windows.«S9101-S9200».S9132
import windows.«S9101-S9200».S9133
import windows.«S9101-S9200».S9134
import windows.«S9101-S9200».S9135
import windows.«S9101-S9200».S9136
import windows.«S9101-S9200».S9137
import windows.«S9101-S9200».S9138
import windows.«S9101-S9200».S9139
import windows.«S9101-S9200».S9140
import windows.«S9101-S9200».S9141
import windows.«S9101-S9200».S9142
import windows.«S9101-S9200».S9143
import windows.«S9101-S9200».S9144
import windows.«S9101-S9200».S9145
import windows.«S9101-S9200».S9146
import windows.«S9101-S9200».S9147
import windows.«S9101-S9200».S9148
import windows.«S9101-S9200».S9149
import windows.«S9101-S9200».S9150
import windows.«S9101-S9200».S9151
import windows.«S9101-S9200».S9152
import windows.«S9101-S9200».S9153
import windows.«S9101-S9200».S9154
import windows.«S9101-S9200».S9155
import windows.«S9101-S9200».S9156
import windows.«S9101-S9200».S9157
import windows.«S9101-S9200».S9158
import windows.«S9101-S9200».S9159
import windows.«S9101-S9200».S9160
import windows.«S9101-S9200».S9161
import windows.«S9101-S9200».S9162
import windows.«S9101-S9200».S9163
import windows.«S9101-S9200».S9164
import windows.«S9101-S9200».S9165
import windows.«S9101-S9200».S9166
import windows.«S9101-S9200».S9167
import windows.«S9101-S9200».S9168
import windows.«S9101-S9200».S9169
import windows.«S9101-S9200».S9170
import windows.«S9101-S9200».S9171
import windows.«S9101-S9200».S9172
import windows.«S9101-S9200».S9173
import windows.«S9101-S9200».S9174
import windows.«S9101-S9200».S9175
import windows.«S9101-S9200».S9176
import windows.«S9101-S9200».S9177
import windows.«S9101-S9200».S9178
import windows.«S9101-S9200».S9179
import windows.«S9101-S9200».S9180
import windows.«S9101-S9200».S9181
import windows.«S9101-S9200».S9182
import windows.«S9101-S9200».S9183
import windows.«S9101-S9200».S9184
import windows.«S9101-S9200».S9185
import windows.«S9101-S9200».S9186
import windows.«S9101-S9200».S9187
import windows.«S9101-S9200».S9188
import windows.«S9101-S9200».S9189
import windows.«S9101-S9200».S9190
import windows.«S9101-S9200».S9191
import windows.«S9101-S9200».S9192
import windows.«S9101-S9200».S9193
import windows.«S9101-S9200».S9194
import windows.«S9101-S9200».S9195
import windows.«S9101-S9200».S9196
import windows.«S9101-S9200».S9197
import windows.«S9101-S9200».S9198
import windows.«S9101-S9200».S9199
import windows.«S9101-S9200».S9200

namespace Direct300.Proof.G92
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def block19 : Solved Direct300.G92.b19 :=
  (Solved.join
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S9101.solved
              (Solved.join S9102.solved S9103.solved))
            (Solved.join
              S9104.solved
              (Solved.join S9105.solved S9106.solved)))
          (Solved.join
            (Solved.join
              S9107.solved
              (Solved.join S9108.solved S9109.solved))
            (Solved.join
              S9110.solved
              (Solved.join S9111.solved S9112.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S9113.solved
              (Solved.join S9114.solved S9115.solved))
            (Solved.join
              S9116.solved
              (Solved.join S9117.solved S9118.solved)))
          (Solved.join
            (Solved.join
              S9119.solved
              (Solved.join S9120.solved S9121.solved))
            (Solved.join
              (Solved.join S9122.solved S9123.solved)
              (Solved.join S9124.solved S9125.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S9126.solved
              (Solved.join S9127.solved S9128.solved))
            (Solved.join
              S9129.solved
              (Solved.join S9130.solved S9131.solved)))
          (Solved.join
            (Solved.join
              S9132.solved
              (Solved.join S9133.solved S9134.solved))
            (Solved.join
              S9135.solved
              (Solved.join S9136.solved S9137.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S9138.solved
              (Solved.join S9139.solved S9140.solved))
            (Solved.join
              S9141.solved
              (Solved.join S9142.solved S9143.solved)))
          (Solved.join
            (Solved.join
              S9144.solved
              (Solved.join S9145.solved S9146.solved))
            (Solved.join
              (Solved.join S9147.solved S9148.solved)
              (Solved.join S9149.solved S9150.solved))))))
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S9151.solved
              (Solved.join S9152.solved S9153.solved))
            (Solved.join
              S9154.solved
              (Solved.join S9155.solved S9156.solved)))
          (Solved.join
            (Solved.join
              S9157.solved
              (Solved.join S9158.solved S9159.solved))
            (Solved.join
              S9160.solved
              (Solved.join S9161.solved S9162.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S9163.solved
              (Solved.join S9164.solved S9165.solved))
            (Solved.join
              S9166.solved
              (Solved.join S9167.solved S9168.solved)))
          (Solved.join
            (Solved.join
              S9169.solved
              (Solved.join S9170.solved S9171.solved))
            (Solved.join
              (Solved.join S9172.solved S9173.solved)
              (Solved.join S9174.solved S9175.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S9176.solved
              (Solved.join S9177.solved S9178.solved))
            (Solved.join
              S9179.solved
              (Solved.join S9180.solved S9181.solved)))
          (Solved.join
            (Solved.join
              S9182.solved
              (Solved.join S9183.solved S9184.solved))
            (Solved.join
              S9185.solved
              (Solved.join S9186.solved S9187.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S9188.solved
              (Solved.join S9189.solved S9190.solved))
            (Solved.join
              S9191.solved
              (Solved.join S9192.solved S9193.solved)))
          (Solved.join
            (Solved.join
              S9194.solved
              (Solved.join S9195.solved S9196.solved))
            (Solved.join
              (Solved.join S9197.solved S9198.solved)
              (Solved.join S9199.solved S9200.solved)))))))

end Direct300.Proof.G92
