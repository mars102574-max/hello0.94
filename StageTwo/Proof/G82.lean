import windows.«S8101-S8200».S8101
import windows.«S8101-S8200».S8102
import windows.«S8101-S8200».S8103
import windows.«S8101-S8200».S8104
import windows.«S8101-S8200».S8105
import windows.«S8101-S8200».S8106
import windows.«S8101-S8200».S8107
import windows.«S8101-S8200».S8108
import windows.«S8101-S8200».S8109
import windows.«S8101-S8200».S8110
import windows.«S8101-S8200».S8111
import windows.«S8101-S8200».S8112
import windows.«S8101-S8200».S8113
import windows.«S8101-S8200».S8114
import windows.«S8101-S8200».S8115
import windows.«S8101-S8200».S8116
import windows.«S8101-S8200».S8117
import windows.«S8101-S8200».S8118
import windows.«S8101-S8200».S8119
import windows.«S8101-S8200».S8120
import windows.«S8101-S8200».S8121
import windows.«S8101-S8200».S8122
import windows.«S8101-S8200».S8123
import windows.«S8101-S8200».S8124
import windows.«S8101-S8200».S8125
import windows.«S8101-S8200».S8126
import windows.«S8101-S8200».S8127
import windows.«S8101-S8200».S8128
import windows.«S8101-S8200».S8129
import windows.«S8101-S8200».S8130
import windows.«S8101-S8200».S8131
import windows.«S8101-S8200».S8132
import windows.«S8101-S8200».S8133
import windows.«S8101-S8200».S8134
import windows.«S8101-S8200».S8135
import windows.«S8101-S8200».S8136
import windows.«S8101-S8200».S8137
import windows.«S8101-S8200».S8138
import windows.«S8101-S8200».S8139
import windows.«S8101-S8200».S8140
import windows.«S8101-S8200».S8141
import windows.«S8101-S8200».S8142
import windows.«S8101-S8200».S8143
import windows.«S8101-S8200».S8144
import windows.«S8101-S8200».S8145
import windows.«S8101-S8200».S8146
import windows.«S8101-S8200».S8147
import windows.«S8101-S8200».S8148
import windows.«S8101-S8200».S8149
import windows.«S8101-S8200».S8150
import windows.«S8101-S8200».S8151
import windows.«S8101-S8200».S8152
import windows.«S8101-S8200».S8153
import windows.«S8101-S8200».S8154
import windows.«S8101-S8200».S8155
import windows.«S8101-S8200».S8156
import windows.«S8101-S8200».S8157
import windows.«S8101-S8200».S8158
import windows.«S8101-S8200».S8159
import windows.«S8101-S8200».S8160
import windows.«S8101-S8200».S8161
import windows.«S8101-S8200».S8162
import windows.«S8101-S8200».S8163
import windows.«S8101-S8200».S8164
import windows.«S8101-S8200».S8165
import windows.«S8101-S8200».S8166
import windows.«S8101-S8200».S8167
import windows.«S8101-S8200».S8168
import windows.«S8101-S8200».S8169
import windows.«S8101-S8200».S8170
import windows.«S8101-S8200».S8171
import windows.«S8101-S8200».S8172
import windows.«S8101-S8200».S8173
import windows.«S8101-S8200».S8174
import windows.«S8101-S8200».S8175
import windows.«S8101-S8200».S8176
import windows.«S8101-S8200».S8177
import windows.«S8101-S8200».S8178
import windows.«S8101-S8200».S8179
import windows.«S8101-S8200».S8180
import windows.«S8101-S8200».S8181
import windows.«S8101-S8200».S8182
import windows.«S8101-S8200».S8183
import windows.«S8101-S8200».S8184
import windows.«S8101-S8200».S8185
import windows.«S8101-S8200».S8186
import windows.«S8101-S8200».S8187
import windows.«S8101-S8200».S8188
import windows.«S8101-S8200».S8189
import windows.«S8101-S8200».S8190
import windows.«S8101-S8200».S8191
import windows.«S8101-S8200».S8192
import windows.«S8101-S8200».S8193
import windows.«S8101-S8200».S8194
import windows.«S8101-S8200».S8195
import windows.«S8101-S8200».S8196
import windows.«S8101-S8200».S8197
import windows.«S8101-S8200».S8198
import windows.«S8101-S8200».S8199
import windows.«S8101-S8200».S8200

namespace Direct300.Proof.G82
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def block19 : Solved Direct300.G82.b19 :=
  (Solved.join
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S8101.solved
              (Solved.join S8102.solved S8103.solved))
            (Solved.join
              S8104.solved
              (Solved.join S8105.solved S8106.solved)))
          (Solved.join
            (Solved.join
              S8107.solved
              (Solved.join S8108.solved S8109.solved))
            (Solved.join
              S8110.solved
              (Solved.join S8111.solved S8112.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S8113.solved
              (Solved.join S8114.solved S8115.solved))
            (Solved.join
              S8116.solved
              (Solved.join S8117.solved S8118.solved)))
          (Solved.join
            (Solved.join
              S8119.solved
              (Solved.join S8120.solved S8121.solved))
            (Solved.join
              (Solved.join S8122.solved S8123.solved)
              (Solved.join S8124.solved S8125.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S8126.solved
              (Solved.join S8127.solved S8128.solved))
            (Solved.join
              S8129.solved
              (Solved.join S8130.solved S8131.solved)))
          (Solved.join
            (Solved.join
              S8132.solved
              (Solved.join S8133.solved S8134.solved))
            (Solved.join
              S8135.solved
              (Solved.join S8136.solved S8137.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S8138.solved
              (Solved.join S8139.solved S8140.solved))
            (Solved.join
              S8141.solved
              (Solved.join S8142.solved S8143.solved)))
          (Solved.join
            (Solved.join
              S8144.solved
              (Solved.join S8145.solved S8146.solved))
            (Solved.join
              (Solved.join S8147.solved S8148.solved)
              (Solved.join S8149.solved S8150.solved))))))
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S8151.solved
              (Solved.join S8152.solved S8153.solved))
            (Solved.join
              S8154.solved
              (Solved.join S8155.solved S8156.solved)))
          (Solved.join
            (Solved.join
              S8157.solved
              (Solved.join S8158.solved S8159.solved))
            (Solved.join
              S8160.solved
              (Solved.join S8161.solved S8162.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S8163.solved
              (Solved.join S8164.solved S8165.solved))
            (Solved.join
              S8166.solved
              (Solved.join S8167.solved S8168.solved)))
          (Solved.join
            (Solved.join
              S8169.solved
              (Solved.join S8170.solved S8171.solved))
            (Solved.join
              (Solved.join S8172.solved S8173.solved)
              (Solved.join S8174.solved S8175.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S8176.solved
              (Solved.join S8177.solved S8178.solved))
            (Solved.join
              S8179.solved
              (Solved.join S8180.solved S8181.solved)))
          (Solved.join
            (Solved.join
              S8182.solved
              (Solved.join S8183.solved S8184.solved))
            (Solved.join
              S8185.solved
              (Solved.join S8186.solved S8187.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S8188.solved
              (Solved.join S8189.solved S8190.solved))
            (Solved.join
              S8191.solved
              (Solved.join S8192.solved S8193.solved)))
          (Solved.join
            (Solved.join
              S8194.solved
              (Solved.join S8195.solved S8196.solved))
            (Solved.join
              (Solved.join S8197.solved S8198.solved)
              (Solved.join S8199.solved S8200.solved)))))))

def block19_pages : Pages block19.rows :=
  (Pages.join
    (Pages.join
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S8101.body_pages
              (Pages.join S8102.body_pages S8103.body_pages))
            (Pages.join
              S8104.body_pages
              (Pages.join S8105.body_pages S8106.body_pages)))
          (Pages.join
            (Pages.join
              S8107.body_pages
              (Pages.join S8108.body_pages S8109.body_pages))
            (Pages.join
              S8110.body_pages
              (Pages.join S8111.body_pages S8112.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S8113.body_pages
              (Pages.join S8114.body_pages S8115.body_pages))
            (Pages.join
              S8116.body_pages
              (Pages.join S8117.body_pages S8118.body_pages)))
          (Pages.join
            (Pages.join
              S8119.body_pages
              (Pages.join S8120.body_pages S8121.body_pages))
            (Pages.join
              (Pages.join S8122.body_pages S8123.body_pages)
              (Pages.join S8124.body_pages S8125.body_pages)))))
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S8126.body_pages
              (Pages.join S8127.body_pages S8128.body_pages))
            (Pages.join
              S8129.body_pages
              (Pages.join S8130.body_pages S8131.body_pages)))
          (Pages.join
            (Pages.join
              S8132.body_pages
              (Pages.join S8133.body_pages S8134.body_pages))
            (Pages.join
              S8135.body_pages
              (Pages.join S8136.body_pages S8137.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S8138.body_pages
              (Pages.join S8139.body_pages S8140.body_pages))
            (Pages.join
              S8141.body_pages
              (Pages.join S8142.body_pages S8143.body_pages)))
          (Pages.join
            (Pages.join
              S8144.body_pages
              (Pages.join S8145.body_pages S8146.body_pages))
            (Pages.join
              (Pages.join S8147.body_pages S8148.body_pages)
              (Pages.join S8149.body_pages S8150.body_pages))))))
    (Pages.join
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S8151.body_pages
              (Pages.join S8152.body_pages S8153.body_pages))
            (Pages.join
              S8154.body_pages
              (Pages.join S8155.body_pages S8156.body_pages)))
          (Pages.join
            (Pages.join
              S8157.body_pages
              (Pages.join S8158.body_pages S8159.body_pages))
            (Pages.join
              S8160.body_pages
              (Pages.join S8161.body_pages S8162.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S8163.body_pages
              (Pages.join S8164.body_pages S8165.body_pages))
            (Pages.join
              S8166.body_pages
              (Pages.join S8167.body_pages S8168.body_pages)))
          (Pages.join
            (Pages.join
              S8169.body_pages
              (Pages.join S8170.body_pages S8171.body_pages))
            (Pages.join
              (Pages.join S8172.body_pages S8173.body_pages)
              (Pages.join S8174.body_pages S8175.body_pages)))))
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S8176.body_pages
              (Pages.join S8177.body_pages S8178.body_pages))
            (Pages.join
              S8179.body_pages
              (Pages.join S8180.body_pages S8181.body_pages)))
          (Pages.join
            (Pages.join
              S8182.body_pages
              (Pages.join S8183.body_pages S8184.body_pages))
            (Pages.join
              S8185.body_pages
              (Pages.join S8186.body_pages S8187.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S8188.body_pages
              (Pages.join S8189.body_pages S8190.body_pages))
            (Pages.join
              S8191.body_pages
              (Pages.join S8192.body_pages S8193.body_pages)))
          (Pages.join
            (Pages.join
              S8194.body_pages
              (Pages.join S8195.body_pages S8196.body_pages))
            (Pages.join
              (Pages.join S8197.body_pages S8198.body_pages)
              (Pages.join S8199.body_pages S8200.body_pages)))))))

end Direct300.Proof.G82
