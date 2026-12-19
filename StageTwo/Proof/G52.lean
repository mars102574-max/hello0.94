import windows.«S5101-S5200».S5101
import windows.«S5101-S5200».S5102
import windows.«S5101-S5200».S5103
import windows.«S5101-S5200».S5104
import windows.«S5101-S5200».S5105
import windows.«S5101-S5200».S5106
import windows.«S5101-S5200».S5107
import windows.«S5101-S5200».S5108
import windows.«S5101-S5200».S5109
import windows.«S5101-S5200».S5110
import windows.«S5101-S5200».S5111
import windows.«S5101-S5200».S5112
import windows.«S5101-S5200».S5113
import windows.«S5101-S5200».S5114
import windows.«S5101-S5200».S5115
import windows.«S5101-S5200».S5116
import windows.«S5101-S5200».S5117
import windows.«S5101-S5200».S5118
import windows.«S5101-S5200».S5119
import windows.«S5101-S5200».S5120
import windows.«S5101-S5200».S5121
import windows.«S5101-S5200».S5122
import windows.«S5101-S5200».S5123
import windows.«S5101-S5200».S5124
import windows.«S5101-S5200».S5125
import windows.«S5101-S5200».S5126
import windows.«S5101-S5200».S5127
import windows.«S5101-S5200».S5128
import windows.«S5101-S5200».S5129
import windows.«S5101-S5200».S5130
import windows.«S5101-S5200».S5131
import windows.«S5101-S5200».S5132
import windows.«S5101-S5200».S5133
import windows.«S5101-S5200».S5134
import windows.«S5101-S5200».S5135
import windows.«S5101-S5200».S5136
import windows.«S5101-S5200».S5137
import windows.«S5101-S5200».S5138
import windows.«S5101-S5200».S5139
import windows.«S5101-S5200».S5140
import windows.«S5101-S5200».S5141
import windows.«S5101-S5200».S5142
import windows.«S5101-S5200».S5143
import windows.«S5101-S5200».S5144
import windows.«S5101-S5200».S5145
import windows.«S5101-S5200».S5146
import windows.«S5101-S5200».S5147
import windows.«S5101-S5200».S5148
import windows.«S5101-S5200».S5149
import windows.«S5101-S5200».S5150
import windows.«S5101-S5200».S5151
import windows.«S5101-S5200».S5152
import windows.«S5101-S5200».S5153
import windows.«S5101-S5200».S5154
import windows.«S5101-S5200».S5155
import windows.«S5101-S5200».S5156
import windows.«S5101-S5200».S5157
import windows.«S5101-S5200».S5158
import windows.«S5101-S5200».S5159
import windows.«S5101-S5200».S5160
import windows.«S5101-S5200».S5161
import windows.«S5101-S5200».S5162
import windows.«S5101-S5200».S5163
import windows.«S5101-S5200».S5164
import windows.«S5101-S5200».S5165
import windows.«S5101-S5200».S5166
import windows.«S5101-S5200».S5167
import windows.«S5101-S5200».S5168
import windows.«S5101-S5200».S5169
import windows.«S5101-S5200».S5170
import windows.«S5101-S5200».S5171
import windows.«S5101-S5200».S5172
import windows.«S5101-S5200».S5173
import windows.«S5101-S5200».S5174
import windows.«S5101-S5200».S5175
import windows.«S5101-S5200».S5176
import windows.«S5101-S5200».S5177
import windows.«S5101-S5200».S5178
import windows.«S5101-S5200».S5179
import windows.«S5101-S5200».S5180
import windows.«S5101-S5200».S5181
import windows.«S5101-S5200».S5182
import windows.«S5101-S5200».S5183
import windows.«S5101-S5200».S5184
import windows.«S5101-S5200».S5185
import windows.«S5101-S5200».S5186
import windows.«S5101-S5200».S5187
import windows.«S5101-S5200».S5188
import windows.«S5101-S5200».S5189
import windows.«S5101-S5200».S5190
import windows.«S5101-S5200».S5191
import windows.«S5101-S5200».S5192
import windows.«S5101-S5200».S5193
import windows.«S5101-S5200».S5194
import windows.«S5101-S5200».S5195
import windows.«S5101-S5200».S5196
import windows.«S5101-S5200».S5197
import windows.«S5101-S5200».S5198
import windows.«S5101-S5200».S5199
import windows.«S5101-S5200».S5200

namespace Direct300.Proof.G52
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def block19 : Solved Direct300.G52.b19 :=
  (Solved.join
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S5101.solved
              (Solved.join S5102.solved S5103.solved))
            (Solved.join
              S5104.solved
              (Solved.join S5105.solved S5106.solved)))
          (Solved.join
            (Solved.join
              S5107.solved
              (Solved.join S5108.solved S5109.solved))
            (Solved.join
              S5110.solved
              (Solved.join S5111.solved S5112.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S5113.solved
              (Solved.join S5114.solved S5115.solved))
            (Solved.join
              S5116.solved
              (Solved.join S5117.solved S5118.solved)))
          (Solved.join
            (Solved.join
              S5119.solved
              (Solved.join S5120.solved S5121.solved))
            (Solved.join
              (Solved.join S5122.solved S5123.solved)
              (Solved.join S5124.solved S5125.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S5126.solved
              (Solved.join S5127.solved S5128.solved))
            (Solved.join
              S5129.solved
              (Solved.join S5130.solved S5131.solved)))
          (Solved.join
            (Solved.join
              S5132.solved
              (Solved.join S5133.solved S5134.solved))
            (Solved.join
              S5135.solved
              (Solved.join S5136.solved S5137.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S5138.solved
              (Solved.join S5139.solved S5140.solved))
            (Solved.join
              S5141.solved
              (Solved.join S5142.solved S5143.solved)))
          (Solved.join
            (Solved.join
              S5144.solved
              (Solved.join S5145.solved S5146.solved))
            (Solved.join
              (Solved.join S5147.solved S5148.solved)
              (Solved.join S5149.solved S5150.solved))))))
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S5151.solved
              (Solved.join S5152.solved S5153.solved))
            (Solved.join
              S5154.solved
              (Solved.join S5155.solved S5156.solved)))
          (Solved.join
            (Solved.join
              S5157.solved
              (Solved.join S5158.solved S5159.solved))
            (Solved.join
              S5160.solved
              (Solved.join S5161.solved S5162.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S5163.solved
              (Solved.join S5164.solved S5165.solved))
            (Solved.join
              S5166.solved
              (Solved.join S5167.solved S5168.solved)))
          (Solved.join
            (Solved.join
              S5169.solved
              (Solved.join S5170.solved S5171.solved))
            (Solved.join
              (Solved.join S5172.solved S5173.solved)
              (Solved.join S5174.solved S5175.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S5176.solved
              (Solved.join S5177.solved S5178.solved))
            (Solved.join
              S5179.solved
              (Solved.join S5180.solved S5181.solved)))
          (Solved.join
            (Solved.join
              S5182.solved
              (Solved.join S5183.solved S5184.solved))
            (Solved.join
              S5185.solved
              (Solved.join S5186.solved S5187.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S5188.solved
              (Solved.join S5189.solved S5190.solved))
            (Solved.join
              S5191.solved
              (Solved.join S5192.solved S5193.solved)))
          (Solved.join
            (Solved.join
              S5194.solved
              (Solved.join S5195.solved S5196.solved))
            (Solved.join
              (Solved.join S5197.solved S5198.solved)
              (Solved.join S5199.solved S5200.solved)))))))

def block19_pages : Pages block19.rows :=
  (Pages.join
    (Pages.join
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S5101.body_pages
              (Pages.join S5102.body_pages S5103.body_pages))
            (Pages.join
              S5104.body_pages
              (Pages.join S5105.body_pages S5106.body_pages)))
          (Pages.join
            (Pages.join
              S5107.body_pages
              (Pages.join S5108.body_pages S5109.body_pages))
            (Pages.join
              S5110.body_pages
              (Pages.join S5111.body_pages S5112.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S5113.body_pages
              (Pages.join S5114.body_pages S5115.body_pages))
            (Pages.join
              S5116.body_pages
              (Pages.join S5117.body_pages S5118.body_pages)))
          (Pages.join
            (Pages.join
              S5119.body_pages
              (Pages.join S5120.body_pages S5121.body_pages))
            (Pages.join
              (Pages.join S5122.body_pages S5123.body_pages)
              (Pages.join S5124.body_pages S5125.body_pages)))))
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S5126.body_pages
              (Pages.join S5127.body_pages S5128.body_pages))
            (Pages.join
              S5129.body_pages
              (Pages.join S5130.body_pages S5131.body_pages)))
          (Pages.join
            (Pages.join
              S5132.body_pages
              (Pages.join S5133.body_pages S5134.body_pages))
            (Pages.join
              S5135.body_pages
              (Pages.join S5136.body_pages S5137.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S5138.body_pages
              (Pages.join S5139.body_pages S5140.body_pages))
            (Pages.join
              S5141.body_pages
              (Pages.join S5142.body_pages S5143.body_pages)))
          (Pages.join
            (Pages.join
              S5144.body_pages
              (Pages.join S5145.body_pages S5146.body_pages))
            (Pages.join
              (Pages.join S5147.body_pages S5148.body_pages)
              (Pages.join S5149.body_pages S5150.body_pages))))))
    (Pages.join
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S5151.body_pages
              (Pages.join S5152.body_pages S5153.body_pages))
            (Pages.join
              S5154.body_pages
              (Pages.join S5155.body_pages S5156.body_pages)))
          (Pages.join
            (Pages.join
              S5157.body_pages
              (Pages.join S5158.body_pages S5159.body_pages))
            (Pages.join
              S5160.body_pages
              (Pages.join S5161.body_pages S5162.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S5163.body_pages
              (Pages.join S5164.body_pages S5165.body_pages))
            (Pages.join
              S5166.body_pages
              (Pages.join S5167.body_pages S5168.body_pages)))
          (Pages.join
            (Pages.join
              S5169.body_pages
              (Pages.join S5170.body_pages S5171.body_pages))
            (Pages.join
              (Pages.join S5172.body_pages S5173.body_pages)
              (Pages.join S5174.body_pages S5175.body_pages)))))
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S5176.body_pages
              (Pages.join S5177.body_pages S5178.body_pages))
            (Pages.join
              S5179.body_pages
              (Pages.join S5180.body_pages S5181.body_pages)))
          (Pages.join
            (Pages.join
              S5182.body_pages
              (Pages.join S5183.body_pages S5184.body_pages))
            (Pages.join
              S5185.body_pages
              (Pages.join S5186.body_pages S5187.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S5188.body_pages
              (Pages.join S5189.body_pages S5190.body_pages))
            (Pages.join
              S5191.body_pages
              (Pages.join S5192.body_pages S5193.body_pages)))
          (Pages.join
            (Pages.join
              S5194.body_pages
              (Pages.join S5195.body_pages S5196.body_pages))
            (Pages.join
              (Pages.join S5197.body_pages S5198.body_pages)
              (Pages.join S5199.body_pages S5200.body_pages)))))))

end Direct300.Proof.G52
