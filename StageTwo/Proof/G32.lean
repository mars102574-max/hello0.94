import windows.«S3101-S3200».S3101
import windows.«S3101-S3200».S3102
import windows.«S3101-S3200».S3103
import windows.«S3101-S3200».S3104
import windows.«S3101-S3200».S3105
import windows.«S3101-S3200».S3106
import windows.«S3101-S3200».S3107
import windows.«S3101-S3200».S3108
import windows.«S3101-S3200».S3109
import windows.«S3101-S3200».S3110
import windows.«S3101-S3200».S3111
import windows.«S3101-S3200».S3112
import windows.«S3101-S3200».S3113
import windows.«S3101-S3200».S3114
import windows.«S3101-S3200».S3115
import windows.«S3101-S3200».S3116
import windows.«S3101-S3200».S3117
import windows.«S3101-S3200».S3118
import windows.«S3101-S3200».S3119
import windows.«S3101-S3200».S3120
import windows.«S3101-S3200».S3121
import windows.«S3101-S3200».S3122
import windows.«S3101-S3200».S3123
import windows.«S3101-S3200».S3124
import windows.«S3101-S3200».S3125
import windows.«S3101-S3200».S3126
import windows.«S3101-S3200».S3127
import windows.«S3101-S3200».S3128
import windows.«S3101-S3200».S3129
import windows.«S3101-S3200».S3130
import windows.«S3101-S3200».S3131
import windows.«S3101-S3200».S3132
import windows.«S3101-S3200».S3133
import windows.«S3101-S3200».S3134
import windows.«S3101-S3200».S3135
import windows.«S3101-S3200».S3136
import windows.«S3101-S3200».S3137
import windows.«S3101-S3200».S3138
import windows.«S3101-S3200».S3139
import windows.«S3101-S3200».S3140
import windows.«S3101-S3200».S3141
import windows.«S3101-S3200».S3142
import windows.«S3101-S3200».S3143
import windows.«S3101-S3200».S3144
import windows.«S3101-S3200».S3145
import windows.«S3101-S3200».S3146
import windows.«S3101-S3200».S3147
import windows.«S3101-S3200».S3148
import windows.«S3101-S3200».S3149
import windows.«S3101-S3200».S3150
import windows.«S3101-S3200».S3151
import windows.«S3101-S3200».S3152
import windows.«S3101-S3200».S3153
import windows.«S3101-S3200».S3154
import windows.«S3101-S3200».S3155
import windows.«S3101-S3200».S3156
import windows.«S3101-S3200».S3157
import windows.«S3101-S3200».S3158
import windows.«S3101-S3200».S3159
import windows.«S3101-S3200».S3160
import windows.«S3101-S3200».S3161
import windows.«S3101-S3200».S3162
import windows.«S3101-S3200».S3163
import windows.«S3101-S3200».S3164
import windows.«S3101-S3200».S3165
import windows.«S3101-S3200».S3166
import windows.«S3101-S3200».S3167
import windows.«S3101-S3200».S3168
import windows.«S3101-S3200».S3169
import windows.«S3101-S3200».S3170
import windows.«S3101-S3200».S3171
import windows.«S3101-S3200».S3172
import windows.«S3101-S3200».S3173
import windows.«S3101-S3200».S3174
import windows.«S3101-S3200».S3175
import windows.«S3101-S3200».S3176
import windows.«S3101-S3200».S3177
import windows.«S3101-S3200».S3178
import windows.«S3101-S3200».S3179
import windows.«S3101-S3200».S3180
import windows.«S3101-S3200».S3181
import windows.«S3101-S3200».S3182
import windows.«S3101-S3200».S3183
import windows.«S3101-S3200».S3184
import windows.«S3101-S3200».S3185
import windows.«S3101-S3200».S3186
import windows.«S3101-S3200».S3187
import windows.«S3101-S3200».S3188
import windows.«S3101-S3200».S3189
import windows.«S3101-S3200».S3190
import windows.«S3101-S3200».S3191
import windows.«S3101-S3200».S3192
import windows.«S3101-S3200».S3193
import windows.«S3101-S3200».S3194
import windows.«S3101-S3200».S3195
import windows.«S3101-S3200».S3196
import windows.«S3101-S3200».S3197
import windows.«S3101-S3200».S3198
import windows.«S3101-S3200».S3199
import windows.«S3101-S3200».S3200

namespace Direct300.Proof.G32
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def block18 : Solved Direct300.G32.b18 :=
  (Solved.join
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S3101.solved
              (Solved.join S3102.solved S3103.solved))
            (Solved.join
              S3104.solved
              (Solved.join S3105.solved S3106.solved)))
          (Solved.join
            (Solved.join
              S3107.solved
              (Solved.join S3108.solved S3109.solved))
            (Solved.join
              S3110.solved
              (Solved.join S3111.solved S3112.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S3113.solved
              (Solved.join S3114.solved S3115.solved))
            (Solved.join
              S3116.solved
              (Solved.join S3117.solved S3118.solved)))
          (Solved.join
            (Solved.join
              S3119.solved
              (Solved.join S3120.solved S3121.solved))
            (Solved.join
              (Solved.join S3122.solved S3123.solved)
              (Solved.join S3124.solved S3125.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S3126.solved
              (Solved.join S3127.solved S3128.solved))
            (Solved.join
              S3129.solved
              (Solved.join S3130.solved S3131.solved)))
          (Solved.join
            (Solved.join
              S3132.solved
              (Solved.join S3133.solved S3134.solved))
            (Solved.join
              S3135.solved
              (Solved.join S3136.solved S3137.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S3138.solved
              (Solved.join S3139.solved S3140.solved))
            (Solved.join
              S3141.solved
              (Solved.join S3142.solved S3143.solved)))
          (Solved.join
            (Solved.join
              S3144.solved
              (Solved.join S3145.solved S3146.solved))
            (Solved.join
              (Solved.join S3147.solved S3148.solved)
              (Solved.join S3149.solved S3150.solved))))))
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S3151.solved
              (Solved.join S3152.solved S3153.solved))
            (Solved.join
              S3154.solved
              (Solved.join S3155.solved S3156.solved)))
          (Solved.join
            (Solved.join
              S3157.solved
              (Solved.join S3158.solved S3159.solved))
            (Solved.join
              S3160.solved
              (Solved.join S3161.solved S3162.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S3163.solved
              (Solved.join S3164.solved S3165.solved))
            (Solved.join
              S3166.solved
              (Solved.join S3167.solved S3168.solved)))
          (Solved.join
            (Solved.join
              S3169.solved
              (Solved.join S3170.solved S3171.solved))
            (Solved.join
              (Solved.join S3172.solved S3173.solved)
              (Solved.join S3174.solved S3175.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S3176.solved
              (Solved.join S3177.solved S3178.solved))
            (Solved.join
              S3179.solved
              (Solved.join S3180.solved S3181.solved)))
          (Solved.join
            (Solved.join
              S3182.solved
              (Solved.join S3183.solved S3184.solved))
            (Solved.join
              S3185.solved
              (Solved.join S3186.solved S3187.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S3188.solved
              (Solved.join S3189.solved S3190.solved))
            (Solved.join
              S3191.solved
              (Solved.join S3192.solved S3193.solved)))
          (Solved.join
            (Solved.join
              S3194.solved
              (Solved.join S3195.solved S3196.solved))
            (Solved.join
              (Solved.join S3197.solved S3198.solved)
              (Solved.join S3199.solved S3200.solved)))))))

def block18_pages : Pages block18.rows :=
  (Pages.join
    (Pages.join
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S3101.body_pages
              (Pages.join S3102.body_pages S3103.body_pages))
            (Pages.join
              S3104.body_pages
              (Pages.join S3105.body_pages S3106.body_pages)))
          (Pages.join
            (Pages.join
              S3107.body_pages
              (Pages.join S3108.body_pages S3109.body_pages))
            (Pages.join
              S3110.body_pages
              (Pages.join S3111.body_pages S3112.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S3113.body_pages
              (Pages.join S3114.body_pages S3115.body_pages))
            (Pages.join
              S3116.body_pages
              (Pages.join S3117.body_pages S3118.body_pages)))
          (Pages.join
            (Pages.join
              S3119.body_pages
              (Pages.join S3120.body_pages S3121.body_pages))
            (Pages.join
              (Pages.join S3122.body_pages S3123.body_pages)
              (Pages.join S3124.body_pages S3125.body_pages)))))
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S3126.body_pages
              (Pages.join S3127.body_pages S3128.body_pages))
            (Pages.join
              S3129.body_pages
              (Pages.join S3130.body_pages S3131.body_pages)))
          (Pages.join
            (Pages.join
              S3132.body_pages
              (Pages.join S3133.body_pages S3134.body_pages))
            (Pages.join
              S3135.body_pages
              (Pages.join S3136.body_pages S3137.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S3138.body_pages
              (Pages.join S3139.body_pages S3140.body_pages))
            (Pages.join
              S3141.body_pages
              (Pages.join S3142.body_pages S3143.body_pages)))
          (Pages.join
            (Pages.join
              S3144.body_pages
              (Pages.join S3145.body_pages S3146.body_pages))
            (Pages.join
              (Pages.join S3147.body_pages S3148.body_pages)
              (Pages.join S3149.body_pages S3150.body_pages))))))
    (Pages.join
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S3151.body_pages
              (Pages.join S3152.body_pages S3153.body_pages))
            (Pages.join
              S3154.body_pages
              (Pages.join S3155.body_pages S3156.body_pages)))
          (Pages.join
            (Pages.join
              S3157.body_pages
              (Pages.join S3158.body_pages S3159.body_pages))
            (Pages.join
              S3160.body_pages
              (Pages.join S3161.body_pages S3162.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S3163.body_pages
              (Pages.join S3164.body_pages S3165.body_pages))
            (Pages.join
              S3166.body_pages
              (Pages.join S3167.body_pages S3168.body_pages)))
          (Pages.join
            (Pages.join
              S3169.body_pages
              (Pages.join S3170.body_pages S3171.body_pages))
            (Pages.join
              (Pages.join S3172.body_pages S3173.body_pages)
              (Pages.join S3174.body_pages S3175.body_pages)))))
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S3176.body_pages
              (Pages.join S3177.body_pages S3178.body_pages))
            (Pages.join
              S3179.body_pages
              (Pages.join S3180.body_pages S3181.body_pages)))
          (Pages.join
            (Pages.join
              S3182.body_pages
              (Pages.join S3183.body_pages S3184.body_pages))
            (Pages.join
              S3185.body_pages
              (Pages.join S3186.body_pages S3187.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S3188.body_pages
              (Pages.join S3189.body_pages S3190.body_pages))
            (Pages.join
              S3191.body_pages
              (Pages.join S3192.body_pages S3193.body_pages)))
          (Pages.join
            (Pages.join
              S3194.body_pages
              (Pages.join S3195.body_pages S3196.body_pages))
            (Pages.join
              (Pages.join S3197.body_pages S3198.body_pages)
              (Pages.join S3199.body_pages S3200.body_pages)))))))

end Direct300.Proof.G32
