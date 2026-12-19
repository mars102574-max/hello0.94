import windows.«S3001-S3100».S3001
import windows.«S3001-S3100».S3002
import windows.«S3001-S3100».S3003
import windows.«S3001-S3100».S3004
import windows.«S3001-S3100».S3005
import windows.«S3001-S3100».S3006
import windows.«S3001-S3100».S3007
import windows.«S3001-S3100».S3008
import windows.«S3001-S3100».S3009
import windows.«S3001-S3100».S3010
import windows.«S3001-S3100».S3011
import windows.«S3001-S3100».S3012
import windows.«S3001-S3100».S3013
import windows.«S3001-S3100».S3014
import windows.«S3001-S3100».S3015
import windows.«S3001-S3100».S3016
import windows.«S3001-S3100».S3017
import windows.«S3001-S3100».S3018
import windows.«S3001-S3100».S3019
import windows.«S3001-S3100».S3020
import windows.«S3001-S3100».S3021
import windows.«S3001-S3100».S3022
import windows.«S3001-S3100».S3023
import windows.«S3001-S3100».S3024
import windows.«S3001-S3100».S3025
import windows.«S3001-S3100».S3026
import windows.«S3001-S3100».S3027
import windows.«S3001-S3100».S3028
import windows.«S3001-S3100».S3029
import windows.«S3001-S3100».S3030
import windows.«S3001-S3100».S3031
import windows.«S3001-S3100».S3032
import windows.«S3001-S3100».S3033
import windows.«S3001-S3100».S3034
import windows.«S3001-S3100».S3035
import windows.«S3001-S3100».S3036
import windows.«S3001-S3100».S3037
import windows.«S3001-S3100».S3038
import windows.«S3001-S3100».S3039
import windows.«S3001-S3100».S3040
import windows.«S3001-S3100».S3041
import windows.«S3001-S3100».S3042
import windows.«S3001-S3100».S3043
import windows.«S3001-S3100».S3044
import windows.«S3001-S3100».S3045
import windows.«S3001-S3100».S3046
import windows.«S3001-S3100».S3047
import windows.«S3001-S3100».S3048
import windows.«S3001-S3100».S3049
import windows.«S3001-S3100».S3050
import windows.«S3001-S3100».S3051
import windows.«S3001-S3100».S3052
import windows.«S3001-S3100».S3053
import windows.«S3001-S3100».S3054
import windows.«S3001-S3100».S3055
import windows.«S3001-S3100».S3056
import windows.«S3001-S3100».S3057
import windows.«S3001-S3100».S3058
import windows.«S3001-S3100».S3059
import windows.«S3001-S3100».S3060
import windows.«S3001-S3100».S3061
import windows.«S3001-S3100».S3062
import windows.«S3001-S3100».S3063
import windows.«S3001-S3100».S3064
import windows.«S3001-S3100».S3065
import windows.«S3001-S3100».S3066
import windows.«S3001-S3100».S3067
import windows.«S3001-S3100».S3068
import windows.«S3001-S3100».S3069
import windows.«S3001-S3100».S3070
import windows.«S3001-S3100».S3071
import windows.«S3001-S3100».S3072
import windows.«S3001-S3100».S3073
import windows.«S3001-S3100».S3074
import windows.«S3001-S3100».S3075
import windows.«S3001-S3100».S3076
import windows.«S3001-S3100».S3077
import windows.«S3001-S3100».S3078
import windows.«S3001-S3100».S3079
import windows.«S3001-S3100».S3080
import windows.«S3001-S3100».S3081
import windows.«S3001-S3100».S3082
import windows.«S3001-S3100».S3083
import windows.«S3001-S3100».S3084
import windows.«S3001-S3100».S3085
import windows.«S3001-S3100».S3086
import windows.«S3001-S3100».S3087
import windows.«S3001-S3100».S3088
import windows.«S3001-S3100».S3089
import windows.«S3001-S3100».S3090
import windows.«S3001-S3100».S3091
import windows.«S3001-S3100».S3092
import windows.«S3001-S3100».S3093
import windows.«S3001-S3100».S3094
import windows.«S3001-S3100».S3095
import windows.«S3001-S3100».S3096
import windows.«S3001-S3100».S3097
import windows.«S3001-S3100».S3098
import windows.«S3001-S3100».S3099
import windows.«S3001-S3100».S3100

namespace Direct300.Proof.G31
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def block18 : Solved Direct300.G31.b18 :=
  (Solved.join
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S3001.solved
              (Solved.join S3002.solved S3003.solved))
            (Solved.join
              S3004.solved
              (Solved.join S3005.solved S3006.solved)))
          (Solved.join
            (Solved.join
              S3007.solved
              (Solved.join S3008.solved S3009.solved))
            (Solved.join
              S3010.solved
              (Solved.join S3011.solved S3012.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S3013.solved
              (Solved.join S3014.solved S3015.solved))
            (Solved.join
              S3016.solved
              (Solved.join S3017.solved S3018.solved)))
          (Solved.join
            (Solved.join
              S3019.solved
              (Solved.join S3020.solved S3021.solved))
            (Solved.join
              (Solved.join S3022.solved S3023.solved)
              (Solved.join S3024.solved S3025.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S3026.solved
              (Solved.join S3027.solved S3028.solved))
            (Solved.join
              S3029.solved
              (Solved.join S3030.solved S3031.solved)))
          (Solved.join
            (Solved.join
              S3032.solved
              (Solved.join S3033.solved S3034.solved))
            (Solved.join
              S3035.solved
              (Solved.join S3036.solved S3037.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S3038.solved
              (Solved.join S3039.solved S3040.solved))
            (Solved.join
              S3041.solved
              (Solved.join S3042.solved S3043.solved)))
          (Solved.join
            (Solved.join
              S3044.solved
              (Solved.join S3045.solved S3046.solved))
            (Solved.join
              (Solved.join S3047.solved S3048.solved)
              (Solved.join S3049.solved S3050.solved))))))
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S3051.solved
              (Solved.join S3052.solved S3053.solved))
            (Solved.join
              S3054.solved
              (Solved.join S3055.solved S3056.solved)))
          (Solved.join
            (Solved.join
              S3057.solved
              (Solved.join S3058.solved S3059.solved))
            (Solved.join
              S3060.solved
              (Solved.join S3061.solved S3062.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S3063.solved
              (Solved.join S3064.solved S3065.solved))
            (Solved.join
              S3066.solved
              (Solved.join S3067.solved S3068.solved)))
          (Solved.join
            (Solved.join
              S3069.solved
              (Solved.join S3070.solved S3071.solved))
            (Solved.join
              (Solved.join S3072.solved S3073.solved)
              (Solved.join S3074.solved S3075.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S3076.solved
              (Solved.join S3077.solved S3078.solved))
            (Solved.join
              S3079.solved
              (Solved.join S3080.solved S3081.solved)))
          (Solved.join
            (Solved.join
              S3082.solved
              (Solved.join S3083.solved S3084.solved))
            (Solved.join
              S3085.solved
              (Solved.join S3086.solved S3087.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S3088.solved
              (Solved.join S3089.solved S3090.solved))
            (Solved.join
              S3091.solved
              (Solved.join S3092.solved S3093.solved)))
          (Solved.join
            (Solved.join
              S3094.solved
              (Solved.join S3095.solved S3096.solved))
            (Solved.join
              (Solved.join S3097.solved S3098.solved)
              (Solved.join S3099.solved S3100.solved)))))))

def block18_pages : Pages block18.rows :=
  (Pages.join
    (Pages.join
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S3001.body_pages
              (Pages.join S3002.body_pages S3003.body_pages))
            (Pages.join
              S3004.body_pages
              (Pages.join S3005.body_pages S3006.body_pages)))
          (Pages.join
            (Pages.join
              S3007.body_pages
              (Pages.join S3008.body_pages S3009.body_pages))
            (Pages.join
              S3010.body_pages
              (Pages.join S3011.body_pages S3012.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S3013.body_pages
              (Pages.join S3014.body_pages S3015.body_pages))
            (Pages.join
              S3016.body_pages
              (Pages.join S3017.body_pages S3018.body_pages)))
          (Pages.join
            (Pages.join
              S3019.body_pages
              (Pages.join S3020.body_pages S3021.body_pages))
            (Pages.join
              (Pages.join S3022.body_pages S3023.body_pages)
              (Pages.join S3024.body_pages S3025.body_pages)))))
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S3026.body_pages
              (Pages.join S3027.body_pages S3028.body_pages))
            (Pages.join
              S3029.body_pages
              (Pages.join S3030.body_pages S3031.body_pages)))
          (Pages.join
            (Pages.join
              S3032.body_pages
              (Pages.join S3033.body_pages S3034.body_pages))
            (Pages.join
              S3035.body_pages
              (Pages.join S3036.body_pages S3037.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S3038.body_pages
              (Pages.join S3039.body_pages S3040.body_pages))
            (Pages.join
              S3041.body_pages
              (Pages.join S3042.body_pages S3043.body_pages)))
          (Pages.join
            (Pages.join
              S3044.body_pages
              (Pages.join S3045.body_pages S3046.body_pages))
            (Pages.join
              (Pages.join S3047.body_pages S3048.body_pages)
              (Pages.join S3049.body_pages S3050.body_pages))))))
    (Pages.join
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S3051.body_pages
              (Pages.join S3052.body_pages S3053.body_pages))
            (Pages.join
              S3054.body_pages
              (Pages.join S3055.body_pages S3056.body_pages)))
          (Pages.join
            (Pages.join
              S3057.body_pages
              (Pages.join S3058.body_pages S3059.body_pages))
            (Pages.join
              S3060.body_pages
              (Pages.join S3061.body_pages S3062.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S3063.body_pages
              (Pages.join S3064.body_pages S3065.body_pages))
            (Pages.join
              S3066.body_pages
              (Pages.join S3067.body_pages S3068.body_pages)))
          (Pages.join
            (Pages.join
              S3069.body_pages
              (Pages.join S3070.body_pages S3071.body_pages))
            (Pages.join
              (Pages.join S3072.body_pages S3073.body_pages)
              (Pages.join S3074.body_pages S3075.body_pages)))))
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S3076.body_pages
              (Pages.join S3077.body_pages S3078.body_pages))
            (Pages.join
              S3079.body_pages
              (Pages.join S3080.body_pages S3081.body_pages)))
          (Pages.join
            (Pages.join
              S3082.body_pages
              (Pages.join S3083.body_pages S3084.body_pages))
            (Pages.join
              S3085.body_pages
              (Pages.join S3086.body_pages S3087.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S3088.body_pages
              (Pages.join S3089.body_pages S3090.body_pages))
            (Pages.join
              S3091.body_pages
              (Pages.join S3092.body_pages S3093.body_pages)))
          (Pages.join
            (Pages.join
              S3094.body_pages
              (Pages.join S3095.body_pages S3096.body_pages))
            (Pages.join
              (Pages.join S3097.body_pages S3098.body_pages)
              (Pages.join S3099.body_pages S3100.body_pages)))))))

end Direct300.Proof.G31
