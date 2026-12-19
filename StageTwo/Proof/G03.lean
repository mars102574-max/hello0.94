import windows.«S0201-S0300».S0201
import windows.«S0201-S0300».S0202
import windows.«S0201-S0300».S0203
import windows.«S0201-S0300».S0204
import windows.«S0201-S0300».S0205
import windows.«S0201-S0300».S0206
import windows.«S0201-S0300».S0207
import windows.«S0201-S0300».S0208
import windows.«S0201-S0300».S0209
import windows.«S0201-S0300».S0210
import windows.«S0201-S0300».S0211
import windows.«S0201-S0300».S0212
import windows.«S0201-S0300».S0213
import windows.«S0201-S0300».S0214
import windows.«S0201-S0300».S0215
import windows.«S0201-S0300».S0216
import windows.«S0201-S0300».S0217
import windows.«S0201-S0300».S0218
import windows.«S0201-S0300».S0219
import windows.«S0201-S0300».S0220
import windows.«S0201-S0300».S0221
import windows.«S0201-S0300».S0222
import windows.«S0201-S0300».S0223
import windows.«S0201-S0300».S0224
import windows.«S0201-S0300».S0225
import windows.«S0201-S0300».S0226
import windows.«S0201-S0300».S0227
import windows.«S0201-S0300».S0228
import windows.«S0201-S0300».S0229
import windows.«S0201-S0300».S0230
import windows.«S0201-S0300».S0231
import windows.«S0201-S0300».S0232
import windows.«S0201-S0300».S0233
import windows.«S0201-S0300».S0234
import windows.«S0201-S0300».S0235
import windows.«S0201-S0300».S0236
import windows.«S0201-S0300».S0237
import windows.«S0201-S0300».S0238
import windows.«S0201-S0300».S0239
import windows.«S0201-S0300».S0240
import windows.«S0201-S0300».S0241
import windows.«S0201-S0300».S0242
import windows.«S0201-S0300».S0243
import windows.«S0201-S0300».S0244
import windows.«S0201-S0300».S0245
import windows.«S0201-S0300».S0246
import windows.«S0201-S0300».S0247
import windows.«S0201-S0300».S0248
import windows.«S0201-S0300».S0249
import windows.«S0201-S0300».S0250
import windows.«S0201-S0300».S0251
import windows.«S0201-S0300».S0252
import windows.«S0201-S0300».S0253
import windows.«S0201-S0300».S0254
import windows.«S0201-S0300».S0255
import windows.«S0201-S0300».S0256
import windows.«S0201-S0300».S0257
import windows.«S0201-S0300».S0258
import windows.«S0201-S0300».S0259
import windows.«S0201-S0300».S0260
import windows.«S0201-S0300».S0261
import windows.«S0201-S0300».S0262
import windows.«S0201-S0300».S0263
import windows.«S0201-S0300».S0264
import windows.«S0201-S0300».S0265
import windows.«S0201-S0300».S0266
import windows.«S0201-S0300».S0267
import windows.«S0201-S0300».S0268
import windows.«S0201-S0300».S0269
import windows.«S0201-S0300».S0270
import windows.«S0201-S0300».S0271
import windows.«S0201-S0300».S0272
import windows.«S0201-S0300».S0273
import windows.«S0201-S0300».S0274
import windows.«S0201-S0300».S0275
import windows.«S0201-S0300».S0276
import windows.«S0201-S0300».S0277
import windows.«S0201-S0300».S0278
import windows.«S0201-S0300».S0279
import windows.«S0201-S0300».S0280
import windows.«S0201-S0300».S0281
import windows.«S0201-S0300».S0282
import windows.«S0201-S0300».S0283
import windows.«S0201-S0300».S0284
import windows.«S0201-S0300».S0285
import windows.«S0201-S0300».S0286
import windows.«S0201-S0300».S0287
import windows.«S0201-S0300».S0288
import windows.«S0201-S0300».S0289
import windows.«S0201-S0300».S0290
import windows.«S0201-S0300».S0291
import windows.«S0201-S0300».S0292
import windows.«S0201-S0300».S0293
import windows.«S0201-S0300».S0294
import windows.«S0201-S0300».S0295
import windows.«S0201-S0300».S0296
import windows.«S0201-S0300».S0297
import windows.«S0201-S0300».S0298
import windows.«S0201-S0300».S0299
import windows.«S0201-S0300».S0300

namespace Direct300.Proof.G03
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def block16 : Solved Direct300.G03.b16 :=
  (Solved.join
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S0201.solved
              (Solved.join S0202.solved S0203.solved))
            (Solved.join
              S0204.solved
              (Solved.join S0205.solved S0206.solved)))
          (Solved.join
            (Solved.join
              S0207.solved
              (Solved.join S0208.solved S0209.solved))
            (Solved.join
              S0210.solved
              (Solved.join S0211.solved S0212.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S0213.solved
              (Solved.join S0214.solved S0215.solved))
            (Solved.join
              S0216.solved
              (Solved.join S0217.solved S0218.solved)))
          (Solved.join
            (Solved.join
              S0219.solved
              (Solved.join S0220.solved S0221.solved))
            (Solved.join
              (Solved.join S0222.solved S0223.solved)
              (Solved.join S0224.solved S0225.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S0226.solved
              (Solved.join S0227.solved S0228.solved))
            (Solved.join
              S0229.solved
              (Solved.join S0230.solved S0231.solved)))
          (Solved.join
            (Solved.join
              S0232.solved
              (Solved.join S0233.solved S0234.solved))
            (Solved.join
              S0235.solved
              (Solved.join S0236.solved S0237.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S0238.solved
              (Solved.join S0239.solved S0240.solved))
            (Solved.join
              S0241.solved
              (Solved.join S0242.solved S0243.solved)))
          (Solved.join
            (Solved.join
              S0244.solved
              (Solved.join S0245.solved S0246.solved))
            (Solved.join
              (Solved.join S0247.solved S0248.solved)
              (Solved.join S0249.solved S0250.solved))))))
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S0251.solved
              (Solved.join S0252.solved S0253.solved))
            (Solved.join
              S0254.solved
              (Solved.join S0255.solved S0256.solved)))
          (Solved.join
            (Solved.join
              S0257.solved
              (Solved.join S0258.solved S0259.solved))
            (Solved.join
              S0260.solved
              (Solved.join S0261.solved S0262.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S0263.solved
              (Solved.join S0264.solved S0265.solved))
            (Solved.join
              S0266.solved
              (Solved.join S0267.solved S0268.solved)))
          (Solved.join
            (Solved.join
              S0269.solved
              (Solved.join S0270.solved S0271.solved))
            (Solved.join
              (Solved.join S0272.solved S0273.solved)
              (Solved.join S0274.solved S0275.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S0276.solved
              (Solved.join S0277.solved S0278.solved))
            (Solved.join
              S0279.solved
              (Solved.join S0280.solved S0281.solved)))
          (Solved.join
            (Solved.join
              S0282.solved
              (Solved.join S0283.solved S0284.solved))
            (Solved.join
              S0285.solved
              (Solved.join S0286.solved S0287.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S0288.solved
              (Solved.join S0289.solved S0290.solved))
            (Solved.join
              S0291.solved
              (Solved.join S0292.solved S0293.solved)))
          (Solved.join
            (Solved.join
              S0294.solved
              (Solved.join S0295.solved S0296.solved))
            (Solved.join
              (Solved.join S0297.solved S0298.solved)
              (Solved.join S0299.solved S0300.solved)))))))

def block16_pages : Pages block16.rows :=
  (Pages.join
    (Pages.join
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S0201.body_pages
              (Pages.join S0202.body_pages S0203.body_pages))
            (Pages.join
              S0204.body_pages
              (Pages.join S0205.body_pages S0206.body_pages)))
          (Pages.join
            (Pages.join
              S0207.body_pages
              (Pages.join S0208.body_pages S0209.body_pages))
            (Pages.join
              S0210.body_pages
              (Pages.join S0211.body_pages S0212.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S0213.body_pages
              (Pages.join S0214.body_pages S0215.body_pages))
            (Pages.join
              S0216.body_pages
              (Pages.join S0217.body_pages S0218.body_pages)))
          (Pages.join
            (Pages.join
              S0219.body_pages
              (Pages.join S0220.body_pages S0221.body_pages))
            (Pages.join
              (Pages.join S0222.body_pages S0223.body_pages)
              (Pages.join S0224.body_pages S0225.body_pages)))))
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S0226.body_pages
              (Pages.join S0227.body_pages S0228.body_pages))
            (Pages.join
              S0229.body_pages
              (Pages.join S0230.body_pages S0231.body_pages)))
          (Pages.join
            (Pages.join
              S0232.body_pages
              (Pages.join S0233.body_pages S0234.body_pages))
            (Pages.join
              S0235.body_pages
              (Pages.join S0236.body_pages S0237.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S0238.body_pages
              (Pages.join S0239.body_pages S0240.body_pages))
            (Pages.join
              S0241.body_pages
              (Pages.join S0242.body_pages S0243.body_pages)))
          (Pages.join
            (Pages.join
              S0244.body_pages
              (Pages.join S0245.body_pages S0246.body_pages))
            (Pages.join
              (Pages.join S0247.body_pages S0248.body_pages)
              (Pages.join S0249.body_pages S0250.body_pages))))))
    (Pages.join
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S0251.body_pages
              (Pages.join S0252.body_pages S0253.body_pages))
            (Pages.join
              S0254.body_pages
              (Pages.join S0255.body_pages S0256.body_pages)))
          (Pages.join
            (Pages.join
              S0257.body_pages
              (Pages.join S0258.body_pages S0259.body_pages))
            (Pages.join
              S0260.body_pages
              (Pages.join S0261.body_pages S0262.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S0263.body_pages
              (Pages.join S0264.body_pages S0265.body_pages))
            (Pages.join
              S0266.body_pages
              (Pages.join S0267.body_pages S0268.body_pages)))
          (Pages.join
            (Pages.join
              S0269.body_pages
              (Pages.join S0270.body_pages S0271.body_pages))
            (Pages.join
              (Pages.join S0272.body_pages S0273.body_pages)
              (Pages.join S0274.body_pages S0275.body_pages)))))
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S0276.body_pages
              (Pages.join S0277.body_pages S0278.body_pages))
            (Pages.join
              S0279.body_pages
              (Pages.join S0280.body_pages S0281.body_pages)))
          (Pages.join
            (Pages.join
              S0282.body_pages
              (Pages.join S0283.body_pages S0284.body_pages))
            (Pages.join
              S0285.body_pages
              (Pages.join S0286.body_pages S0287.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S0288.body_pages
              (Pages.join S0289.body_pages S0290.body_pages))
            (Pages.join
              S0291.body_pages
              (Pages.join S0292.body_pages S0293.body_pages)))
          (Pages.join
            (Pages.join
              S0294.body_pages
              (Pages.join S0295.body_pages S0296.body_pages))
            (Pages.join
              (Pages.join S0297.body_pages S0298.body_pages)
              (Pages.join S0299.body_pages S0300.body_pages)))))))

end Direct300.Proof.G03
