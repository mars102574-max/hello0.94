import windows.«S7201-S7300».S7201
import windows.«S7201-S7300».S7202
import windows.«S7201-S7300».S7203
import windows.«S7201-S7300».S7204
import windows.«S7201-S7300».S7205
import windows.«S7201-S7300».S7206
import windows.«S7201-S7300».S7207
import windows.«S7201-S7300».S7208
import windows.«S7201-S7300».S7209
import windows.«S7201-S7300».S7210
import windows.«S7201-S7300».S7211
import windows.«S7201-S7300».S7212
import windows.«S7201-S7300».S7213
import windows.«S7201-S7300».S7214
import windows.«S7201-S7300».S7215
import windows.«S7201-S7300».S7216
import windows.«S7201-S7300».S7217
import windows.«S7201-S7300».S7218
import windows.«S7201-S7300».S7219
import windows.«S7201-S7300».S7220
import windows.«S7201-S7300».S7221
import windows.«S7201-S7300».S7222
import windows.«S7201-S7300».S7223
import windows.«S7201-S7300».S7224
import windows.«S7201-S7300».S7225
import windows.«S7201-S7300».S7226
import windows.«S7201-S7300».S7227
import windows.«S7201-S7300».S7228
import windows.«S7201-S7300».S7229
import windows.«S7201-S7300».S7230
import windows.«S7201-S7300».S7231
import windows.«S7201-S7300».S7232
import windows.«S7201-S7300».S7233
import windows.«S7201-S7300».S7234
import windows.«S7201-S7300».S7235
import windows.«S7201-S7300».S7236
import windows.«S7201-S7300».S7237
import windows.«S7201-S7300».S7238
import windows.«S7201-S7300».S7239
import windows.«S7201-S7300».S7240
import windows.«S7201-S7300».S7241
import windows.«S7201-S7300».S7242
import windows.«S7201-S7300».S7243
import windows.«S7201-S7300».S7244
import windows.«S7201-S7300».S7245
import windows.«S7201-S7300».S7246
import windows.«S7201-S7300».S7247
import windows.«S7201-S7300».S7248
import windows.«S7201-S7300».S7249
import windows.«S7201-S7300».S7250
import windows.«S7201-S7300».S7251
import windows.«S7201-S7300».S7252
import windows.«S7201-S7300».S7253
import windows.«S7201-S7300».S7254
import windows.«S7201-S7300».S7255
import windows.«S7201-S7300».S7256
import windows.«S7201-S7300».S7257
import windows.«S7201-S7300».S7258
import windows.«S7201-S7300».S7259
import windows.«S7201-S7300».S7260
import windows.«S7201-S7300».S7261
import windows.«S7201-S7300».S7262
import windows.«S7201-S7300».S7263
import windows.«S7201-S7300».S7264
import windows.«S7201-S7300».S7265
import windows.«S7201-S7300».S7266
import windows.«S7201-S7300».S7267
import windows.«S7201-S7300».S7268
import windows.«S7201-S7300».S7269
import windows.«S7201-S7300».S7270
import windows.«S7201-S7300».S7271
import windows.«S7201-S7300».S7272
import windows.«S7201-S7300».S7273
import windows.«S7201-S7300».S7274
import windows.«S7201-S7300».S7275
import windows.«S7201-S7300».S7276
import windows.«S7201-S7300».S7277
import windows.«S7201-S7300».S7278
import windows.«S7201-S7300».S7279
import windows.«S7201-S7300».S7280
import windows.«S7201-S7300».S7281
import windows.«S7201-S7300».S7282
import windows.«S7201-S7300».S7283
import windows.«S7201-S7300».S7284
import windows.«S7201-S7300».S7285
import windows.«S7201-S7300».S7286
import windows.«S7201-S7300».S7287
import windows.«S7201-S7300».S7288
import windows.«S7201-S7300».S7289
import windows.«S7201-S7300».S7290
import windows.«S7201-S7300».S7291
import windows.«S7201-S7300».S7292
import windows.«S7201-S7300».S7293
import windows.«S7201-S7300».S7294
import windows.«S7201-S7300».S7295
import windows.«S7201-S7300».S7296
import windows.«S7201-S7300».S7297
import windows.«S7201-S7300».S7298
import windows.«S7201-S7300».S7299
import windows.«S7201-S7300».S7300

namespace Direct300.Proof.G73
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def block19 : Solved Direct300.G73.b19 :=
  (Solved.join
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S7201.solved
              (Solved.join S7202.solved S7203.solved))
            (Solved.join
              S7204.solved
              (Solved.join S7205.solved S7206.solved)))
          (Solved.join
            (Solved.join
              S7207.solved
              (Solved.join S7208.solved S7209.solved))
            (Solved.join
              S7210.solved
              (Solved.join S7211.solved S7212.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S7213.solved
              (Solved.join S7214.solved S7215.solved))
            (Solved.join
              S7216.solved
              (Solved.join S7217.solved S7218.solved)))
          (Solved.join
            (Solved.join
              S7219.solved
              (Solved.join S7220.solved S7221.solved))
            (Solved.join
              (Solved.join S7222.solved S7223.solved)
              (Solved.join S7224.solved S7225.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S7226.solved
              (Solved.join S7227.solved S7228.solved))
            (Solved.join
              S7229.solved
              (Solved.join S7230.solved S7231.solved)))
          (Solved.join
            (Solved.join
              S7232.solved
              (Solved.join S7233.solved S7234.solved))
            (Solved.join
              S7235.solved
              (Solved.join S7236.solved S7237.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S7238.solved
              (Solved.join S7239.solved S7240.solved))
            (Solved.join
              S7241.solved
              (Solved.join S7242.solved S7243.solved)))
          (Solved.join
            (Solved.join
              S7244.solved
              (Solved.join S7245.solved S7246.solved))
            (Solved.join
              (Solved.join S7247.solved S7248.solved)
              (Solved.join S7249.solved S7250.solved))))))
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S7251.solved
              (Solved.join S7252.solved S7253.solved))
            (Solved.join
              S7254.solved
              (Solved.join S7255.solved S7256.solved)))
          (Solved.join
            (Solved.join
              S7257.solved
              (Solved.join S7258.solved S7259.solved))
            (Solved.join
              S7260.solved
              (Solved.join S7261.solved S7262.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S7263.solved
              (Solved.join S7264.solved S7265.solved))
            (Solved.join
              S7266.solved
              (Solved.join S7267.solved S7268.solved)))
          (Solved.join
            (Solved.join
              S7269.solved
              (Solved.join S7270.solved S7271.solved))
            (Solved.join
              (Solved.join S7272.solved S7273.solved)
              (Solved.join S7274.solved S7275.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S7276.solved
              (Solved.join S7277.solved S7278.solved))
            (Solved.join
              S7279.solved
              (Solved.join S7280.solved S7281.solved)))
          (Solved.join
            (Solved.join
              S7282.solved
              (Solved.join S7283.solved S7284.solved))
            (Solved.join
              S7285.solved
              (Solved.join S7286.solved S7287.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S7288.solved
              (Solved.join S7289.solved S7290.solved))
            (Solved.join
              S7291.solved
              (Solved.join S7292.solved S7293.solved)))
          (Solved.join
            (Solved.join
              S7294.solved
              (Solved.join S7295.solved S7296.solved))
            (Solved.join
              (Solved.join S7297.solved S7298.solved)
              (Solved.join S7299.solved S7300.solved)))))))

def block19_pages : Pages block19.rows :=
  (Pages.join
    (Pages.join
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S7201.body_pages
              (Pages.join S7202.body_pages S7203.body_pages))
            (Pages.join
              S7204.body_pages
              (Pages.join S7205.body_pages S7206.body_pages)))
          (Pages.join
            (Pages.join
              S7207.body_pages
              (Pages.join S7208.body_pages S7209.body_pages))
            (Pages.join
              S7210.body_pages
              (Pages.join S7211.body_pages S7212.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S7213.body_pages
              (Pages.join S7214.body_pages S7215.body_pages))
            (Pages.join
              S7216.body_pages
              (Pages.join S7217.body_pages S7218.body_pages)))
          (Pages.join
            (Pages.join
              S7219.body_pages
              (Pages.join S7220.body_pages S7221.body_pages))
            (Pages.join
              (Pages.join S7222.body_pages S7223.body_pages)
              (Pages.join S7224.body_pages S7225.body_pages)))))
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S7226.body_pages
              (Pages.join S7227.body_pages S7228.body_pages))
            (Pages.join
              S7229.body_pages
              (Pages.join S7230.body_pages S7231.body_pages)))
          (Pages.join
            (Pages.join
              S7232.body_pages
              (Pages.join S7233.body_pages S7234.body_pages))
            (Pages.join
              S7235.body_pages
              (Pages.join S7236.body_pages S7237.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S7238.body_pages
              (Pages.join S7239.body_pages S7240.body_pages))
            (Pages.join
              S7241.body_pages
              (Pages.join S7242.body_pages S7243.body_pages)))
          (Pages.join
            (Pages.join
              S7244.body_pages
              (Pages.join S7245.body_pages S7246.body_pages))
            (Pages.join
              (Pages.join S7247.body_pages S7248.body_pages)
              (Pages.join S7249.body_pages S7250.body_pages))))))
    (Pages.join
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S7251.body_pages
              (Pages.join S7252.body_pages S7253.body_pages))
            (Pages.join
              S7254.body_pages
              (Pages.join S7255.body_pages S7256.body_pages)))
          (Pages.join
            (Pages.join
              S7257.body_pages
              (Pages.join S7258.body_pages S7259.body_pages))
            (Pages.join
              S7260.body_pages
              (Pages.join S7261.body_pages S7262.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S7263.body_pages
              (Pages.join S7264.body_pages S7265.body_pages))
            (Pages.join
              S7266.body_pages
              (Pages.join S7267.body_pages S7268.body_pages)))
          (Pages.join
            (Pages.join
              S7269.body_pages
              (Pages.join S7270.body_pages S7271.body_pages))
            (Pages.join
              (Pages.join S7272.body_pages S7273.body_pages)
              (Pages.join S7274.body_pages S7275.body_pages)))))
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S7276.body_pages
              (Pages.join S7277.body_pages S7278.body_pages))
            (Pages.join
              S7279.body_pages
              (Pages.join S7280.body_pages S7281.body_pages)))
          (Pages.join
            (Pages.join
              S7282.body_pages
              (Pages.join S7283.body_pages S7284.body_pages))
            (Pages.join
              S7285.body_pages
              (Pages.join S7286.body_pages S7287.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S7288.body_pages
              (Pages.join S7289.body_pages S7290.body_pages))
            (Pages.join
              S7291.body_pages
              (Pages.join S7292.body_pages S7293.body_pages)))
          (Pages.join
            (Pages.join
              S7294.body_pages
              (Pages.join S7295.body_pages S7296.body_pages))
            (Pages.join
              (Pages.join S7297.body_pages S7298.body_pages)
              (Pages.join S7299.body_pages S7300.body_pages)))))))

end Direct300.Proof.G73
