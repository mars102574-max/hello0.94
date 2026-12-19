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

end Direct300.Proof.G73
