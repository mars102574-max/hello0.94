import windows.«S7301-S7400».S7301
import windows.«S7301-S7400».S7302
import windows.«S7301-S7400».S7303
import windows.«S7301-S7400».S7304
import windows.«S7301-S7400».S7305
import windows.«S7301-S7400».S7306
import windows.«S7301-S7400».S7307
import windows.«S7301-S7400».S7308
import windows.«S7301-S7400».S7309
import windows.«S7301-S7400».S7310
import windows.«S7301-S7400».S7311
import windows.«S7301-S7400».S7312
import windows.«S7301-S7400».S7313
import windows.«S7301-S7400».S7314
import windows.«S7301-S7400».S7315
import windows.«S7301-S7400».S7316
import windows.«S7301-S7400».S7317
import windows.«S7301-S7400».S7318
import windows.«S7301-S7400».S7319
import windows.«S7301-S7400».S7320
import windows.«S7301-S7400».S7321
import windows.«S7301-S7400».S7322
import windows.«S7301-S7400».S7323
import windows.«S7301-S7400».S7324
import windows.«S7301-S7400».S7325
import windows.«S7301-S7400».S7326
import windows.«S7301-S7400».S7327
import windows.«S7301-S7400».S7328
import windows.«S7301-S7400».S7329
import windows.«S7301-S7400».S7330
import windows.«S7301-S7400».S7331
import windows.«S7301-S7400».S7332
import windows.«S7301-S7400».S7333
import windows.«S7301-S7400».S7334
import windows.«S7301-S7400».S7335
import windows.«S7301-S7400».S7336
import windows.«S7301-S7400».S7337
import windows.«S7301-S7400».S7338
import windows.«S7301-S7400».S7339
import windows.«S7301-S7400».S7340
import windows.«S7301-S7400».S7341
import windows.«S7301-S7400».S7342
import windows.«S7301-S7400».S7343
import windows.«S7301-S7400».S7344
import windows.«S7301-S7400».S7345
import windows.«S7301-S7400».S7346
import windows.«S7301-S7400».S7347
import windows.«S7301-S7400».S7348
import windows.«S7301-S7400».S7349
import windows.«S7301-S7400».S7350
import windows.«S7301-S7400».S7351
import windows.«S7301-S7400».S7352
import windows.«S7301-S7400».S7353
import windows.«S7301-S7400».S7354
import windows.«S7301-S7400».S7355
import windows.«S7301-S7400».S7356
import windows.«S7301-S7400».S7357
import windows.«S7301-S7400».S7358
import windows.«S7301-S7400».S7359
import windows.«S7301-S7400».S7360
import windows.«S7301-S7400».S7361
import windows.«S7301-S7400».S7362
import windows.«S7301-S7400».S7363
import windows.«S7301-S7400».S7364
import windows.«S7301-S7400».S7365
import windows.«S7301-S7400».S7366
import windows.«S7301-S7400».S7367
import windows.«S7301-S7400».S7368
import windows.«S7301-S7400».S7369
import windows.«S7301-S7400».S7370
import windows.«S7301-S7400».S7371
import windows.«S7301-S7400».S7372
import windows.«S7301-S7400».S7373
import windows.«S7301-S7400».S7374
import windows.«S7301-S7400».S7375
import windows.«S7301-S7400».S7376
import windows.«S7301-S7400».S7377
import windows.«S7301-S7400».S7378
import windows.«S7301-S7400».S7379
import windows.«S7301-S7400».S7380
import windows.«S7301-S7400».S7381
import windows.«S7301-S7400».S7382
import windows.«S7301-S7400».S7383
import windows.«S7301-S7400».S7384
import windows.«S7301-S7400».S7385
import windows.«S7301-S7400».S7386
import windows.«S7301-S7400».S7387
import windows.«S7301-S7400».S7388
import windows.«S7301-S7400».S7389
import windows.«S7301-S7400».S7390
import windows.«S7301-S7400».S7391
import windows.«S7301-S7400».S7392
import windows.«S7301-S7400».S7393
import windows.«S7301-S7400».S7394
import windows.«S7301-S7400».S7395
import windows.«S7301-S7400».S7396
import windows.«S7301-S7400».S7397
import windows.«S7301-S7400».S7398
import windows.«S7301-S7400».S7399
import windows.«S7301-S7400».S7400

namespace Direct300.Proof.G74
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def block19 : Solved Direct300.G74.b19 :=
  (Solved.join
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S7301.solved
              (Solved.join S7302.solved S7303.solved))
            (Solved.join
              S7304.solved
              (Solved.join S7305.solved S7306.solved)))
          (Solved.join
            (Solved.join
              S7307.solved
              (Solved.join S7308.solved S7309.solved))
            (Solved.join
              S7310.solved
              (Solved.join S7311.solved S7312.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S7313.solved
              (Solved.join S7314.solved S7315.solved))
            (Solved.join
              S7316.solved
              (Solved.join S7317.solved S7318.solved)))
          (Solved.join
            (Solved.join
              S7319.solved
              (Solved.join S7320.solved S7321.solved))
            (Solved.join
              (Solved.join S7322.solved S7323.solved)
              (Solved.join S7324.solved S7325.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S7326.solved
              (Solved.join S7327.solved S7328.solved))
            (Solved.join
              S7329.solved
              (Solved.join S7330.solved S7331.solved)))
          (Solved.join
            (Solved.join
              S7332.solved
              (Solved.join S7333.solved S7334.solved))
            (Solved.join
              S7335.solved
              (Solved.join S7336.solved S7337.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S7338.solved
              (Solved.join S7339.solved S7340.solved))
            (Solved.join
              S7341.solved
              (Solved.join S7342.solved S7343.solved)))
          (Solved.join
            (Solved.join
              S7344.solved
              (Solved.join S7345.solved S7346.solved))
            (Solved.join
              (Solved.join S7347.solved S7348.solved)
              (Solved.join S7349.solved S7350.solved))))))
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S7351.solved
              (Solved.join S7352.solved S7353.solved))
            (Solved.join
              S7354.solved
              (Solved.join S7355.solved S7356.solved)))
          (Solved.join
            (Solved.join
              S7357.solved
              (Solved.join S7358.solved S7359.solved))
            (Solved.join
              S7360.solved
              (Solved.join S7361.solved S7362.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S7363.solved
              (Solved.join S7364.solved S7365.solved))
            (Solved.join
              S7366.solved
              (Solved.join S7367.solved S7368.solved)))
          (Solved.join
            (Solved.join
              S7369.solved
              (Solved.join S7370.solved S7371.solved))
            (Solved.join
              (Solved.join S7372.solved S7373.solved)
              (Solved.join S7374.solved S7375.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S7376.solved
              (Solved.join S7377.solved S7378.solved))
            (Solved.join
              S7379.solved
              (Solved.join S7380.solved S7381.solved)))
          (Solved.join
            (Solved.join
              S7382.solved
              (Solved.join S7383.solved S7384.solved))
            (Solved.join
              S7385.solved
              (Solved.join S7386.solved S7387.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S7388.solved
              (Solved.join S7389.solved S7390.solved))
            (Solved.join
              S7391.solved
              (Solved.join S7392.solved S7393.solved)))
          (Solved.join
            (Solved.join
              S7394.solved
              (Solved.join S7395.solved S7396.solved))
            (Solved.join
              (Solved.join S7397.solved S7398.solved)
              (Solved.join S7399.solved S7400.solved)))))))

end Direct300.Proof.G74
