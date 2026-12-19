import windows.«S0301-S0400».S0301
import windows.«S0301-S0400».S0302
import windows.«S0301-S0400».S0303
import windows.«S0301-S0400».S0304
import windows.«S0301-S0400».S0305
import windows.«S0301-S0400».S0306
import windows.«S0301-S0400».S0307
import windows.«S0301-S0400».S0308
import windows.«S0301-S0400».S0309
import windows.«S0301-S0400».S0310
import windows.«S0301-S0400».S0311
import windows.«S0301-S0400».S0312
import windows.«S0301-S0400».S0313
import windows.«S0301-S0400».S0314
import windows.«S0301-S0400».S0315
import windows.«S0301-S0400».S0316
import windows.«S0301-S0400».S0317
import windows.«S0301-S0400».S0318
import windows.«S0301-S0400».S0319
import windows.«S0301-S0400».S0320
import windows.«S0301-S0400».S0321
import windows.«S0301-S0400».S0322
import windows.«S0301-S0400».S0323
import windows.«S0301-S0400».S0324
import windows.«S0301-S0400».S0325
import windows.«S0301-S0400».S0326
import windows.«S0301-S0400».S0327
import windows.«S0301-S0400».S0328
import windows.«S0301-S0400».S0329
import windows.«S0301-S0400».S0330
import windows.«S0301-S0400».S0331
import windows.«S0301-S0400».S0332
import windows.«S0301-S0400».S0333
import windows.«S0301-S0400».S0334
import windows.«S0301-S0400».S0335
import windows.«S0301-S0400».S0336
import windows.«S0301-S0400».S0337
import windows.«S0301-S0400».S0338
import windows.«S0301-S0400».S0339
import windows.«S0301-S0400».S0340
import windows.«S0301-S0400».S0341
import windows.«S0301-S0400».S0342
import windows.«S0301-S0400».S0343
import windows.«S0301-S0400».S0344
import windows.«S0301-S0400».S0345
import windows.«S0301-S0400».S0346
import windows.«S0301-S0400».S0347
import windows.«S0301-S0400».S0348
import windows.«S0301-S0400».S0349
import windows.«S0301-S0400».S0350
import windows.«S0301-S0400».S0351
import windows.«S0301-S0400».S0352
import windows.«S0301-S0400».S0353
import windows.«S0301-S0400».S0354
import windows.«S0301-S0400».S0355
import windows.«S0301-S0400».S0356
import windows.«S0301-S0400».S0357
import windows.«S0301-S0400».S0358
import windows.«S0301-S0400».S0359
import windows.«S0301-S0400».S0360
import windows.«S0301-S0400».S0361
import windows.«S0301-S0400».S0362
import windows.«S0301-S0400».S0363
import windows.«S0301-S0400».S0364
import windows.«S0301-S0400».S0365
import windows.«S0301-S0400».S0366
import windows.«S0301-S0400».S0367
import windows.«S0301-S0400».S0368
import windows.«S0301-S0400».S0369
import windows.«S0301-S0400».S0370
import windows.«S0301-S0400».S0371
import windows.«S0301-S0400».S0372
import windows.«S0301-S0400».S0373
import windows.«S0301-S0400».S0374
import windows.«S0301-S0400».S0375
import windows.«S0301-S0400».S0376
import windows.«S0301-S0400».S0377
import windows.«S0301-S0400».S0378
import windows.«S0301-S0400».S0379
import windows.«S0301-S0400».S0380
import windows.«S0301-S0400».S0381
import windows.«S0301-S0400».S0382
import windows.«S0301-S0400».S0383
import windows.«S0301-S0400».S0384
import windows.«S0301-S0400».S0385
import windows.«S0301-S0400».S0386
import windows.«S0301-S0400».S0387
import windows.«S0301-S0400».S0388
import windows.«S0301-S0400».S0389
import windows.«S0301-S0400».S0390
import windows.«S0301-S0400».S0391
import windows.«S0301-S0400».S0392
import windows.«S0301-S0400».S0393
import windows.«S0301-S0400».S0394
import windows.«S0301-S0400».S0395
import windows.«S0301-S0400».S0396
import windows.«S0301-S0400».S0397
import windows.«S0301-S0400».S0398
import windows.«S0301-S0400».S0399
import windows.«S0301-S0400».S0400

namespace Direct300.Proof.G04
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def block16 : Solved Direct300.G04.b16 :=
  (Solved.join
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S0301.solved
              (Solved.join S0302.solved S0303.solved))
            (Solved.join
              S0304.solved
              (Solved.join S0305.solved S0306.solved)))
          (Solved.join
            (Solved.join
              S0307.solved
              (Solved.join S0308.solved S0309.solved))
            (Solved.join
              S0310.solved
              (Solved.join S0311.solved S0312.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S0313.solved
              (Solved.join S0314.solved S0315.solved))
            (Solved.join
              S0316.solved
              (Solved.join S0317.solved S0318.solved)))
          (Solved.join
            (Solved.join
              S0319.solved
              (Solved.join S0320.solved S0321.solved))
            (Solved.join
              (Solved.join S0322.solved S0323.solved)
              (Solved.join S0324.solved S0325.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S0326.solved
              (Solved.join S0327.solved S0328.solved))
            (Solved.join
              S0329.solved
              (Solved.join S0330.solved S0331.solved)))
          (Solved.join
            (Solved.join
              S0332.solved
              (Solved.join S0333.solved S0334.solved))
            (Solved.join
              S0335.solved
              (Solved.join S0336.solved S0337.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S0338.solved
              (Solved.join S0339.solved S0340.solved))
            (Solved.join
              S0341.solved
              (Solved.join S0342.solved S0343.solved)))
          (Solved.join
            (Solved.join
              S0344.solved
              (Solved.join S0345.solved S0346.solved))
            (Solved.join
              (Solved.join S0347.solved S0348.solved)
              (Solved.join S0349.solved S0350.solved))))))
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S0351.solved
              (Solved.join S0352.solved S0353.solved))
            (Solved.join
              S0354.solved
              (Solved.join S0355.solved S0356.solved)))
          (Solved.join
            (Solved.join
              S0357.solved
              (Solved.join S0358.solved S0359.solved))
            (Solved.join
              S0360.solved
              (Solved.join S0361.solved S0362.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S0363.solved
              (Solved.join S0364.solved S0365.solved))
            (Solved.join
              S0366.solved
              (Solved.join S0367.solved S0368.solved)))
          (Solved.join
            (Solved.join
              S0369.solved
              (Solved.join S0370.solved S0371.solved))
            (Solved.join
              (Solved.join S0372.solved S0373.solved)
              (Solved.join S0374.solved S0375.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S0376.solved
              (Solved.join S0377.solved S0378.solved))
            (Solved.join
              S0379.solved
              (Solved.join S0380.solved S0381.solved)))
          (Solved.join
            (Solved.join
              S0382.solved
              (Solved.join S0383.solved S0384.solved))
            (Solved.join
              S0385.solved
              (Solved.join S0386.solved S0387.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S0388.solved
              (Solved.join S0389.solved S0390.solved))
            (Solved.join
              S0391.solved
              (Solved.join S0392.solved S0393.solved)))
          (Solved.join
            (Solved.join
              S0394.solved
              (Solved.join S0395.solved S0396.solved))
            (Solved.join
              (Solved.join S0397.solved S0398.solved)
              (Solved.join S0399.solved S0400.solved)))))))

def block16_pages : Pages block16.rows :=
  (Pages.join
    (Pages.join
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S0301.body_pages
              (Pages.join S0302.body_pages S0303.body_pages))
            (Pages.join
              S0304.body_pages
              (Pages.join S0305.body_pages S0306.body_pages)))
          (Pages.join
            (Pages.join
              S0307.body_pages
              (Pages.join S0308.body_pages S0309.body_pages))
            (Pages.join
              S0310.body_pages
              (Pages.join S0311.body_pages S0312.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S0313.body_pages
              (Pages.join S0314.body_pages S0315.body_pages))
            (Pages.join
              S0316.body_pages
              (Pages.join S0317.body_pages S0318.body_pages)))
          (Pages.join
            (Pages.join
              S0319.body_pages
              (Pages.join S0320.body_pages S0321.body_pages))
            (Pages.join
              (Pages.join S0322.body_pages S0323.body_pages)
              (Pages.join S0324.body_pages S0325.body_pages)))))
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S0326.body_pages
              (Pages.join S0327.body_pages S0328.body_pages))
            (Pages.join
              S0329.body_pages
              (Pages.join S0330.body_pages S0331.body_pages)))
          (Pages.join
            (Pages.join
              S0332.body_pages
              (Pages.join S0333.body_pages S0334.body_pages))
            (Pages.join
              S0335.body_pages
              (Pages.join S0336.body_pages S0337.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S0338.body_pages
              (Pages.join S0339.body_pages S0340.body_pages))
            (Pages.join
              S0341.body_pages
              (Pages.join S0342.body_pages S0343.body_pages)))
          (Pages.join
            (Pages.join
              S0344.body_pages
              (Pages.join S0345.body_pages S0346.body_pages))
            (Pages.join
              (Pages.join S0347.body_pages S0348.body_pages)
              (Pages.join S0349.body_pages S0350.body_pages))))))
    (Pages.join
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S0351.body_pages
              (Pages.join S0352.body_pages S0353.body_pages))
            (Pages.join
              S0354.body_pages
              (Pages.join S0355.body_pages S0356.body_pages)))
          (Pages.join
            (Pages.join
              S0357.body_pages
              (Pages.join S0358.body_pages S0359.body_pages))
            (Pages.join
              S0360.body_pages
              (Pages.join S0361.body_pages S0362.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S0363.body_pages
              (Pages.join S0364.body_pages S0365.body_pages))
            (Pages.join
              S0366.body_pages
              (Pages.join S0367.body_pages S0368.body_pages)))
          (Pages.join
            (Pages.join
              S0369.body_pages
              (Pages.join S0370.body_pages S0371.body_pages))
            (Pages.join
              (Pages.join S0372.body_pages S0373.body_pages)
              (Pages.join S0374.body_pages S0375.body_pages)))))
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S0376.body_pages
              (Pages.join S0377.body_pages S0378.body_pages))
            (Pages.join
              S0379.body_pages
              (Pages.join S0380.body_pages S0381.body_pages)))
          (Pages.join
            (Pages.join
              S0382.body_pages
              (Pages.join S0383.body_pages S0384.body_pages))
            (Pages.join
              S0385.body_pages
              (Pages.join S0386.body_pages S0387.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S0388.body_pages
              (Pages.join S0389.body_pages S0390.body_pages))
            (Pages.join
              S0391.body_pages
              (Pages.join S0392.body_pages S0393.body_pages)))
          (Pages.join
            (Pages.join
              S0394.body_pages
              (Pages.join S0395.body_pages S0396.body_pages))
            (Pages.join
              (Pages.join S0397.body_pages S0398.body_pages)
              (Pages.join S0399.body_pages S0400.body_pages)))))))

end Direct300.Proof.G04
