import windows.«S0401-S0500».S0401
import windows.«S0401-S0500».S0402
import windows.«S0401-S0500».S0403
import windows.«S0401-S0500».S0404
import windows.«S0401-S0500».S0405
import windows.«S0401-S0500».S0406
import windows.«S0401-S0500».S0407
import windows.«S0401-S0500».S0408
import windows.«S0401-S0500».S0409
import windows.«S0401-S0500».S0410
import windows.«S0401-S0500».S0411
import windows.«S0401-S0500».S0412
import windows.«S0401-S0500».S0413
import windows.«S0401-S0500».S0414
import windows.«S0401-S0500».S0415
import windows.«S0401-S0500».S0416
import windows.«S0401-S0500».S0417
import windows.«S0401-S0500».S0418
import windows.«S0401-S0500».S0419
import windows.«S0401-S0500».S0420
import windows.«S0401-S0500».S0421
import windows.«S0401-S0500».S0422
import windows.«S0401-S0500».S0423
import windows.«S0401-S0500».S0424
import windows.«S0401-S0500».S0425
import windows.«S0401-S0500».S0426
import windows.«S0401-S0500».S0427
import windows.«S0401-S0500».S0428
import windows.«S0401-S0500».S0429
import windows.«S0401-S0500».S0430
import windows.«S0401-S0500».S0431
import windows.«S0401-S0500».S0432
import windows.«S0401-S0500».S0433
import windows.«S0401-S0500».S0434
import windows.«S0401-S0500».S0435
import windows.«S0401-S0500».S0436
import windows.«S0401-S0500».S0437
import windows.«S0401-S0500».S0438
import windows.«S0401-S0500».S0439
import windows.«S0401-S0500».S0440
import windows.«S0401-S0500».S0441
import windows.«S0401-S0500».S0442
import windows.«S0401-S0500».S0443
import windows.«S0401-S0500».S0444
import windows.«S0401-S0500».S0445
import windows.«S0401-S0500».S0446
import windows.«S0401-S0500».S0447
import windows.«S0401-S0500».S0448
import windows.«S0401-S0500».S0449
import windows.«S0401-S0500».S0450
import windows.«S0401-S0500».S0451
import windows.«S0401-S0500».S0452
import windows.«S0401-S0500».S0453
import windows.«S0401-S0500».S0454
import windows.«S0401-S0500».S0455
import windows.«S0401-S0500».S0456
import windows.«S0401-S0500».S0457
import windows.«S0401-S0500».S0458
import windows.«S0401-S0500».S0459
import windows.«S0401-S0500».S0460
import windows.«S0401-S0500».S0461
import windows.«S0401-S0500».S0462
import windows.«S0401-S0500».S0463
import windows.«S0401-S0500».S0464
import windows.«S0401-S0500».S0465
import windows.«S0401-S0500».S0466
import windows.«S0401-S0500».S0467
import windows.«S0401-S0500».S0468
import windows.«S0401-S0500».S0469
import windows.«S0401-S0500».S0470
import windows.«S0401-S0500».S0471
import windows.«S0401-S0500».S0472
import windows.«S0401-S0500».S0473
import windows.«S0401-S0500».S0474
import windows.«S0401-S0500».S0475
import windows.«S0401-S0500».S0476
import windows.«S0401-S0500».S0477
import windows.«S0401-S0500».S0478
import windows.«S0401-S0500».S0479
import windows.«S0401-S0500».S0480
import windows.«S0401-S0500».S0481
import windows.«S0401-S0500».S0482
import windows.«S0401-S0500».S0483
import windows.«S0401-S0500».S0484
import windows.«S0401-S0500».S0485
import windows.«S0401-S0500».S0486
import windows.«S0401-S0500».S0487
import windows.«S0401-S0500».S0488
import windows.«S0401-S0500».S0489
import windows.«S0401-S0500».S0490
import windows.«S0401-S0500».S0491
import windows.«S0401-S0500».S0492
import windows.«S0401-S0500».S0493
import windows.«S0401-S0500».S0494
import windows.«S0401-S0500».S0495
import windows.«S0401-S0500».S0496
import windows.«S0401-S0500».S0497
import windows.«S0401-S0500».S0498
import windows.«S0401-S0500».S0499
import windows.«S0401-S0500».S0500

namespace Direct300.Proof.G05
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def block16 : Solved Direct300.G05.b16 :=
  S0401.solved

def block17 : Solved Direct300.G05.b17 :=
  (Solved.join
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S0402.solved
              (Solved.join S0403.solved S0404.solved))
            (Solved.join
              S0405.solved
              (Solved.join S0406.solved S0407.solved)))
          (Solved.join
            (Solved.join
              S0408.solved
              (Solved.join S0409.solved S0410.solved))
            (Solved.join
              S0411.solved
              (Solved.join S0412.solved S0413.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S0414.solved
              (Solved.join S0415.solved S0416.solved))
            (Solved.join
              S0417.solved
              (Solved.join S0418.solved S0419.solved)))
          (Solved.join
            (Solved.join
              S0420.solved
              (Solved.join S0421.solved S0422.solved))
            (Solved.join
              S0423.solved
              (Solved.join S0424.solved S0425.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S0426.solved
              (Solved.join S0427.solved S0428.solved))
            (Solved.join
              S0429.solved
              (Solved.join S0430.solved S0431.solved)))
          (Solved.join
            (Solved.join
              S0432.solved
              (Solved.join S0433.solved S0434.solved))
            (Solved.join
              S0435.solved
              (Solved.join S0436.solved S0437.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S0438.solved
              (Solved.join S0439.solved S0440.solved))
            (Solved.join
              S0441.solved
              (Solved.join S0442.solved S0443.solved)))
          (Solved.join
            (Solved.join
              S0444.solved
              (Solved.join S0445.solved S0446.solved))
            (Solved.join
              (Solved.join S0447.solved S0448.solved)
              (Solved.join S0449.solved S0450.solved))))))
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S0451.solved
              (Solved.join S0452.solved S0453.solved))
            (Solved.join
              S0454.solved
              (Solved.join S0455.solved S0456.solved)))
          (Solved.join
            (Solved.join
              S0457.solved
              (Solved.join S0458.solved S0459.solved))
            (Solved.join
              S0460.solved
              (Solved.join S0461.solved S0462.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S0463.solved
              (Solved.join S0464.solved S0465.solved))
            (Solved.join
              S0466.solved
              (Solved.join S0467.solved S0468.solved)))
          (Solved.join
            (Solved.join
              S0469.solved
              (Solved.join S0470.solved S0471.solved))
            (Solved.join
              (Solved.join S0472.solved S0473.solved)
              (Solved.join S0474.solved S0475.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S0476.solved
              (Solved.join S0477.solved S0478.solved))
            (Solved.join
              S0479.solved
              (Solved.join S0480.solved S0481.solved)))
          (Solved.join
            (Solved.join
              S0482.solved
              (Solved.join S0483.solved S0484.solved))
            (Solved.join
              S0485.solved
              (Solved.join S0486.solved S0487.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S0488.solved
              (Solved.join S0489.solved S0490.solved))
            (Solved.join
              S0491.solved
              (Solved.join S0492.solved S0493.solved)))
          (Solved.join
            (Solved.join
              S0494.solved
              (Solved.join S0495.solved S0496.solved))
            (Solved.join
              (Solved.join S0497.solved S0498.solved)
              (Solved.join S0499.solved S0500.solved)))))))

end Direct300.Proof.G05
